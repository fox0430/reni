import std/[algorithm, tables, sets, unicode]
from std/bitops import countSetBits, countTrailingZeroBits
from std/strutils import contains

import
  types, unicode_utils, parser, leafgate, lookbehind_tune, repeat_copies, stackguard,
  byte_scan, line_shares

proc demoteUnnamedCaptures(node: Node, indexMap: Table[int, int]): Node =
  ## When named captures exist, convert unnamed nkCapture to nkGroup
  ## and renumber nkNamedCapture indices using indexMap (old 0-based → new 0-based).
  if node == nil:
    return nil
  case node.kind
  of nkCapture:
    # Convert to non-capturing group
    Node(
      kind: nkGroup,
      groupBody: demoteUnnamedCaptures(node.captureBody, indexMap),
      groupFromCapture: true,
    )
  of nkNamedCapture:
    let newIdx = indexMap[node.namedCaptureIndex]
    Node(
      kind: nkNamedCapture,
      captureName: node.captureName,
      namedCaptureIndex: newIdx,
      namedCaptureBody: demoteUnnamedCaptures(node.namedCaptureBody, indexMap),
      namedCapturePos: node.namedCapturePos,
    )
  of nkConcat:
    var children = newSeq[Node](node.children.len)
    for i, child in node.children.view:
      children[i] = demoteUnnamedCaptures(child, indexMap)
    Node(kind: nkConcat, children: children)
  of nkAlternation:
    var alts = newSeq[Node](node.alternatives.len)
    for i, alt in node.alternatives.view:
      alts[i] = demoteUnnamedCaptures(alt, indexMap)
    Node(kind: nkAlternation, alternatives: alts)
  of nkGroup:
    Node(
      kind: nkGroup,
      groupBody: demoteUnnamedCaptures(node.groupBody, indexMap),
      groupFromCapture: node.groupFromCapture,
    )
  of nkFlagGroup:
    Node(
      kind: nkFlagGroup,
      flagsOn: node.flagsOn,
      flagsOff: node.flagsOff,
      flagBody:
        if node.flagBody != nil:
          demoteUnnamedCaptures(node.flagBody, indexMap)
        else:
          nil,
      graphemeMode: node.graphemeMode,
    )
  of nkQuantifier:
    Node(
      kind: nkQuantifier,
      quantMin: node.quantMin,
      quantMax: node.quantMax,
      quantKind: node.quantKind,
      quantBody: demoteUnnamedCaptures(node.quantBody, indexMap),
    )
  of nkLookaround:
    Node(
      kind: nkLookaround,
      lookKind: node.lookKind,
      lookPos: node.lookPos,
      lookBody: demoteUnnamedCaptures(node.lookBody, indexMap),
      lookFail: node.lookFail,
    )
  of nkAtomicGroup:
    Node(
      kind: nkAtomicGroup, atomicBody: demoteUnnamedCaptures(node.atomicBody, indexMap)
    )
  of nkConditional:
    var newRefIdx = node.condRefIndex
    if node.condKind == ckBackref and node.condRefIndex > 0:
      let oldIdx = node.condRefIndex - 1 # 0-based
      if oldIdx in indexMap:
        newRefIdx = int32(indexMap[oldIdx] + 1) # back to 1-based
    Node(
      kind: nkConditional,
      condKind: node.condKind,
      condRefIndex: newRefIdx,
      condScope: node.condScope,
      condRefName: node.condRefName,
      condYes: demoteUnnamedCaptures(node.condYes, indexMap),
      condNo: demoteUnnamedCaptures(node.condNo, indexMap),
      condBody: demoteUnnamedCaptures(node.condBody, indexMap),
    )
  of nkBackreference:
    # Update index: old 1-based → map via 0-based → new 1-based
    var newIdx = node.backrefIndex
    let oldIdx = node.backrefIndex - 1
    if oldIdx in indexMap:
      newIdx = indexMap[oldIdx] + 1
    Node(
      kind: nkBackreference,
      backrefIndex: newIdx,
      backrefLevel: node.backrefLevel,
      backrefLeveled: node.backrefLeveled,
    )
  of nkSubexpCall:
    var newCallIndex = node.callIndex
    if node.callIndex > 0:
      let oldIdx = node.callIndex - 1
      if oldIdx in indexMap:
        newCallIndex = indexMap[oldIdx] + 1
    Node(
      kind: nkSubexpCall,
      callIndex: newCallIndex,
      callName: node.callName,
      callPos: node.callPos,
    )
  of nkAbsent:
    Node(
      kind: nkAbsent,
      absentKind: node.absentKind,
      absentLoopsOnExpr: node.absentLoopsOnExpr,
      absentPos: node.absentPos,
      absentLoopLo: node.absentLoopLo,
      absentLoopHi: node.absentLoopHi,
      absentBody: demoteUnnamedCaptures(node.absentBody, indexMap),
      absentExpr: demoteUnnamedCaptures(node.absentExpr, indexMap),
    )
  else:
    # Leaf nodes: nkLiteral, nkEscapedLiteral, nkCharType, nkCharClass,
    # nkAnchor, nkNamedBackref — no transformation needed
    node

proc hasGroupName(namedCaptures: seq[(string, int)], name: string): bool =
  for (n, _) in namedCaptures:
    if n == name:
      return true
  false

proc resolveBareNameConditions(node: Node, namedCaptures: seq[(string, int)]): bool =
  ## Turn each condition whose text is a group's name, ``(?(n)...)``, into a
  ## reference to that group, wherever the group is: reni's own spelling.
  ## The parser read every such condition as a pattern, as Oniguruma does.
  ## True when any became a reference.
  if node == nil:
    return false
  if node.kind == nkConditional and node.condKind == ckRegexCond and
      node.condRefName.len > 0 and namedCaptures.hasGroupName(node.condRefName):
    node.condKind = ckNamedRef
    node.condBody = nil
    result = true
  for child in node.childNodes:
    if resolveBareNameConditions(child, namedCaptures):
      result = true

proc validateUtf8(s: string) =
  ## Check that the pattern string is valid UTF-8.
  ## Rejects overlong encodings, surrogate codepoints, and values > U+10FFFF.
  var i = 0
  while i < s.len:
    let b = s[i].uint8
    var seqLen: int
    if b <= 0x7F:
      seqLen = 1
    elif b >= 0xC2 and b <= 0xDF:
      # 2-byte: U+0080..U+07FF (0xC0/0xC1 would be overlong)
      seqLen = 2
    elif b >= 0xE0 and b <= 0xEF:
      seqLen = 3
    elif b >= 0xF0 and b <= 0xF4:
      seqLen = 4
    else:
      raise newException(RegexError, "invalid code point value")
    if i + seqLen > s.len:
      raise newException(RegexError, "invalid code point value")
    for j in 1 ..< seqLen:
      if (s[i + j].uint8 and 0xC0) != 0x80:
        raise newException(RegexError, "invalid code point value")
    if seqLen == 3:
      # Reject overlong 3-byte (< U+0800) and surrogates (U+D800..U+DFFF)
      let cp =
        (uint32(b and 0x0F) shl 12) or (uint32(s[i + 1].uint8 and 0x3F) shl 6) or
        uint32(s[i + 2].uint8 and 0x3F)
      if cp < 0x0800 or (cp >= 0xD800 and cp <= 0xDFFF):
        raise newException(RegexError, "invalid code point value")
    elif seqLen == 4:
      # Reject overlong 4-byte (< U+10000) and > U+10FFFF
      let cp =
        (uint32(b and 0x07) shl 18) or (uint32(s[i + 1].uint8 and 0x3F) shl 12) or
        (uint32(s[i + 2].uint8 and 0x3F) shl 6) or uint32(s[i + 3].uint8 and 0x3F)
      if cp < 0x10000 or cp > 0x10FFFF:
        raise newException(RegexError, "invalid code point value")
    i += seqLen

proc callTarget(node: Node, bodies: seq[Node], namedCaptures: seq[(string, int)]): int =
  ## The 0-based group the call ``node`` runs, or -1 when there is no body to
  ## follow: a call to the whole pattern (``\g<0>``, ``(?R)``), a number
  ## [validateNumericRefs] has yet to reject, or a group with no body.  A name
  ## resolves to the first group declared with it.
  var idx = -1
  if node.callIndex > 0:
    idx = node.callIndex - 1
  elif node.callName.len > 0:
    for (name, i) in namedCaptures:
      if name == node.callName:
        idx = i
        break
  if idx >= 0 and idx < bodies.len and bodies[idx] != nil: idx else: -1

const
  RecursionExist = 1'u8 ## The walk reached the group being checked.
  RecursionMust = 2'u8 ## ... on every path it took.
  RecursionInfinite = 4'u8 ## ... on a path that had consumed nothing.
  MaxRecursionCheckSteps {.intdefine: "reniMaxRecursionCheckSteps".} = 100_000_000
    ## Steps [checkNeverEndingRecursion] may take before it raises
    ## ``RegexLimitError``.  Each group's check walks every group that shares a
    ## cycle of calls with it, as Oniguruma's does, so a cycle costs the square
    ## of the groups in it: a ring of N groups each calling the next takes 4N²
    ## steps, 52 million for the 3,600 a release build's stack budget holds,
    ## and N groups that each call one that calls them all take as many, at 6
    ## to 8 ns each.  The 6,030 grammar patterns take at most 6,320.
  MaxRecursionCheckRewalkSteps {.intdefine: "reniMaxRecursionCheckRewalkSteps".} =
    10_000_000
    ## Of those, the steps a check may take walking into groups it has walked
    ## into before.  Inside a cycle of calls the walk goes down every path, as
    ## Oniguruma's does: 9 groups that each call all 9 take 12.8 million steps,
    ## 10 take 138 million and 11 take 1.6 billion.  A ring takes none, nor
    ## does any grammar pattern.

type RecursionCheck = object
  ## The state of [checkNeverEndingRecursion].  A slot is a group: slot 0 the
  ## whole pattern, which ``\g<0>`` calls, and slot ``k`` group ``k``.
  ast: Node
  bodies: seq[Node]
  namedCaptures: seq[(string, int)]
  called: seq[bool]
    ## A call that can run reaches the group (Oniguruma's ``CALLED``).  Only
    ## these groups are checked.
  recursive: seq[bool]
    ## The group runs itself again, through calls or not (Oniguruma's
    ## ``RECURSION``).  Only these groups are checked.
  component: seq[int]
    ## The group's strongly connected component, where a group leads to the
    ## groups its body holds and calls.  Set for the groups a call reaches, -1
    ## for the rest.
  componentEntered: seq[int] ## How many groups of each component the walk is inside.
  check: int ## The number of the check running, from 1.
  memo: seq[uint8]
    ## The flags of the walk into slot ``s`` with head ``h``, at ``2*s+h``,
    ## for a walk begun while the walk was inside no group of the slot's
    ## component.  Nothing that walk reaches is then on the path to it, so it
    ## goes the same way each time, and it leaves every length it needs
    ## worked out, so walking it again would change nothing.
  memoCheck: seq[int] ## The check each ``memo`` entry belongs to.
  walked: seq[int]
    ## The check that last walked into slot ``s`` with head ``h``, at
    ## ``2*s+h``, for [checkBudget].
  rewalking: int
    ## How many of the walks the walk is inside went where their check had
    ## walked into before.
  marked: seq[bool]
    ## Oniguruma's ``MARK1``: the group being checked, and the groups whose
    ## length is being worked out.  Both count as matching empty.
  entered: seq[bool] ## Oniguruma's ``MARK2``: the groups the walk is inside.
  minLen: seq[int8]
    ## Whether a group always consumes, once worked out: -1 not yet, 0 no,
    ## 1 yes.  Kept from one group's check to the next, as Oniguruma keeps
    ## ``FIXED_MIN``, so a group worked out while another was being checked
    ## keeps the 0 that one counted as.
  openRefs: HashSet[pointer]
    ## The backreferences written inside a group they read, which count as
    ## matching empty (``ND_ST_RECURSION`` on a backreference).
  stackBase: int ## Where the check began, for [checkBudget].
  steps: int ## The steps taken so far, for [checkBudget].
  rewalkSteps: int ## The steps taken so far while ``rewalking``.

template checkBudget(c: var RecursionCheck) =
  ## Count a step of [consumes] or [recursionFlags], and raise
  ## ``RegexLimitError`` past ``MaxRecursionCheckSteps`` or
  ## ``MaxRecursionCheckRewalkSteps``, or before the native stack, or a debug
  ## build's call depth, runs out.  Both follow calls, and a chain of calls is
  ## as long as the pattern: ``MaxNestingDepth`` does not bound it.
  inc c.steps
  if c.steps > MaxRecursionCheckSteps:
    raise newException(RegexLimitError, "compile step limit exceeded")
  if c.rewalking > 0:
    inc c.rewalkSteps
    if c.rewalkSteps > MaxRecursionCheckRewalkSteps:
      raise newException(RegexLimitError, "compile step limit exceeded")
  if nearStackEnd(c.stackBase):
    raise newException(RegexLimitError, "compile stack budget exceeded")

proc slotBody(c: RecursionCheck, slot: int): Node =
  if slot == 0:
    c.ast
  else:
    c.bodies[slot - 1]

proc groupSlot(node: Node): int =
  ## The slot of the group ``node``, or -1 when it is not one.
  case node.kind
  of nkCapture:
    node.captureIndex + 1
  of nkNamedCapture:
    node.namedCaptureIndex + 1
  else:
    -1

proc callSlot(c: RecursionCheck, node: Node): int =
  ## The slot the call ``node`` runs, or -1 when there is no body to follow.
  if node.callIndex == 0 and node.callName.len == 0:
    return 0
  let idx = callTarget(node, c.bodies, c.namedCaptures)
  if idx < 0:
    -1
  else:
    idx + 1

iterator refSlots(c: RecursionCheck, node: Node): int =
  ## The slots the backreference ``node`` reads.
  if node.kind == nkBackreference:
    if node.backrefIndex >= 1 and node.backrefIndex <= c.bodies.len:
      yield node.backrefIndex
  else:
    for idx in c.namedCaptures.namedGroupsRead(node.backrefName, node.backrefScope):
      yield idx + 1

proc consumes(c: var RecursionCheck, node: Node): bool {.gcsafe.}

proc groupConsumes(c: var RecursionCheck, slot: int): bool =
  ## [consumes] for a group, and for a call to it.
  if c.minLen[slot] >= 0:
    return c.minLen[slot] == 1
  if c.marked[slot]:
    return false
  c.marked[slot] = true
  result = c.consumes(c.slotBody(slot))
  c.marked[slot] = false
  c.minLen[slot] = int8(result)

proc consumes(c: var RecursionCheck, node: Node): bool =
  ## Whether ``node`` always consumes something: Oniguruma's
  ## ``node_min_byte_len`` is not 0.  Every part is worked out, as there, even
  ## once one settles the answer, since working out a group fixes its length.
  if node == nil:
    return false
  c.checkBudget()
  case node.kind
  of nkLiteral, nkEscapedLiteral, nkCharType, nkCharClass:
    result = true
  of nkString:
    result = node.runes.len > 0
  of nkConcat:
    result = false
    for child in node.children.view:
      if c.consumes(child):
        result = true
  of nkAlternation:
    result = node.alternatives.len > 0
    for alt in node.alternatives.view:
      if not c.consumes(alt):
        result = false
  of nkQuantifier:
    result =
      effectiveQuantBounds(node.quantMin, node.quantMax).lo > 0 and
      c.consumes(node.quantBody)
  of nkCapture, nkNamedCapture:
    result = c.groupConsumes(groupSlot(node))
  of nkGroup:
    result = c.consumes(node.groupBody)
  of nkAtomicGroup:
    result = c.consumes(node.atomicBody)
  of nkFlagGroup:
    result = c.consumes(node.flagBody)
  of nkBackreference, nkNamedBackref:
    # The shortest of the groups it reads.  Inside one of them it reads unset.
    if cast[pointer](node) in c.openRefs:
      return false
    result = true
    for slot in c.refSlots(node):
      if not c.groupConsumes(slot):
        result = false
  of nkSubexpCall:
    let slot = c.callSlot(node)
    result = slot >= 0 and c.groupConsumes(slot)
  of nkAbsent:
    # Only ``(?~|X|E)`` holds what ``E`` consumes; the other forms may stop
    # where they start.  An E that is the loop around X
    # (``absentLoopsOnExpr``) consumes when it must run, and then works out X
    # first, as it holds X.
    if node.absentKind != abExpression:
      result = false
    elif node.absentLoopsOnExpr:
      result = node.absentLoopLo > 0
      if result:
        discard c.consumes(node.absentBody)
    else:
      result = c.consumes(node.absentExpr)
  of nkConditional:
    var yes = node.condKind == ckRegexCond and c.consumes(node.condBody)
    if c.consumes(node.condYes):
      yes = true
    let no = c.consumes(node.condNo)
    result = yes and no
  of nkAnchor, nkLookaround, nkCalloutMax, nkCalloutCount, nkCalloutCmp:
    # ``(*FAIL)`` too: Oniguruma reads it as a callout here, not as its fail
    # node.
    result = false

proc recursionFlags(c: var RecursionCheck, node: Node, head: bool): uint8 {.gcsafe.}

proc enterGroup(c: var RecursionCheck, slot: int, head: bool): uint8 =
  if c.entered[slot]:
    return 0
  if c.marked[slot]:
    return
      if head:
        RecursionExist or RecursionMust or RecursionInfinite
      else:
        RecursionExist or RecursionMust
  let component = c.component[slot]
  when not defined(release):
    # Debug builds only: in a release build the -1 fails the index below.
    doAssert component >= 0, "a group outside every component"
  let fresh = c.componentEntered[component] == 0
  let key = 2 * slot + ord(head)
  if fresh and c.memoCheck[key] == c.check:
    return c.memo[key]
  let rewalk = c.walked[key] == c.check
  c.walked[key] = c.check
  c.entered[slot] = true
  inc c.componentEntered[component]
  c.rewalking += ord(rewalk)
  result = c.recursionFlags(c.slotBody(slot), head)
  c.rewalking -= ord(rewalk)
  dec c.componentEntered[component]
  c.entered[slot] = false
  if fresh:
    c.memo[key] = result
    c.memoCheck[key] = c.check

proc recursionFlags(c: var RecursionCheck, node: Node, head: bool): uint8 =
  ## Oniguruma's ``infinite_recursive_call_check``: how ``node`` reaches the
  ## group being checked, where ``head`` says nothing has been consumed since
  ## that group began.  Returns at once with ``RecursionInfinite``.
  if node == nil:
    return 0
  c.checkBudget()
  case node.kind
  of nkConcat:
    var head = head
    for child in node.children.view:
      let flags = c.recursionFlags(child, head)
      if (flags and RecursionInfinite) != 0:
        return flags
      result = result or flags
      if head and c.consumes(child):
        head = false
  of nkAlternation:
    var must = RecursionMust
    for alt in node.alternatives.view:
      let flags = c.recursionFlags(alt, head)
      if (flags and RecursionInfinite) != 0:
        return flags
      result = result or (flags and RecursionExist)
      must = must and flags
    result = result or must
  of nkQuantifier:
    let bounds = effectiveQuantBounds(node.quantMin, node.quantMax)
    if bounds.hi != 0:
      result = c.recursionFlags(node.quantBody, head)
      if bounds.lo == 0:
        result = result and not RecursionMust
  of nkCapture, nkNamedCapture:
    result = c.enterGroup(groupSlot(node), head)
  of nkSubexpCall:
    let slot = c.callSlot(node)
    if slot >= 0:
      result = c.enterGroup(slot, head)
  of nkGroup:
    result = c.recursionFlags(node.groupBody, head)
  of nkAtomicGroup:
    result = c.recursionFlags(node.atomicBody, head)
  of nkFlagGroup:
    result = c.recursionFlags(node.flagBody, head)
  of nkLookaround:
    result = c.recursionFlags(node.lookBody, head)
  of nkAbsent:
    # Oniguruma tries the absent pattern X in a loop that may stop before it
    # (``make_absent_engine``), so no recursion in it is one every path
    # takes.  X stands in a sequence in that loop, so its length is worked
    # out once it is walked, as is E's after it, in the sequence the tree of
    # ``(?~|X|E)`` is.  An E that is the loop around X (``absentLoopsOnExpr``)
    # is no part of that sequence, and E{0} never runs X.
    let loops = node.absentLoopsOnExpr
    if node.absentBody != nil and (not loops or node.absentLoopHi != 0):
      let flags = c.recursionFlags(node.absentBody, head)
      if (flags and RecursionInfinite) != 0:
        return flags
      result = flags and RecursionExist
      if head:
        discard c.consumes(node.absentBody)
    if node.absentKind == abExpression and not loops:
      let flags = c.recursionFlags(node.absentExpr, head)
      if (flags and RecursionInfinite) != 0:
        return flags
      result = result or flags
      if head:
        discard c.consumes(node.absentExpr)
  of nkConditional:
    let cond = if node.condKind == ckRegexCond: node.condBody else: nil
    result = c.recursionFlags(cond, head)
    if (result and RecursionInfinite) != 0:
      return
    if node.condYes != nil:
      let flags = c.recursionFlags(node.condYes, head and not c.consumes(cond))
      if (flags and RecursionInfinite) != 0:
        return flags
      result = result or flags
    if node.condNo != nil:
      let flags = c.recursionFlags(node.condNo, head)
      if (flags and RecursionInfinite) != 0:
        return flags
      result = result or (flags and RecursionExist)
      if (flags and RecursionMust) == 0:
        result = result and not RecursionMust
    else:
      # Oniguruma's rule, though a recursion in the condition runs either way.
      result = result and not RecursionMust
  else:
    discard

proc collectEdges(c: RecursionCheck, node: Node, edges: var seq[int]) =
  ## Add the slots ``node`` runs itself: the groups it holds and the ones it
  ## calls, not the ones those run in turn.
  if node == nil:
    return
  let slot =
    if node.kind == nkSubexpCall:
      c.callSlot(node)
    else:
      groupSlot(node)
  if slot >= 0:
    edges.add slot
    return
  for child in node.childNodes:
    c.collectEdges(child, edges)

type ComponentSearch = object
  ## Tarjan's algorithm over the slots, for [findComponents].
  edges: seq[int] ## The slots each slot reached runs, added as it is reached.
  order: seq[int] ## The order a slot was reached in, from 1; 0 for not yet.
  low: seq[int] ## The lowest order the slot leads back to.
  stack: seq[int]
  onStack: seq[bool]
  reached: int
  components: int ## The components found so far, which number them.
  path: seq[tuple[slot, edge, last: int]]
    ## The slots being visited, each with the part of ``edges`` it has yet to
    ## follow: the recursion of Tarjan's ``strongconnect``, kept here as a
    ## chain of calls is as long as the pattern.

proc reach(c: var RecursionCheck, t: var ComponentSearch, v: int) =
  inc t.reached
  t.order[v] = t.reached
  t.low[v] = t.reached
  t.stack.add v
  t.onStack[v] = true
  let first = t.edges.len
  c.collectEdges(c.slotBody(v), t.edges)
  t.path.add (v, first, t.edges.len)

proc connect(c: var RecursionCheck, t: var ComponentSearch, root: int) =
  c.reach(t, root)
  while t.path.len > 0:
    let v = t.path[^1].slot
    let edge = t.path[^1].edge
    if edge < t.path[^1].last:
      inc t.path[^1].edge
      let w = t.edges[edge]
      if w == v:
        c.recursive[v] = true
      if t.order[w] == 0:
        c.reach(t, w)
      elif t.onStack[w]:
        t.low[v] = min(t.low[v], t.order[w])
      continue
    discard t.path.pop()
    if t.low[v] == t.order[v]:
      let component = t.components
      inc t.components
      while true:
        let w = t.stack.pop()
        t.onStack[w] = false
        c.component[w] = component
        if w == v:
          break
    if t.path.len > 0:
      let u = t.path[^1].slot
      t.low[u] = min(t.low[u], t.low[v])

proc findComponents(c: var RecursionCheck, slots: int) =
  ## Fill ``c.component`` and ``c.recursive`` for the groups a call reaches,
  ## the only ones a check walks into: a group runs itself again when it
  ## calls itself or shares its component.  Then size ``c.componentEntered``,
  ## one count for each component.
  var t = ComponentSearch(
    order: newSeq[int](slots), low: newSeq[int](slots), onStack: newSeq[bool](slots)
  )
  c.recursive = newSeq[bool](slots)
  c.component = newSeq[int](slots)
  for slot in 0 ..< slots:
    c.component[slot] = -1
  for slot in 0 ..< slots:
    if c.called[slot] and t.order[slot] == 0:
      c.connect(t, slot)
  c.componentEntered = newSeq[int](t.components)
  var size = newSeq[int](t.components)
  for slot in 0 ..< slots:
    if t.order[slot] != 0:
      inc size[c.component[slot]]
  for slot in 0 ..< slots:
    if t.order[slot] != 0 and size[c.component[slot]] > 1:
      c.recursive[slot] = true

proc markCalled(
    c: var RecursionCheck, node: Node, inCall: bool, pending: var seq[int]
) =
  ## Oniguruma's ``tune_call2``: mark the groups a call that can run reaches,
  ## adding each to ``pending`` for its body to be marked in turn.  Outside a
  ## called body, a call under ``{0}`` cannot run, nor one in the absent
  ## pattern of ``(?~|X|E{0})``, where E is the loop around X
  ## (``absentLoopsOnExpr``) and holds no call itself.
  if node == nil:
    return
  case node.kind
  of nkSubexpCall:
    let slot = c.callSlot(node)
    if slot >= 0 and not c.called[slot]:
      c.called[slot] = true
      pending.add slot
    return
  of nkQuantifier:
    if not inCall and effectiveQuantBounds(node.quantMin, node.quantMax).hi == 0:
      return
  of nkAbsent:
    if not inCall and node.absentLoopsOnExpr and node.absentLoopHi == 0:
      return
  else:
    discard
  for child in node.childNodes:
    c.markCalled(child, inCall, pending)

proc markOpenRefs(c: var RecursionCheck, node: Node, open: var seq[bool]) =
  ## Fill ``c.openRefs``, where ``open`` holds the groups around ``node``.
  if node == nil:
    return
  if node.kind in {nkBackreference, nkNamedBackref}:
    for read in c.refSlots(node):
      if open[read]:
        c.openRefs.incl(cast[pointer](node))
        break
  let slot = groupSlot(node)
  if slot >= 0:
    open[slot] = true
  for child in node.childNodes:
    c.markOpenRefs(child, open)
  if slot >= 0:
    open[slot] = false

proc checkGroup(c: var RecursionCheck, slot: int) =
  if not c.called[slot] or not c.recursive[slot]:
    return
  inc c.check
  c.marked[slot] = true
  let flags = c.recursionFlags(c.slotBody(slot), true)
  if (flags and (RecursionMust or RecursionInfinite)) != 0:
    raise newException(RegexError, "never ending recursion")
  c.marked[slot] = false

proc checkGroups(c: var RecursionCheck, node: Node) =
  ## Oniguruma's ``infinite_recursive_call_check_trav``: check every group in
  ## ``node``, in its order.
  if node == nil:
    return
  case node.kind
  of nkCapture, nkNamedCapture:
    c.checkGroup(groupSlot(node))
  of nkConditional:
    # Both branches before the condition, as there.
    c.checkGroups(node.condYes)
    c.checkGroups(node.condNo)
    c.checkGroups(node.condBody)
    return
  else:
    discard
  for child in node.childNodes:
    c.checkGroups(child)

proc checkNeverEndingRecursion(
    ast: Node, bodies: seq[Node], namedCaptures: seq[(string, int)], readsGroups: bool
): seq[bool] =
  ## Reject a recursion that never ends, as Oniguruma does
  ## (``ONIGERR_NEVER_ENDING_RECURSION``): a group a call can run that calls
  ## itself on every path through it, or before it has consumed anything.
  ## ``\g<0>``, ``a|\g<0>``, ``(a\g<1>)`` and ``x|(?<=\g<0>)`` are rejected,
  ## ``a|b\g<0>`` and ``(?<n>a\g<n>){0}`` are not.  The rules are Oniguruma's
  ## to the letter, down to the lengths a check works out for the next.
  ##
  ## A walk that follows calls past ``MaxStackBytes`` raises
  ## ``RegexLimitError``, as a ring of 30,000 groups each calling the next
  ## does.  Oniguruma takes a minute over that one, and overflows its stack on
  ## the same chain left open.  So does a check past
  ## ``MaxRecursionCheckRewalkSteps``, as 9 groups that each call all 9 do,
  ## where Oniguruma goes down every path too, and one past
  ## ``MaxRecursionCheckSteps``, as 5,000 groups that each call one that calls
  ## them all do.
  ##
  ## Returns the groups a call can run, by slot (slot 0 the whole pattern):
  ## Oniguruma's ``ND_ST_CALLED``, which the matcher needs too.
  var c = RecursionCheck(
    ast: ast,
    bodies: bodies,
    namedCaptures: namedCaptures,
    stackBase: currentStackAddr(),
  )
  let slots = bodies.len + 1
  c.called = newSeq[bool](slots)
  c.marked = newSeq[bool](slots)
  c.entered = newSeq[bool](slots)
  c.minLen = newSeq[int8](slots)
  for slot in 0 ..< slots:
    c.minLen[slot] = -1
  c.memo = newSeq[uint8](2 * slots)
  c.memoCheck = newSeq[int](2 * slots)
  c.walked = newSeq[int](2 * slots)
  var pending: seq[int]
  c.markCalled(ast, false, pending)
  while pending.len > 0:
    c.markCalled(c.slotBody(pending.pop()), true, pending)
  c.findComponents(slots)
  if readsGroups:
    var open = newSeq[bool](slots)
    c.markOpenRefs(ast, open)
  # The whole pattern is the outermost group.
  c.checkGroup(0)
  c.checkGroups(ast)
  move c.called

proc holdsAbsent(
    node: Node,
    bodies: seq[Node],
    namedCaptures: seq[(string, int)],
    calledAbsent: seq[int8],
    visited: var HashSet[int],
    pending: var seq[int],
): bool =
  ## Whether ``node`` holds a ``(?~|...)`` form in place, or calls a group
  ## known to, for [containsAbsent].  The groups it calls that are not known
  ## either way go to ``pending``, each once.
  if node == nil:
    return false
  case node.kind
  of nkAbsent:
    if node.absentKind != abFunction:
      return true
  of nkSubexpCall:
    let idx = callTarget(node, bodies, namedCaptures)
    if idx >= 0:
      if calledAbsent[idx] > 0:
        return true
      if calledAbsent[idx] == 0 and idx notin visited:
        visited.incl(idx)
        pending.add idx
    return false
  else:
    discard
  for child in node.childNodes:
    if holdsAbsent(child, bodies, namedCaptures, calledAbsent, visited, pending):
      return true
  false

proc containsAbsent(
    group: int,
    bodies: seq[Node],
    namedCaptures: seq[(string, int)],
    calledAbsent: var seq[int8],
): bool =
  ## Check if the 0-based group ``group`` transitively contains a ``(?~|...)``
  ## form, which [validateLookbehinds] rejects when written in a look-behind
  ## directly.  The absent function ``(?~pattern)`` -- ``(?~)`` included -- is
  ## allowed there, as in Oniguruma, but its pattern is searched like any
  ## other body: ``(?<=\g<1>)((?~(?~|a)))`` is rejected, as it is written in
  ## place.
  ##
  ## ``calledAbsent`` keeps the answers, by group: 0 until known, 1 when it
  ## holds one, -1 when not.  A "no" is kept for every group the search went
  ## through, as each calls only groups it went through too or knew were
  ## clean, so however many look-behinds call into one chain, the chain is
  ## searched once.  A "yes" is
  ## kept only for ``group``: a group the search went through may reach the
  ## form only through ``group``, or not at all.
  ##
  ## Calls are followed to any depth, from a list rather than by recursion, as
  ## a chain of calls is as long as the pattern.  Oniguruma follows only the
  ## first (``check_called_node_in_look_behind`` has no case for a call), so it
  ## compiles ``(?<=\g<1>)(\g<2>)((?~|))``, and the range clear then escapes
  ## the look-behind.  reni rejects that on purpose.
  ##
  ## A call to the whole pattern (``\g<0>``, ``(?R)``) is not followed, here
  ## or in [validateLookbehinds].  Oniguruma follows no recursive call, and a
  ## ``\g<0>`` in a look-behind always is one, so it compiles
  ## ``(?~|a)|(?<=x\g<0>)`` as reni does.  In the shapes checked, a stopper or
  ## a range clear run through it stays inside the look-behind in both
  ## engines, so following it would only reject what Oniguruma accepts.  A
  ## recursive call through a group, ``((?~|a)|(?<=x\g<1>))``, is followed and
  ## rejected, which Oniguruma does not do.
  if calledAbsent[group] != 0:
    return calledAbsent[group] > 0
  var visited = [group].toHashSet
  var pending = @[group]
  while pending.len > 0:
    let body = bodies[pending.pop()]
    if holdsAbsent(body, bodies, namedCaptures, calledAbsent, visited, pending):
      calledAbsent[group] = 1
      return true
  for idx in visited:
    calledAbsent[idx] = -1
  false

proc validateLookbehinds(
    node: Node,
    bodies: seq[Node],
    namedCaptures: seq[(string, int)],
    inPosBehind, inNegBehind: bool,
    calledAbsent: var seq[int8],
) =
  ## Reject what Oniguruma's ``check_node_in_look_behind`` rejects in a
  ## look-behind body: ``\z``, ``\Z`` and look-aheads in any, a negative
  ## look-behind inside a positive one, and a capturing group inside a negative
  ## one.  ``inPosBehind`` and ``inNegBehind`` say whether some look-behind of
  ## that polarity encloses the node.  Oniguruma checks each look-behind's whole
  ## body, nested look-behinds included, under that look-behind's own polarity,
  ## so a node is rejected when any look-behind around it rejects it:
  ## ``(?<!(?<=(?<!a)))`` fails on the positive one in the middle.
  ##
  ## Every ``(?~|...)`` form is rejected as well, in place or through a call.
  ## Oniguruma rejects only the two with side effects, the range clear and the
  ## stopper, and accepts the absent expression ``(?~|a|b)``, which reni does
  ## not run inside a look-behind.
  ##
  ## Runs after unnamed captures are demoted, as Oniguruma's check runs after
  ## ``disable_noname_group_capture``: ``(?<n>a)(?<!(b))`` compiles there.  A
  ## look-around condition counts as a look-around in the body.  Oniguruma
  ## cannot spell ``(?(?=a)...)``, but it rejects ``(?((?=a))...)``, its own
  ## form, in a look-behind.  ``(*FAIL)`` is not a look-ahead there, so it
  ## passes ([lookFail]).
  ##
  ## A called body is checked only for absent operators ([containsAbsent]), as
  ## ``check_called_node_in_look_behind`` does, so ``(?<=\g<1>)(a\z)``
  ## compiles.  ``calledAbsent`` keeps that answer for each group, so a group
  ## called from many look-behinds is searched once.
  ##
  ## The error gives the position where the rejected node starts, as a parser
  ## error does.  For an absent operator reached through a call, that is the
  ## call.
  if node == nil:
    return
  template reject() =
    var msg = "invalid pattern in look-behind"
    let pos = node.patternPos
    if pos > 0:
      msg.add " at position " & $pos
    raise newException(RegexError, msg)

  let inBehind = inPosBehind or inNegBehind
  case node.kind
  of nkAnchor:
    if inBehind and node.anchor in {akStringEnd, akStringEndOrNewline}:
      reject()
    return
  of nkLookaround:
    case node.lookKind
    of lkAhead, lkNegAhead:
      if inBehind and not node.lookFail:
        reject()
    of lkBehind:
      validateLookbehinds(
        node.lookBody, bodies, namedCaptures, true, inNegBehind, calledAbsent
      )
      return
    of lkNegBehind:
      if inPosBehind:
        reject()
      validateLookbehinds(
        node.lookBody, bodies, namedCaptures, inPosBehind, true, calledAbsent
      )
      return
  of nkCapture, nkNamedCapture:
    if inNegBehind:
      reject()
  of nkAbsent:
    if inBehind and node.absentKind != abFunction:
      reject()
  of nkSubexpCall:
    if inBehind:
      let idx = callTarget(node, bodies, namedCaptures)
      if idx >= 0 and containsAbsent(idx, bodies, namedCaptures, calledAbsent):
        reject()
    return
  else:
    discard
  for child in node.childNodes:
    validateLookbehinds(
      child, bodies, namedCaptures, inPosBehind, inNegBehind, calledAbsent
    )

proc validateNoNumberedRefs(node: Node) =
  ## Oniguruma: when named captures exist, numbered backrefs/calls are forbidden.
  if node == nil:
    return
  case node.kind
  of nkBackreference:
    raise newException(RegexError, "numbered backref/call is not allowed. (use name)")
  of nkSubexpCall:
    if node.callName == "":
      raise newException(RegexError, "numbered backref/call is not allowed. (use name)")
  of nkConditional:
    if node.condKind == ckBackref:
      raise newException(RegexError, "numbered backref/call is not allowed. (use name)")
  else:
    discard
  for child in node.childNodes:
    validateNoNumberedRefs(child)

proc validateNumericRefs(
    node: Node, captureCount: int, namedCaptures: seq[(string, int)]
) =
  ## Ensure that every numeric backref / subexp call / conditional reference
  ## points to an existing capture group, and that named references resolve
  ## to a known capture name.
  if node == nil:
    return
  case node.kind
  of nkBackreference:
    if node.backrefIndex < 1 or node.backrefIndex > captureCount:
      raise newException(
        RegexError, "invalid group reference '\\" & $node.backrefIndex & "'"
      )
  of nkSubexpCall:
    if node.callName.len > 0:
      if not namedCaptures.hasGroupName(node.callName):
        raise newException(
          RegexError, "undefined name reference '\\g<" & node.callName & ">'"
        )
    else:
      # callIndex == 0 is the whole-pattern recursion \g<0>, always valid.
      if node.callIndex != 0 and (node.callIndex < 1 or node.callIndex > captureCount):
        raise
          newException(RegexError, "invalid subexp call '\\g<" & $node.callIndex & ">'")
  of nkNamedBackref:
    if not namedCaptures.hasGroupName(node.backrefName):
      raise newException(
        RegexError, "undefined name reference '\\k<" & node.backrefName & ">'"
      )
  of nkConditional:
    if node.condKind == ckBackref:
      if node.condRefIndex < 1 or node.condRefIndex > captureCount:
        raise newException(
          RegexError,
          "invalid conditional group reference '(" & $node.condRefIndex & ")'",
        )
    elif node.condKind == ckNamedRef:
      if not namedCaptures.hasGroupName(node.condRefName):
        raise newException(
          RegexError,
          "undefined name reference in conditional '" & node.condRefName & "'",
        )
  else:
    discard
  for child in node.childNodes:
    validateNumericRefs(child, captureCount, namedCaptures)

proc collectLiteralNodes(node: Node, into: var seq[Node]): bool =
  ## Append the literal characters of a subtree made of nothing but literals —
  ## one, a concat of them, or any of those inside a ``(?:...)``.  False (with
  ## ``into`` for the caller to discard) for anything else, including an empty
  ## group or concat: Oniguruma does not see through ``(?:)`` either.
  if node == nil:
    return false
  case node.kind
  of nkLiteral, nkEscapedLiteral, nkString:
    into.add node
    true
  of nkGroup:
    collectLiteralNodes(node.groupBody, into)
  of nkConcat:
    if node.children.len == 0:
      return false
    for child in node.children.view:
      if not collectLiteralNodes(child, into):
        return false
    true
  else:
    false

proc markCut(node: Node) =
  ## Mark ``node`` as where Oniguruma starts a string node (``literalCut``).
  ## An escaped character starts one anyway ([mergeLiterals]), and no
  ## ``nkString`` exists yet.
  if node.kind == nkLiteral:
    node.literalCut = true

proc flattenLiteralGroups(node: Node) =
  ## Splice a ``(?:...)`` holding nothing but literals into the concat around
  ## it.  Such a group has no identity of its own, and the wrapper only hid its
  ## characters from the surrounding run — which is what the reverse
  ## multi-character fold needs, so ``(?i)f(?:f)`` then matches ``ﬀ`` like
  ## ``(?i)ff``.  Oniguruma reads these groups the same way.
  ##
  ## Must run before unnamed captures are demoted: a demoted capture is an
  ## ``nkGroup`` too, and Oniguruma does not fold through one.
  if node == nil:
    return
  case node.kind
  of nkConcat:
    for child in node.children.view:
      flattenLiteralGroups(child)
    var spliced: seq[Node]
    var changed = false
    var afterGroup = false
    for child in node.children.view:
      var inner: seq[Node]
      if child.kind == nkGroup and collectLiteralNodes(child, inner):
        # Oniguruma keeps the group's string and the characters around it
        # apart, which its optimizer sees ([hasLiteralPrefix]): mark both edges.
        markCut(inner[0])
        spliced.add inner
        changed = true
        afterGroup = true
      else:
        if afterGroup:
          markCut(child)
        afterGroup = false
        spliced.add child
    if changed:
      node.children = spliced
  of nkAlternation:
    for alt in node.alternatives.view:
      flattenLiteralGroups(alt)
  of nkCapture:
    flattenLiteralGroups(node.captureBody)
  of nkNamedCapture:
    flattenLiteralGroups(node.namedCaptureBody)
  of nkGroup:
    flattenLiteralGroups(node.groupBody)
  of nkFlagGroup:
    flattenLiteralGroups(node.flagBody)
  of nkQuantifier:
    flattenLiteralGroups(node.quantBody)
  of nkLookaround:
    flattenLiteralGroups(node.lookBody)
  of nkAtomicGroup:
    flattenLiteralGroups(node.atomicBody)
  of nkConditional:
    flattenLiteralGroups(node.condYes)
    flattenLiteralGroups(node.condNo)
    flattenLiteralGroups(node.condBody)
  of nkAbsent:
    flattenLiteralGroups(node.absentBody)
    flattenLiteralGroups(node.absentExpr)
  else:
    discard

proc newStringNode(runes: seq[Rune]): Node =
  ## An ``nkString`` over ``runes``, with their UTF-8 encoding and its ASCII
  ## fold precomputed.
  var size = 0
  for r in runes:
    size += r.size
  var bytes = newStringOfCap(size)
  for r in runes:
    bytes.add $r
  var folded = newString(bytes.len)
  for i in 0 ..< bytes.len:
    folded[i] = char(asciiFoldByte(uint8(bytes[i])))
  Node(kind: nkString, runes: runes, bytes: bytes, foldedBytes: folded)

proc markFoldedRuns(node: Node, behind: bool) =
  ## Mark every literal and string inside a look-behind body (``runBehind``),
  ## a look-behind nested in a look-ahead included, as Oniguruma's
  ## ``IN_LOOK_BEHIND`` state reaches it, and every string outside one that
  ## Oniguruma unravels into fold windows (``runUneven``).  A group a call
  ## runs is marked where it is written.
  if node == nil:
    return
  case node.kind
  of nkLiteral:
    node.literalBehind = behind
  of nkEscapedLiteral:
    node.escapedBehind = behind
  of nkString:
    node.runBehind = behind
    node.runUneven = unevenMark(node.runes, behind)
  of nkLookaround:
    markFoldedRuns(node.lookBody, behind or node.lookKind in {lkBehind, lkNegBehind})
  else:
    for child in node.childNodes:
      markFoldedRuns(child, behind)

proc foldMarksHold(node: Node, behind: bool): bool =
  ## Whether every literal and string under ``node`` carries the marks
  ## [markFoldedRuns] gives it.  A node a later pass built reads them unset,
  ## which loses its multi-character folds outside a look-behind or brings
  ## them back inside one, on canonical text too.  A debug build checks the
  ## final tree.
  if node == nil:
    return true
  case node.kind
  of nkLiteral:
    node.literalBehind == behind
  of nkEscapedLiteral:
    node.escapedBehind == behind
  of nkString:
    node.runBehind == behind and node.runUneven == unevenMark(node.runes, behind)
  of nkLookaround:
    foldMarksHold(node.lookBody, behind or node.lookKind in {lkBehind, lkNegBehind})
  else:
    for child in node.childNodes:
      if not foldMarksHold(child, behind):
        return false
    true

# The merge helpers raise nothing, so a call to them costs ``mergeLiterals``
# no error check and no finally block for each local it destroys: every
# index below is in range by its loop, and the sums stay under
# ``MaxRepeat`` doubled.
{.push boundChecks: off, overflowChecks: off, rangeChecks: off.}

proc sameAtoms(a, b: openArray[CcAtom]): bool {.gcsafe, raises: [].}

proc sameAtom(a, b: CcAtom): bool {.raises: [].} =
  if a.kind != b.kind:
    return false
  case a.kind
  of ccLiteral:
    a.rune == b.rune and a.meta == b.meta
  of ccRange:
    a.rangeFrom == b.rangeFrom and a.rangeTo == b.rangeTo and a.fromMeta == b.fromMeta and
      a.toMeta == b.toMeta
  of ccPosix, ccNegPosix:
    a.posixClass == b.posixClass
  of ccCharType:
    a.charType == b.charType
  of ccUnicodeProp, ccNegUnicodeProp:
    a.prop == b.prop
  of ccNestedClass:
    a.nestedNegated == b.nestedNegated and sameAtoms(a.nestedAtoms, b.nestedAtoms)
  of ccIntersection:
    a.interLeftNeg == b.interLeftNeg and a.interRightNeg == b.interRightNeg and
      sameAtoms(a.interLeft, b.interLeft) and sameAtoms(a.interRight, b.interRight)

proc sameAtoms(a, b: openArray[CcAtom]): bool {.raises: [].} =
  if a.len != b.len:
    return false
  for i in 0 ..< a.len:
    if not sameAtom(a[i], b[i]):
      return false
  true

proc sameLeaf(a, b: Node): bool {.raises: [].} =
  ## Whether two leaves are written the same, so under the same flags they
  ## accept the same characters.  Only the leaves a repeat runs one character
  ## at a time; anything else answers false.
  if a.kind != b.kind:
    return false
  case a.kind
  of nkLiteral:
    a.rune == b.rune
  of nkEscapedLiteral:
    a.escapedRune == b.escapedRune and a.escapedMeta == b.escapedMeta
  of nkCharType:
    a.charType == b.charType
  of nkCharClass:
    a.negated == b.negated and a.bracketClass == b.bracketClass and
      sameAtoms(a.atoms, b.atoms)
  else:
    false

proc leafRepeat(node: Node): bool {.inline.} =
  node.kind == nkQuantifier and node.quantKind != qkPossessive and node.quantBody != nil and
    node.quantBody.kind in {nkLiteral, nkEscapedLiteral, nkCharType, nkCharClass}

proc repeatChoice(node: Node): bool {.inline.} =
  node.quantMax != node.quantMin

const ExpandStringMaxLength = 100
  ## Oniguruma's ``EXPAND_STRING_MAX_LENGTH``, in bytes, bounding both the
  ## count and the result of [expandStringRepeat].

proc writtenOut(node: Node): bool {.inline.} =
  ## An exact repeat of a literal, which ``expandStringRepeat`` writes out as
  ## a string the search reads for its hints: ``x{2}x*y`` keeps the ``xx``
  ## that ``x{2,}y`` would lose (a search 90x slower on text dense in
  ## ``x``).  Left unmerged up to ``ExpandStringMaxLength``, past which it
  ## is never written out.  Under case folding it is not written out either,
  ## but kept apart all the same: an exact repeat makes no choice, so merging
  ## it gains nothing, and knowing whether the pattern folds before the
  ## literals merge costs a walk over every character (+2.3% grammar
  ## compile).
  if node.quantMin != node.quantMax or node.quantMin <= 1 or
      node.quantMin > ExpandStringMaxLength:
    return false
  let size =
    case node.quantBody.kind
    of nkLiteral:
      node.quantBody.rune.size
    of nkEscapedLiteral:
      node.quantBody.escapedRune.size
    else:
      return false
  size * node.quantMin <= ExpandStringMaxLength

proc mergeable(node: Node): bool {.inline.} =
  ## A repeat [mergeRepeatInto] may take: of a leaf, bounds not inverted.
  ## Bounds are as written, before ``normaliseInvertedRanges``: an inverted
  ## one is left alone.
  node.leafRepeat and (node.quantMax < 0 or node.quantMax >= node.quantMin)

proc mergeRepeatInto(left, r: Node): bool {.raises: [].} =
  ## Write two repeats of the same leaf side by side as one:
  ## ``X{a,b}X{c,d}`` is ``X{a+c,b+d}``, the sum going into ``left``.  Both
  ## greedy, or both lazy (an exact repeat goes with either).  For every
  ## length the first takes, longest first, the second tries the totals from
  ## its longest down, so the first total the rest accepts is the longest one
  ## it accepts, which is where ``X{a+c,b+d}`` stops too; lazy is the mirror.
  ## Nothing in either captures, so the split is never seen.  The two
  ## spellings backtrack quadratically apart: ``.*.*=.*`` against a line
  ## that only matches near its start is a quadratic walk to Oniguruma, and
  ## past reni's step limit on 10 KB where Oniguruma still answers (notes
  ## ADJACENT_REPEAT_COLLAPSE).  Oniguruma has no such rule; on valid UTF-8
  ## the answers are the same, the work is not.
  ##
  ## Refused when the first may match nothing and the second may not
  ## (``é*é+``): the sum starts a match differently, and on a subject with a
  ## stray lead byte Oniguruma answers the two spellings apart (``é*é+`` on
  ## ``F0 C3 A9``: none, ``é+``: 1..3).  ``left`` is [mergeable].
  if not r.mergeable:
    return false
  let kindsAgree =
    left.quantKind == r.quantKind or not left.repeatChoice or not r.repeatChoice
  let lo = left.quantMin + r.quantMin
  let hi =
    if left.quantMax < 0 or r.quantMax < 0:
      -1
    else:
      left.quantMax + r.quantMax
  if not kindsAgree or left.writtenOut or r.writtenOut or
      left.quantMin == 0 and r.quantMin > 0 or not sameLeaf(left.quantBody, r.quantBody) or
      lo > MaxRepeat or hi > MaxRepeat or lo == 1 and hi == 1:
    return false
  let kind = if left.repeatChoice: left.quantKind else: r.quantKind
  left.quantMin = lo
  left.quantMax = hi
  left.quantKind = kind
  true

proc takeHead(left, node: Node, took: var bool): bool {.raises: [].} =
  ## Merge into ``left`` the repeats a match of ``node`` starts with
  ## ([mergeRepeatInto]), one after another, looking through plain groups
  ## and sequences: ``.*(?:.*=.*)`` is ``.*=.*``.  A plain group opens no
  ## flag scope at its head, so its repeats run under the flags in force
  ## before it.  Answers whether ``node`` is empty now (or was already: a
  ## ``(?:)`` is looked through); ``took`` is set when anything merged.
  ## Each sequence drops what it lost in one move, so a long run of repeats
  ## costs linear time.
  case node.kind
  of nkQuantifier:
    if mergeRepeatInto(left, node):
      took = true
      true
    else:
      false
  of nkGroup:
    let body = node.groupBody
    if body == nil:
      return true
    if not takeHead(left, body, took):
      return false
    if body.kind != nkConcat:
      node.groupBody = Node(kind: nkConcat, children: @[])
    true
  of nkConcat:
    let n = node.children.len
    var i = 0
    while i < n and takeHead(left, node.children[i], took):
      inc i
    if i > 0 and took:
      # What is gone in front is empty: drop it in one move.
      for k in i ..< n:
        node.children[k - i] = move node.children[k]
      node.children.setLen(n - i)
    i == n
  else:
    false

proc spends(left, right: Node): bool {.inline.} =
  ## Whether ``right``, the node after ``left`` in a sequence, went into
  ## ``left`` whole ([takeHead]) and can go.  Only a repeat merges on the
  ## left, so a group ending in one (``(?:.*).*``) and a lone ``(?:)``
  ## between two (``.*(?:).*``) keep them apart: neither shape appears in
  ## 6,030 grammar patterns, and each added check here costs compile time.
  if left.kind != nkQuantifier or right.kind notin {nkQuantifier, nkGroup} or
      not left.mergeable:
    return false
  var took = false
  takeHead(left, right, took) and took

proc mergeRepeats(nodes: var seq[Node]) {.noinline, raises: [].} =
  ## Merge each repeat in ``nodes``, a sequence, with the repeats that follow
  ## it ([takeHead]), dropping what that leaves empty, in one pass: read
  ## only up to the first drop, then compacting.  Once a sequence, after
  ## ``mergeLiterals``' loop: a call inside it costs the loop an error check
  ## and a finally block for each local it destroys.
  let n = nodes.len
  var k = 1
  while k < n and not spends(nodes[k - 1], nodes[k]):
    inc k
  if k >= n:
    return
  var w = k
  for j in k + 1 ..< n:
    if not spends(nodes[w - 1], nodes[j]):
      nodes[w] = move nodes[j]
      inc w
  nodes.setLen(w)

{.pop.}

var behindDepth {.threadvar.}: int
  ## How many look-behinds [mergeLiterals] is inside; repeats merge only at
  ## 0.  A thread-local rather than a parameter: threaded through every call
  ## it cost +0.13% grammar compile.  [re] zeroes it before the pass, so a
  ## raise inside a look-behind leaves no count behind.

proc mergeLiterals(node: Node): Node =
  ## Merge consecutive nkLiteral/nkEscapedLiteral children in nkConcat into nkString,
  ## and two repeats of one leaf side by side into one ([mergeRepeatInto]),
  ## outside look-behinds ([behindDepth]).  Absent operators too: on valid UTF-8
  ## Oniguruma answers alike on both spellings there (notes
  ## ADJACENT_REPEAT_COLLAPSE).  Not inside a look-behind: ``checkLength``
  ## reads its shape later, and the reduction pins a leading repeat to its
  ## lower bound, so a merged ``a+a{0,70000}`` would never have its long
  ## bound measured, and would compile where Oniguruma returns -122.
  if node == nil:
    return nil
  case node.kind
  of nkConcat:
    var merged: seq[Node]
    var run: seq[Rune]
    # Whether the run spans more than one of Oniguruma's string nodes.  A
    # character written as a code (``\t``, ``\x66``, ``\101``, each one of
    # ``\x{66 6f}``) is a string node of its own there, and so the character
    # after it starts another: ``f\t`` and ``\x66o`` are lists.  ``\.``
    # parses as a plain literal, which Oniguruma keeps in the string too.
    var parted = false
    var afterCode = false
    for child in node.children.view:
      let mc = mergeLiterals(child)
      if mc.kind == nkLiteral:
        parted = parted or run.len > 0 and (mc.literalCut or afterCode)
        afterCode = false
        run.add mc.rune
      elif mc.kind == nkEscapedLiteral:
        parted = parted or run.len > 0
        afterCode = true
        run.add mc.escapedRune
      elif mc.kind == nkString:
        parted = parted or mc.runParted or run.len > 0 and afterCode
        afterCode = false
        run.add mc.runes
      else:
        afterCode = false
        if run.len >= 2:
          merged.add newStringNode(run)
          merged[^1].runParted = parted
          run = @[]
        elif run.len == 1:
          merged.add Node(kind: nkLiteral, rune: run[0])
          run = @[]
        parted = false
        merged.add mc
    if run.len >= 2:
      merged.add newStringNode(run)
      merged[^1].runParted = parted
    elif run.len == 1:
      merged.add Node(kind: nkLiteral, rune: run[0])
    if merged.len > 1 and behindDepth == 0:
      mergeRepeats(merged)
    if merged.len == 1:
      return merged[0]
    Node(kind: nkConcat, children: merged)
  of nkAlternation:
    var alts = newSeq[Node](node.alternatives.len)
    for i, alt in node.alternatives.view:
      alts[i] = mergeLiterals(alt)
    Node(kind: nkAlternation, alternatives: alts)
  of nkCapture:
    Node(
      kind: nkCapture,
      captureIndex: node.captureIndex,
      captureBody: mergeLiterals(node.captureBody),
    )
  of nkNamedCapture:
    Node(
      kind: nkNamedCapture,
      captureName: node.captureName,
      namedCaptureIndex: node.namedCaptureIndex,
      namedCaptureBody: mergeLiterals(node.namedCaptureBody),
    )
  of nkGroup:
    Node(
      kind: nkGroup,
      groupBody: mergeLiterals(node.groupBody),
      groupFromCapture: node.groupFromCapture,
    )
  of nkFlagGroup:
    Node(
      kind: nkFlagGroup,
      flagsOn: node.flagsOn,
      flagsOff: node.flagsOff,
      flagBody:
        if node.flagBody != nil:
          mergeLiterals(node.flagBody)
        else:
          nil,
      graphemeMode: node.graphemeMode,
    )
  of nkQuantifier:
    Node(
      kind: nkQuantifier,
      quantMin: node.quantMin,
      quantMax: node.quantMax,
      quantKind: node.quantKind,
      quantBody: mergeLiterals(node.quantBody),
    )
  of nkLookaround:
    Node(
      kind: nkLookaround,
      lookKind: node.lookKind,
      lookBody:
        if node.lookKind in {lkBehind, lkNegBehind}:
          inc behindDepth
          let body = mergeLiterals(node.lookBody)
          dec behindDepth
          body
        else:
          mergeLiterals(node.lookBody),
    )
  of nkAtomicGroup:
    Node(kind: nkAtomicGroup, atomicBody: mergeLiterals(node.atomicBody))
  of nkConditional:
    Node(
      kind: nkConditional,
      condKind: node.condKind,
      condRefIndex: node.condRefIndex,
      condScope: node.condScope,
      condRefName: node.condRefName,
      condYes: mergeLiterals(node.condYes),
      condNo: mergeLiterals(node.condNo),
      condBody: mergeLiterals(node.condBody),
    )
  of nkAbsent:
    Node(
      kind: nkAbsent,
      absentKind: node.absentKind,
      absentLoopsOnExpr: node.absentLoopsOnExpr,
      absentLoopLo: node.absentLoopLo,
      absentLoopHi: node.absentLoopHi,
      absentBody: mergeLiterals(node.absentBody),
      absentExpr: mergeLiterals(node.absentExpr),
    )
  else:
    node

proc collectGroupModes(node: Node, modes: var seq[GraphemeMode], mode: GraphemeMode) =
  ## Walk the AST for the grapheme mode each capture group is written under,
  ## which ``mode`` holds where ``node`` sits.  A flag group that names none
  ## leaves it, as the matcher's does.  An isolated ``(?y{g})`` wraps what
  ## follows it (``parseConcat``), so no concat threads one along.
  if node == nil:
    return
  var active = mode
  case node.kind
  of nkCapture:
    if node.captureIndex >= modes.len:
      modes.setLen(node.captureIndex + 1)
    modes[node.captureIndex] = active
  of nkNamedCapture:
    if node.namedCaptureIndex >= modes.len:
      modes.setLen(node.namedCaptureIndex + 1)
    modes[node.namedCaptureIndex] = active
  of nkFlagGroup:
    if node.graphemeMode != gmNone:
      active = node.graphemeMode
  else:
    discard
  for child in node.childNodes:
    collectGroupModes(child, modes, active)

proc calledGroupMode(
    call: Node, modes: seq[GraphemeMode], names: seq[(string, int)]
): GraphemeMode =
  ## The mode the group ``call`` enters is written under.  ``\g<0>`` enters
  ## the whole pattern, under none, and a name declared twice its first group,
  ## as the matcher does.
  var group = -1
  if call.callIndex > 0:
    group = call.callIndex - 1
  elif call.callIndex < 0 and call.callName.len > 0:
    for idx in names.namedGroupsRead(call.callName, EveryNamedGroup):
      group = idx
      break
  if group >= 0 and group < modes.len:
    modes[group]
  else:
    gmNone

proc settleCallModes(
    node: Node, modes: seq[GraphemeMode], names: seq[(string, int)], mode: GraphemeMode
) =
  ## Oniguruma settles the grapheme mode while compiling, so a group reads
  ## ``\X``, ``\y`` and ``\Y`` under the mode written around it, whoever calls
  ## it: ``(?<n>\X)(?y{w}:\g<n>)`` takes one character.  The matcher carries the
  ## mode at run time and a call does not touch it, so a call written under
  ## another mode than its group's becomes ``(?y{m}:\g<n>)`` here, and the flag
  ## group sets the mode and puts the caller's back, on the way out and when
  ## backtracking.  In place, as a call has no one parent kind.
  ##
  ## A call into its own mode stays bare, so what holds no mode costs nothing.
  if node == nil:
    return
  var active = mode
  case node.kind
  of nkSubexpCall:
    let target = calledGroupMode(node, modes, names)
    if target != active:
      let call = Node(kind: nkSubexpCall)
      call[] = node[]
      node[] = Node(
        kind: nkFlagGroup,
        flagBody: call,
        graphemeMode: if target == gmNone: gmOff else: target,
      )[]
    return
  of nkFlagGroup:
    if node.graphemeMode != gmNone:
      active = node.graphemeMode
  else:
    discard
  for child in node.childNodes:
    settleCallModes(child, modes, names, active)

proc markQuantBodyPure(node: Node, copies: var Walk): bool =
  ## Records on every quantifier, lookaround and consuming conditional whether
  ## its body can write state that a rollback snapshot restores: captures,
  ## ``keepStart`` (``\K``), flags / grapheme mode or ``subjectEnd``.
  ## ``nkSubexpCall`` counts conservatively.  Returns that verdict for
  ## ``node``'s own subtree; the flag on the node is its negation.
  ##
  ## On the same walk, which every pattern pays for anyway, the iterations of
  ## each repeat Oniguruma writes out as copies (``quantCopies``, see
  ## [copiesOf]), where ``copies.on``, sized under the folding flags of the
  ## scope each repeat stands in.
  if node == nil:
    return false
  result =
    case node.kind
    of nkCapture, nkNamedCapture, nkFlagGroup, nkAbsent, nkSubexpCall:
      true
    of nkAnchor:
      node.anchor == akKeep
    else:
      false
  # A conditional's flag is about ``condBody`` alone -- the branches run in
  # the enclosing machine and undo themselves -- so pick its verdict out of
  # the walk rather than from the OR below.
  let wantCond = node.kind == nkConditional
  var condImpure = false
  # The parser wraps what an isolated ``(?i)`` reaches in a group with a
  # body, so a body is all a scope covers.
  let scoped = node.kind == nkFlagGroup and node.flagBody != nil
  var saved: RegexFlags
  if scoped:
    saved = copies.enterFlags(node)
  for child in node.childNodes:
    let childImpure = markQuantBodyPure(child, copies)
    if wantCond and child == node.condBody:
      condImpure = childImpure
    if childImpure:
      result = true
  if scoped:
    copies.leaveFlags(saved)
  case node.kind
  of nkQuantifier:
    # ``result`` is the OR over the children, and the quantifier node itself
    # writes nothing, so it is exactly the body's verdict.
    node.quantBodyPure = not result
    if copies.on and node.quantBody != nil and
        node.quantBody.kind notin
        {nkLiteral, nkEscapedLiteral, nkString, nkCharClass, nkCharType}:
      # One leaf consumes, so only another body may match empty.
      let n = copiesOf(node, copies)
      if n > 0:
        copies.any = true
        if node.quantKind == qkPossessive:
          # ``X++`` is Oniguruma's ``(?>X+)``, and an inverted range
          # ``(?>X{lo,hi})`` (``normaliseInvertedRanges``), and so here: the
          # greedy repeat carries the copies, which the possessive loop does
          # not read.  Its one check site stays as it was, as the hot loop
          # around it costs every pattern 0.3% for any change there.
          let inner = Node(
            kind: nkQuantifier,
            quantMin: node.quantMin,
            quantMax: node.quantMax,
            quantKind: qkGreedy,
            quantCopies: int8(n),
            quantBody: node.quantBody,
            quantBodyPure: node.quantBodyPure,
          )
          node[] = Node(kind: nkAtomicGroup, atomicBody: inner)[]
        else:
          node.quantCopies = int8(n)
  of nkLookaround:
    # Same reasoning: the only child is ``lookBody``.
    node.lookBodyPure = not result
  of nkConditional:
    node.condBodyPure = not condImpure
  else:
    discard

proc markCalledGroups(node: Node, called: seq[bool]) =
  ## Mark every capture a call can run, by [checkNeverEndingRecursion]'s
  ## slots: Oniguruma compiles such a group as a call where it is written
  ## too (``compile_bag_memory_node``), so it holds a nest level there.
  if node == nil:
    return
  case node.kind
  of nkCapture:
    node.captureCalled = called[node.captureIndex + 1]
  of nkNamedCapture:
    node.namedCaptureCalled = called[node.namedCaptureIndex + 1]
  else:
    discard
  for child in node.childNodes:
    markCalledGroups(child, called)

proc markGroupBodyKeepsFlags(node: Node): bool =
  ## Records on every group node -- ``nkGroup`` and both capturing spellings --
  ## whether anything below it can write ``ctx.flags``.  Returns that verdict
  ## for ``node``'s own subtree; the flag on the node is its negation.
  ##
  ## Only ``nkFlagGroup`` writes them, and ``nkSubexpCall``, which enters a
  ## body this walk never sees and so counts conservatively.
  if node == nil:
    return false
  result = node.kind in {nkFlagGroup, nkSubexpCall}
  for child in node.childNodes:
    if markGroupBodyKeepsFlags(child):
      result = true
  # A group node writes nothing itself, so the OR over its children is its
  # body's verdict.
  case node.kind
  of nkGroup:
    node.groupBodyKeepsFlags = not result
  of nkCapture:
    node.captureBodyKeepsFlags = not result
  of nkNamedCapture:
    node.namedCaptureBodyKeepsFlags = not result
  else:
    discard

type EmptyCheckEnv = object ## What [markGroupReads] reads beside the tree.
  spans: GroupSpans ## measures a repeat's body, through the groups it reads
  owner: seq[Node]
    ## By group number: the innermost repeat that may match empty around the
    ## group's definition, or nil.
  opensUnset: seq[bool] ## By group number: read; see ``Regex.opensUnset``.
  status: seq[uint32] ## By body [NodeId]; see ``Regex.emptyStatus``.
  openOrder: bool ## A ``\k<name+0>`` reads a name several groups declare.

proc assignEmptyOwners(node: Node, unclaimed: var seq[int], env: var EmptyCheckEnv) =
  ## Oniguruma's ``set_empty_repeat_node_trav``: give each group the innermost
  ## repeat around it that may match empty.  Bottom up, so inner repeats are
  ## measured first and [repeatBodyMayBeEmpty] reuses their spans.
  ## ``unclaimed`` holds the groups defined so far that no repeat has claimed.
  ## A look-around leaves the groups inside it unowned, as ``ANCR_PREC_READ``
  ## and ``ANCR_LOOK_BEHIND`` do for the positive ones.  Oniguruma owns a
  ## negative one's groups, harmlessly since it keeps none of them; reni's
  ## ``(?(?!X)...)`` keeps X's captures, and two such owned groups could move
  ## each other back and forth forever.  ``X{1}`` claims nothing, as Oniguruma
  ## parses a written one to ``X``.  The ones that reach here were made: the
  ## look-behind reduction pins ``a+`` to one, over a body that is never
  ## empty and holds no group, and [reduceNestedQuantifier] makes
  ## ``(?:a*){1,3}`` one.  Oniguruma lets that last kind claim, and no answer
  ## moves: a group under its ``*`` or ``+`` goes to that repeat when the
  ## repeat's body may be empty, and cannot change in an iteration that
  ## matches empty when it may not.
  if node == nil:
    return
  let mark = unclaimed.len
  case node.kind
  of nkCapture:
    unclaimed.add(node.captureIndex + 1)
  of nkNamedCapture:
    unclaimed.add(node.namedCaptureIndex + 1)
  else:
    discard
  for child in node.childNodes:
    assignEmptyOwners(child, unclaimed, env)
  case node.kind
  of nkQuantifier:
    if node.quantMax != 0 and not node.isOneRepeat and
        node.repeatBodyMayBeEmpty(env.spans):
      for i in mark ..< unclaimed.len:
        if unclaimed[i] < env.owner.len:
          env.owner[unclaimed[i]] = node
      unclaimed.setLen(mark)
  of nkLookaround:
    unclaimed.setLen(mark)
  else:
    discard

proc noteGroupRead(group: int, visible: seq[Node], floor: int, env: var EmptyCheckEnv) =
  ## A backreference or condition at a place where ``visible[floor ..^ 1]`` are
  ## the repeats Oniguruma sees it inside reads ``group``.
  if group <= 0 or group >= env.owner.len:
    return
  env.opensUnset[group] = true
  let q = env.owner[group]
  if q == nil or group >= 32:
    return
  for i in floor ..< visible.len:
    if visible[i] == q:
      return
  let body = q.quantBody.id.int
  env.status[body] = env.status[body] or (1'u32 shl group)

proc scanGroupReads(
    node: Node, r: Regex, visible: var seq[Node], floor: int, env: var EmptyCheckEnv
) =
  ## Oniguruma's ``set_empty_status_check_trav``: a read of a group counts for
  ## the group's owner unless the read is inside that repeat, and "inside" is
  ## decided as ``is_ancestor_node`` decides it -- by parent pointers, of which
  ## ``set_parent_node_trav`` sets only one per list or alternation: from its
  ## first element.  Every later element's chain ends at its own cell.  So a
  ## read counts as inside exactly when every list and alternation between it
  ## and the repeat is entered at its first element: ``(?:\1a|())*`` reads
  ## group 1 inside, ``(?:a\1|())*`` from outside.  ``visible[floor ..^ 1]``
  ## are the repeats ``node`` is inside in that sense.  A name reads the
  ## groups ``r`` resolved it to.
  if node == nil:
    return
  case node.kind
  of nkConcat:
    # An isolated ``(?i)`` needs nothing of its own: the parser already wraps
    # the rest of the group in it, as Oniguruma's option node does.
    for i, child in node.children.view:
      scanGroupReads(child, r, visible, if i == 0: floor else: visible.len, env)
  of nkAlternation:
    for i, alt in node.alternatives.view:
      scanGroupReads(alt, r, visible, if i == 0: floor else: visible.len, env)
  of nkQuantifier:
    visible.add(node)
    scanGroupReads(node.quantBody, r, visible, floor, env)
    discard visible.pop()
  of nkBackreference:
    noteGroupRead(node.backrefIndex, visible, floor, env)
  of nkNamedBackref:
    var groups = 0
    for i in r.nameRefsOf(node.backrefRefs):
      noteGroupRead(int(i) + 1, visible, floor, env)
      inc groups
    # The stamps ride on the read marked just above: [clearOnOpen] stamps
    # exactly the groups ``opensUnset`` names.
    if groups > 1 and node.namedBackrefLeveled and node.namedBackrefLevel == 0:
      env.openOrder = true
  else:
    if node.kind == nkConditional:
      case node.condKind
      of ckBackref:
        noteGroupRead(node.condRefIndex, visible, floor, env)
      of ckNamedRef:
        for i in r.nameRefsOf(node.condRefs):
          noteGroupRead(int(i) + 1, visible, floor, env)
      else:
        discard
    for child in node.childNodes:
      scanGroupReads(child, r, visible, floor, env)

proc markGroupReads(
    r: var Regex, namedCaptures: seq[(string, int)], captureCount: int
) =
  ## Fill ``Regex.emptyStatus``, ``Regex.opensUnset`` and ``Regex.openedLast``
  ## from the references and conditionals that read groups.  Runs on the
  ## numbered final tree, so a repeat's body is measured once and a name
  ## reads the groups ``resolveNameRefs`` gave it.
  var env = EmptyCheckEnv(
    spans: initGroupSpans(r.ast, namedCaptures, r.nodes.len),
    owner: newSeq[Node](captureCount + 1),
    opensUnset: newSeq[bool](captureCount + 1),
    status: newSeq[uint32](r.nodes.len),
  )
  var unclaimed: seq[int]
  assignEmptyOwners(r.ast, unclaimed, env)
  var visible: seq[Node]
  scanGroupReads(r.ast, r, visible, 0, env)
  # The matcher's pure fast paths skip the empty check (``quantSnapshot``);
  # a body that writes nothing defines no group, so it never owns one.
  for node in r.nodes:
    if node != nil and node.kind == nkQuantifier and node.quantBodyPure and
        node.quantBody != nil:
      let id = node.quantBody.id.int
      doAssert id <= 0 or id >= env.status.len or env.status[id] == 0,
        "pure repeat body with an empty-check set"
    # Without ``openOrder`` the matcher reads a level-0 name's first group
    # alone (``leveledBackrefEnd``), so the walk has to have seen each one.
    if node != nil and node.kind == nkNamedBackref and node.namedBackrefLeveled and
        node.namedBackrefLevel == 0:
      doAssert env.openOrder or r.nameRefCount(node.backrefRefs) <= 1,
        "a level-0 read of several groups without openOrder"
  var watched = false
  for groups in env.status:
    if groups != 0:
      watched = true
      break
  if watched:
    r.setEmptyStatus(move env.status)
  if env.openOrder:
    # Every group [clearOnOpen] stamps, from the first to the last.
    let first = env.opensUnset.find(true)
    var last = first
    for group in first + 1 .. captureCount:
      if env.opensUnset[group]:
        last = group
    r.setOpenedGroups(first .. last)
  if true in env.opensUnset:
    r.setOpensUnset(move env.opensUnset)

proc sameFirstChar(a, b: FirstCharInfo): bool =
  ## Structural equality for two hints.  Spelled out because ``FirstCharInfo``
  ## is a case object, for which Nim generates no ``==``.
  if a.kind != b.kind:
    return false
  case a.kind
  of fcByte:
    a.byte == b.byte
  of fcByteSet:
    a.bytes == b.bytes
  of fcNone, fcAnchorStart, fcLineStart:
    true

const AltTrieMaxStates = 4096
  ## Ceiling on the distinct prefixes one trie may hold, so a machine-written
  ## alternation of thousands of literals does not pay for the table at every
  ## ``re()``.  Past it the alternation keeps the hints; refusing a trie only
  ## ever costs speed.

const AltTrieRowMinEdges = 2
  ## Edges a state must have before it earns a transition row.  A one-edge
  ## state -- the inside of a word no other branch shares -- answers the walk
  ## in the single compare the indexed load itself costs, so a row there
  ## spends a kilobyte to tie.  From two edges up it is measured ahead (-0.5%
  ## of ``alternation/large``).

const AltTrieStatesPerRow = 8
  ## States a trie must hold per row it is granted, so a table never dwarfs
  ## the trie it accelerates: a row is a fixed kilobyte where a state is
  ## twenty bytes and an edge eight.  Without a ratio every two-branch
  ## alternation buys one -- 2000 copies of ``(?:a|b)`` cost 3.53 MB of
  ## ``re()``, 1.45 MB at this ratio -- while the alternation benchmarks keep
  ## every row they had (77.421M ``Ir`` either way).  One row per sixteen
  ## states drops rows and costs +0.24% ``Ir``.

const AltTrieMaxRows = 64
  ## Ceiling on the rows one trie holds (64 KiB).  Past it the widest and
  ## shallowest states take the budget -- a walk re-scans those at every
  ## position reaching them -- and the rest keep the walk, which only ever
  ## costs speed.

const AltTrieMaxWordLen = 16
  ## Longest branch a trie will take, mirroring ``BulkCompareLen`` in the
  ## matcher: from that length a branch compares as one ``memcmp``, which a
  ## walk spending a state lookup and an edge scan per byte cannot match --
  ## and long branches share long prefixes, so the walk pays that depth at
  ## every position.  Below the bound both paths compare byte at a time, and
  ## the walk does every branch at once.

proc buildAltTrie(alternatives: seq[Node]): AltTrie =
  ## Trie over ``alternatives`` when every one of them is a non-empty plain
  ## literal, else ``nil``.  Built as a linked tree and then flattened, so the
  ## matcher walks arrays and not a graph of ``ref``s.
  ##
  ## No lower bound on the branch count, from the structure of the work and
  ## not a measurement: a hint test reads the same byte the branch's own
  ## compare would read next, so two hints do not cost less than one walk --
  ## the walk *is* that compare, and it also names the branch.  (Two-branch
  ## patterns do measure faster, but inside the swing this benchmark shows
  ## from code alignment alone.)  The bound on branch *length* is real,
  ## though: see [AltTrieMaxWordLen].
  if alternatives.len < 2:
    return nil
  var words = newSeq[string](alternatives.len)
  for i, alt in alternatives:
    words[i] = literalBytes(alt)
    if words[i].len == 0:
      # A root terminal could express a zero-width branch, but
      # ``stringAdvance`` refuses an empty run, so the trie would not agree
      # with the path it replaces.  Leave the alternation to the hints.
      return nil
    if words[i].len >= AltTrieMaxWordLen:
      return nil
  type BuildState = object
    kids: seq[tuple[label: uint8, next: int32]]
    terms: seq[int32]
    depth: int32

  var build = @[BuildState()]
  for i, w in words:
    var s = 0'i32
    for ch in w:
      let b = uint8(ch)
      var nxt = -1'i32
      for k in build[s].kids:
        if k.label == b:
          nxt = k.next
          break
      if nxt < 0:
        if build.len >= AltTrieMaxStates:
          return nil
        build.add BuildState(depth: build[s].depth + 1)
        nxt = int32(build.len - 1)
        build[s].kids.add (b, nxt)
      s = nxt
    # Ascending by construction: the branches are walked in their own order.
    build[s].terms.add int32(i)
  result = AltTrie(states: newSeq[AltTrieState](build.len))
  for s in 0 ..< build.len:
    # Sorted, so a walk can stop at the first label past the byte it wants.
    build[s].kids.sort(
      proc(a, b: tuple[label: uint8, next: int32]): int =
        cmp(a.label, b.label)
    )
    result.states[s] = AltTrieState(
      edgeOff: int32(result.edges.len),
      edgeLen: int32(build[s].kids.len),
      termOff: int32(result.terms.len),
      termLen: int32(build[s].terms.len),
      depth: build[s].depth,
      rowOff: -1'i32,
    )
    for k in build[s].kids:
      result.edges.add AltTrieEdge(label: k.label, next: k.next)
    for t in build[s].terms:
      result.terms.add t
  # Rows are granted by what they save and not in state order: the states are
  # numbered by a walk over the branches in their own order, so spending the
  # budget as the numbering hands it out would give every row to the first
  # branches' subtrees and leave the widest later states -- the root's own
  # children among them -- on the edge scan.
  var rowed = newSeq[int32]()
  for s in 0 ..< build.len:
    if build[s].kids.len >= AltTrieRowMinEdges:
      rowed.add int32(s)
  rowed.sort(
    proc(a, b: int32): int =
      # Widest first, then shallowest: a shallow state is reached from more
      # of the subject's positions, so its scan runs most often.
      var c = cmp(build[b].kids.len, build[a].kids.len)
      if c == 0:
        c = cmp(build[a].depth, build[b].depth)
      if c == 0:
        c = cmp(a, b)
      c
  )
  let budget = min(AltTrieMaxRows, build.len div AltTrieStatesPerRow)
  if rowed.len > budget:
    rowed.setLen(budget)
  for s in rowed:
    let rowOff = int32(result.rows.len)
    result.states[s].rowOff = rowOff
    result.rows.setLen(result.rows.len + 256)
    for b in rowOff ..< rowOff + 256:
      result.rows[b] = -1'i32 # no edge, which ``setLen``'s zero would name
    for k in build[s].kids:
      result.rows[rowOff + int32(k.label)] = k.next
  let root = result.states[0]
  for e in root.edgeOff ..< root.edgeOff + root.edgeLen:
    result.firstBytes.incl result.edges[e].label

const AltMaskMinBranches = 8
  ## Fewest branches an alternation takes an [AltMask] for.  Below it the
  ## hints are scanned one by one, which costs no table.

const AltMaskMaxWords = 64
  ## Widest row an [AltMask] takes (4,096 branches, 128 KiB a table).  Past
  ## it the hints are scanned, which only ever costs speed.

iterator setBytes(s: set[uint8]): int {.inline.} =
  ## The members of ``s``, ascending, a word at a time: iterating the set
  ## itself tests all 256 bytes.
  when cpuEndian == littleEndian:
    let words = cast[array[4, uint64]](s)
    for k in 0 ..< 4:
      var x = words[k]
      while x != 0:
        yield k * 64 + countTrailingZeroBits(x)
        x = x and (x - 1)
  else:
    for b in s:
      yield int(b)

proc fillRows(bits: var seq[uint64], rows, words: int, every: seq[uint64]) =
  ## OR ``every``, a row of the branches that take every byte, into each of
  ## the first ``rows`` rows: once for them all rather than once a branch.
  for w in 0 ..< words:
    if every[w] != 0:
      for r in 0 ..< rows:
        bits[r * words + w] = bits[r * words + w] or every[w]

proc buildAltMask(hints: seq[FirstCharInfo]): AltMask =
  ## [altBranchPossible]'s answers for every byte, and for the subject's
  ## end, one bit per alternative.
  let words = (hints.len + 63) div 64
  if words > AltMaskMaxWords:
    return nil
  result = AltMask(words: words, bits: newSeq[uint64](257 * words))
  var every = newSeq[uint64](words)
  for i, h in hints:
    let w = i shr 6
    let bit = 1'u64 shl (i and 63)
    case h.kind
    of fcByte:
      result.bits[int(h.byte) * words + w] = result.bits[int(h.byte) * words + w] or bit
    of fcByteSet:
      for b in setBytes(h.bytes):
        result.bits[b * words + w] = result.bits[b * words + w] or bit
    else:
      every[w] = every[w] or bit
  fillRows(result.bits, 257, words, every)

proc tellsApart(mask: AltMask): bool =
  ## Whether some byte's row, or the end's, differs from another's: a mask
  ## whose rows are all one passes over a branch nowhere or everywhere.
  let words = mask.words
  for r in 1 .. 256:
    for w in 0 ..< words:
      if mask.bits[r * words + w] != mask.bits[w]:
        return true
  false

proc altTriesUsable(node: Node): bool =
  ## Whether a trie stays sound for the life of a match.  It reads the
  ## literal's own bytes, so it may only run with ``rfIgnoreCase`` off, and
  ## the matcher's test of that flag is worth nothing unless the flag cannot
  ## come on *after* it, while a choice point of the alternation is still on
  ## the stack.
  ##
  ## A scoped ``(?i:...)`` cannot: it pushes its restore as it is entered.
  ## The isolated ``(?i)`` sets the flag with nothing left to undo it, so it
  ## extends across the branches of an alternation it follows -- and a branch
  ## the trie passed over on the bytes could match once folding is on.  One
  ## such spelling anywhere takes tries off the table for the whole pattern.
  ##
  ## ``parseConcat`` rewrites every isolated group into a scoped one, so no
  ## pattern spells this today; the guard is against the matcher's own
  ## ``flagBody == nil`` arm, which is still there and still undoes nothing.
  if node == nil:
    return true
  if node.kind == nkFlagGroup and node.flagBody == nil and
      (node.flagsOn * {rfIgnoreCase, rfIgnoreCaseAscii}).card > 0:
    return false
  for child in node.childNodes:
    if not altTriesUsable(child):
      return false
  true

proc secondByteRows(node: Node, flags: RegexFlags) {.gcsafe.}

proc annotateTree(
    node: Node,
    hintFlags: RegexFlags,
    flags: RegexFlags,
    cache: var FirstCharCache,
    levelBackrefs: var bool,
    masked: var bool,
    isolated: var bool,
    triesUsable: bool,
) =
  ## Single post-parse walk over the finished AST: precomputes each character
  ## class's ASCII membership bitmap, so the matcher can answer ASCII input
  ## with one bit test instead of walking the atoms (stored before negation,
  ## which ``classAdvance`` applies to the lookup's answer), records
  ## each alternative's first-byte hint so the matcher can pass over a branch
  ## that cannot start here, and reports whether the pattern uses a
  ## recursion-level backreference.
  ##
  ## ``hintFlags`` is not tracked down the tree the way ``extractFirstChar``
  ## tracks it across a concatenation: it carries ``rfIgnoreCase`` from the
  ## start and stays put.  That flag is the only one the first-byte analysis
  ## reads, and reading it as set only ever widens a hint or abandons it, so
  ## a hint computed this way is a superset of the truth under any flags the
  ## match actually runs with -- including an ``(?i)`` the pattern switches
  ## on partway through, which no compile-time walk of the tree would see at
  ## the right place anyway.
  ##
  ## ``flags`` is tracked: those in force at ``node``, changed by the scoped
  ## flag groups above it, which [secondByteRows] reads.  A called group
  ## runs under the flags it was written under (``Regex.groupFlags``), which
  ## is where this walk meets it.  ``masked`` is raised where a second-byte
  ## row is laid, and ``isolated`` where a flag group with no body sits,
  ## whose flags reach past this walk's scopes ([clearSecondRows]).
  if node == nil:
    return
  # Children first: the alternation arm below memoises a hint into ``cache``
  # off every node under it, and ``classFirstChar``'s fallback reads the
  # ``asciiSet`` this walk fills.  Parent-first would cache the ``fcNone``
  # that fallback returns before the set was there and hand that stale answer
  # to every enclosing alternation afterwards.
  let inner =
    if node.kind == nkFlagGroup and node.flagBody != nil:
      flags + node.flagsOn - node.flagsOff
    else:
      flags
  for child in node.childNodes:
    annotateTree(
      child, hintFlags, inner, cache, levelBackrefs, masked, isolated, triesUsable
    )
  case node.kind
  of nkAlternation:
    # Allocated on first use, so a pattern with no alternation in it pays for
    # no table at all.
    if cache.isNil:
      cache = newTable[(uint, RegexFlags), FirstCharInfo]()
    var hints = newSeq[FirstCharInfo](node.alternatives.len)
    var discriminates = false
    for i, alt in node.alternatives.view:
      hints[i] = extractFirstChar(alt, hintFlags, cache)
      if i > 0 and not sameFirstChar(hints[i], hints[0]):
        discriminates = true
    # Hints that are all the same one can never pass over a branch: whatever
    # byte is in front of the matcher, either every branch survives the test
    # or none does.  Keeping them would buy a pointer chase into ``altFirst``
    # per branch per visit and nothing else -- measurably so, since a
    # ``FirstCharInfo`` carries a 32-byte set and a handful of them span
    # several cache lines.  The alternation that could still gain, one whose
    # branches all fail together partway through a pattern, gives back less
    # than the test costs everywhere else.
    # Left beside the hints, not in place of them: the trie is only sound
    # with folding off, and the hints answer the same alternation under
    # ``(?i)``.
    if triesUsable:
      node.altTrie = buildAltTrie(node.alternatives)
    if hints.len >= AltMaskMinBranches and node.altTrie == nil:
      # Kept even when the first bytes tell no branch apart:
      # [secondByteRows] may still, and the mask costs no scan of them.
      # Not beside a trie, which answers the alternation in the mask's place
      # but where a scoped ``(?i)`` is on.
      node.altMask = buildAltMask(hints)
    if discriminates or node.altMask != nil:
      node.altFirst = hints
    if node.altMask != nil:
      secondByteRows(node, flags)
      masked = masked or node.altMask != nil and node.altMask.second.len != 0
  of nkCharClass:
    # A bare ``\p{...}``: one atom, no fold variant, nothing past the first
    # element.  Read the shape off here so [classAdvance] need not.
    # Not negated either: a bare class never is, but [solePropCharEnd] reads
    # the atom alone, so the guard keeps that true in release builds too.
    node.solePropOk =
      not node.bracketClass and not node.negated and node.atoms.len == 1 and
      node.atoms[0].kind in {ccUnicodeProp, ccNegUnicodeProp}
    # The shape reader first; [exactAsciiClassSet] only for what it gives up
    # on -- a ``\p{...}``, a nested class, an intersection.  Asking every atom
    # about every ASCII byte costs microseconds per pattern (``re()`` on
    # ``[a-z&&[^aeiou]]+`` goes 0.4 -> 4.0 us, -d:danger), which is worth it
    # against a decode at every position of every attempt, but only where it
    # buys something.
    var ascii: set[uint8]
    var nonAscii, predicate: bool
    if classAsciiMatches(node, ascii, nonAscii, predicate) or
        exactAsciiClassSet(node.atoms, ascii):
      # Masked, so the field means the same whichever producer filled it:
      # [classAsciiMatches] fills 0x80..0xFF for a range written across the
      # ASCII boundary, [exactAsciiClassSet] never does.  The mask is the
      # field's contract: a reader wanting the high bytes asks the atoms
      # ([classCrossesAsciiBoundary]) instead.
      node.asciiSet = ascii * AllAsciiBytes
      node.asciiSetOk = true
  of nkBackreference:
    if node.backrefLevel != 0:
      levelBackrefs = true
  of nkNamedBackref:
    if node.namedBackrefLevel != 0:
      levelBackrefs = true
  of nkFlagGroup:
    # Its flags reach past the alternation it sits in, which [annotateTree]
    # does not follow ([clearSecondRows]).
    if node.flagBody == nil:
      isolated = true
  else:
    discard

proc exactAsciiLeaf(node: Node, s: var set[uint8]): bool =
  ## Exact ASCII byte set a leaf accepts, or false when it is not one ASCII
  ## byte. Refuses negated classes, non-ASCII members, and predicates:
  ## ``charTypeBytes`` reports start bytes (a superset), so it cannot prove
  ## exactness. Callers must have ruled out case folding first.
  case node.kind
  of nkLiteral, nkEscapedLiteral:
    let cp = int32(if node.kind == nkLiteral: node.rune else: node.escapedRune)
    if cp >= 128:
      return false
    s = {uint8(cp)}
    true
  of nkCharClass:
    if node.negated:
      return false
    var ascii: set[uint8]
    var nonAscii, predicate: bool
    if not classAsciiMatches(node, ascii, nonAscii, predicate):
      return false
    if nonAscii or predicate:
      return false
    s = ascii
    true
  else:
    false

const LeadZeroWidth =
  {nkAnchor, nkLookaround, nkCalloutMax, nkCalloutCount, nkCalloutCmp}
  ## Zero-width node kinds skipped when finding the first consuming node.

const NoLeadLeafTypes = {ctDot, ctGraphemeCluster, ctNewlineSeq}
  ## Char types [leadFirstLeaf], [soleLeafBody] and [leafTestable] take for
  ## no leaf.  ``\X`` and ``\R`` vary in width, so neither is a single
  ## character test.  ``.`` is one character under every mode, the test
  ## ``\N`` makes (``\O`` under ``(?m)``), and both of those are taken.  It
  ## stays out only because it once varied with the mode: what taking it
  ## would cost or save is not measured.

proc leadFirstLeaf(node: Node, flags: RegexFlags): Node =
  ## Leaf every match must start with, or nil. The scan tests it at each
  ## candidate start, so a refusal costs one character test, not a full
  ## attempt. Only mandatory first leaves qualify: quantifiers with min >= 1,
  ## no case folding, and no exact ASCII leaf (already covered by
  ## ``firstCharInfo``).
  if node == nil:
    return nil
  if foldsCase(flags):
    return nil
  case node.kind
  of nkConcat:
    # Zero-width nodes consume nothing; look past them.
    for child in node.children.view:
      if child.kind in LeadZeroWidth:
        continue
      return leadFirstLeaf(child, flags)
    nil
  of nkCapture:
    leadFirstLeaf(node.captureBody, flags)
  of nkNamedCapture:
    leadFirstLeaf(node.namedCaptureBody, flags)
  of nkGroup:
    leadFirstLeaf(node.groupBody, flags)
  of nkAtomicGroup:
    leadFirstLeaf(node.atomicBody, flags)
  of nkQuantifier:
    if node.quantMin >= 1:
      leadFirstLeaf(node.quantBody, flags)
    else:
      nil
  of nkLiteral, nkEscapedLiteral, nkCharClass:
    var s: set[uint8]
    if exactAsciiLeaf(node, s): nil else: node
  of nkCharType:
    if node.charType in NoLeadLeafTypes: nil else: node
  else:
    nil

proc soleLeafBody(node: Node, flags: RegexFlags): Node =
  ## The single leaf a capture body consumes, or nil. Skips anchors; anything
  ## else beyond one leaf fails.
  if node == nil:
    return nil
  case node.kind
  of nkConcat:
    var leaf: Node = nil
    for child in node.children.view:
      if child.kind == nkAnchor:
        continue
      if leaf != nil:
        return nil
      leaf = soleLeafBody(child, flags)
      if leaf == nil:
        return nil
    leaf
  of nkGroup:
    soleLeafBody(node.groupBody, flags)
  of nkAtomicGroup:
    soleLeafBody(node.atomicBody, flags)
  of nkLiteral, nkEscapedLiteral, nkCharClass:
    node
  of nkCharType:
    if node.charType in NoLeadLeafTypes: nil else: node
  else:
    nil

proc leadRepeatLeaf(node: Node, flags: RegexFlags): Node =
  ## Leaf every match starts with twice running (``(leaf)\1``), or nil.
  ## Case folding and non-level-0 backreferences disqualify.
  if node == nil:
    return nil
  if foldsCase(flags):
    return nil
  case node.kind
  of nkConcat:
    # Same zero-width nodes [leadFirstLeaf] skips.
    var i = 0
    while i < node.children.len and node.children[i].kind in LeadZeroWidth:
      inc i
    if i + 1 >= node.children.len:
      return nil
    let cap = node.children[i]
    # ``\1`` is ``captureIndex`` 0.
    var capIndex: int
    var body: Node
    case cap.kind
    of nkCapture:
      capIndex = cap.captureIndex + 1
      body = cap.captureBody
    of nkNamedCapture:
      # Unreachable today: validation rejects numeric backrefs here.
      capIndex = cap.namedCaptureIndex + 1
      body = cap.namedCaptureBody
    else:
      return nil
    let leaf = soleLeafBody(body, flags)
    if leaf == nil:
      return nil
    let after = node.children[i + 1]
    if after.kind != nkBackreference or after.backrefLevel != 0 or
        after.backrefIndex != capIndex:
      return nil
    leaf
  of nkGroup:
    leadRepeatLeaf(node.groupBody, flags)
  of nkAtomicGroup:
    leadRepeatLeaf(node.atomicBody, flags)
  else:
    nil

proc leadAnchorSet(node: Node, flags: RegexFlags): set[AnchorKind] =
  ## Zero-width assertions every match must satisfy at the start position.
  ##
  ## Same descent as [leadFirstLeaf]: everything walked past is zero-width or
  ## entered at the start position. The result is a conjunction of pure
  ## position predicates, so order is irrelevant.
  ##
  ## ``akKeep`` is excluded: it writes ``keepStart`` and cannot run early.
  ## Lookarounds and callouts are walked past as in ``leadFirstLeaf``.
  if node == nil:
    return {}
  case node.kind
  of nkConcat:
    for child in node.children.view:
      case child.kind
      of nkAnchor:
        if child.anchor != akKeep:
          result.incl child.anchor
      of nkLookaround, nkCalloutMax, nkCalloutCount, nkCalloutCmp:
        discard
      else:
        return result + leadAnchorSet(child, flags)
  of nkAnchor:
    if node.anchor != akKeep:
      result.incl node.anchor
  of nkCapture:
    result = leadAnchorSet(node.captureBody, flags)
  of nkNamedCapture:
    result = leadAnchorSet(node.namedCaptureBody, flags)
  of nkGroup:
    result = leadAnchorSet(node.groupBody, flags)
  of nkAtomicGroup:
    result = leadAnchorSet(node.atomicBody, flags)
  of nkQuantifier:
    if node.quantMin >= 1:
      result = leadAnchorSet(node.quantBody, flags)
  else:
    discard

proc hasSubexpCall(node: Node): bool =
  ## Whether any ``\g<...>`` appears; a body may then run under another continuation.
  if node == nil:
    return false
  if node.kind == nkSubexpCall:
    return true
  for child in node.childNodes:
    if hasSubexpCall(child):
      return true
  false

type
  NonAsciiSet = enum
    ## Which characters above U+007F a leaf accepts, coarsely enough for
    ## [nonAsciiDisjoint] to answer without walking the code space.
    naWord ## ``\w``: letters, marks, digits, connector punctuation
    naDigit ## ``\d``, a subset of ``naWord``
    naSpace ## ``\s``
    naOther ## anything else, every negated type included

  AcceptSet = object
    ## The characters a leaf accepts, or the union over several.  ``ascii``
    ## is exact: [AsciiCharTypeSets] does not depend on the ASCII-only flags
    ## and [exactAsciiLeaf] refuses what it cannot state.  ``nonAscii`` is a
    ## superset.
    ascii: set[uint8]
    nonAscii: set[NonAsciiSet]

  FollowStep = enum
    ## The zero value is ``fsUnknown``, so an [OwnReq] no arm wrote gives
    ## its reader up rather than claim anything ([annotateContinuations]).
    fsUnknown ## not even consumption is stated; the caller must give up
    fsStop ## the node consumes a character; the walk ends at it
    fsPass ## it may match empty, so the next node speaks too

  ContinuationReq = object
    ## What the continuation requires at the position a give-back or a lazy
    ## scan hands it: two necessary conditions, each usable on its own.
    ## Weakening either -- a wider ``accept``, a nil ``leaf`` -- costs a
    ## refusal; narrowing drops matches.  They are tracked apart because a
    ## leaf can be testable where its set cannot be stated: an ``nkString``
    ## opening on a non-ASCII rune is one ``leadLeafEnd`` answers and
    ## [leafAccept] refuses.
    accept: AcceptSet
    acceptKnown: bool ## ``accept`` is a superset of the first characters
    leaf {.cursor.}: Node
      ## The single node that can consume first, and one ``leadLeafEnd`` can
      ## test in place; nil where two nodes can, or where that one is not a
      ## leaf kind.  A cursor: every leaf is a node of the tree the walk is
      ## annotating, which outlives it, and the req is copied at every node
      ## the walk passes.
    leafMulti: bool ## a second node reached the position; ``leaf`` stays nil

  OwnReq = object
    ## What a node requires at its start on its own -- what [addReq] adds to
    ## a fresh [ContinuationReq] -- and whether the node after it speaks too.
    ## [before] folds what follows the node into it.
    req: ContinuationReq
    step: FollowStep

template UnknownReq(): ContinuationReq =
  ## Nothing stated on either track.  A template, not a ``const``: that
  ## cannot hold the ``ref`` the leaf track is.
  ContinuationReq(leafMulti: true)

proc noteLeaf(r: var ContinuationReq, leaf: Node) =
  ## Record one more node that can consume at the position.  Every arm that
  ## adds to ``accept`` calls this in lockstep, which is what makes a
  ## surviving ``leaf`` a *necessary* test rather than one of several ways.
  if r.leafMulti:
    return
  if r.leaf != nil or leaf == nil:
    r.leaf = nil
    r.leafMulti = true
  else:
    r.leaf = leaf

proc joinAccept(s: var AcceptSet, a: AcceptSet) {.inline.} =
  ## Widen ``s`` to hold what ``a`` holds as well.
  s.ascii = s.ascii + a.ascii
  s.nonAscii = s.nonAscii + a.nonAscii

proc mergeTail(r: var ContinuationReq, tail: ContinuationReq) =
  ## Fold what follows a node that may match empty into what the node itself
  ## requires: either can consume first, so both tracks widen.
  if r.acceptKnown and tail.acceptKnown:
    r.accept.joinAccept(tail.accept)
  else:
    r.acceptKnown = false
  if r.leafMulti or tail.leafMulti or (r.leaf != nil and tail.leaf != nil):
    r.leaf = nil
    r.leafMulti = true
  elif r.leaf == nil:
    r.leaf = tail.leaf

template PassOwn(): OwnReq =
  ## A node that requires nothing and lets the next one speak: the start of
  ## a concat's fold.
  OwnReq(req: ContinuationReq(acceptKnown: true), step: fsPass)

template UnknownOwn(): OwnReq =
  OwnReq(req: UnknownReq, step: fsUnknown)

proc before(own: OwnReq, tail: ContinuationReq): ContinuationReq {.inline.} =
  ## What the continuation requires just before a node that requires
  ## ``own``, given ``tail`` is what it requires just after it.
  case own.step
  of fsStop:
    result = own.req
  of fsPass:
    result = own.req
    result.mergeTail(tail)
  of fsUnknown:
    result = UnknownReq

proc thenReq(first: OwnReq, rest: var OwnReq) {.inline.} =
  ## Turn ``rest``, what the nodes after one requiring ``first`` require,
  ## into what the run from that node requires.  Folded right to left over a
  ## concat, this is [addReq]'s walk left to right: the first node that
  ## consumes, or does not state, ends it.
  if first.step == fsPass:
    var r = first.req
    r.mergeTail(rest.req)
    rest.req = r
  else:
    rest = first

proc orReq(into: var OwnReq, alt: OwnReq) {.inline.} =
  ## Join one more branch into what an alternation requires: every branch
  ## can consume first, and one that may match empty lets the next node speak.
  if into.step == fsUnknown:
    return
  if alt.step == fsUnknown:
    into = UnknownOwn
    return
  into.req.mergeTail(alt.req)
  if alt.step == fsPass:
    into.step = fsPass

proc lookAheadInto(f: var ContinuationReq, body: OwnReq): FollowStep =
  ## Add what a positive look-ahead whose body requires ``body`` requires at
  ## its position.  It demands its own first character right there, its
  ## leaf included.  A body that cannot be stated leaves ``f`` alone: the
  ## look-ahead is zero-width, so dropping its share leaves the union a
  ## superset of what the rest of the continuation requires, and the node
  ## after it speaks at this same position.
  if body.step == fsStop and body.req.acceptKnown:
    f.accept.joinAccept(body.req.accept)
    f.noteLeaf(body.req.leaf)
    fsStop
  else:
    fsPass

proc flagBodyInto(f: var ContinuationReq, body: OwnReq): FollowStep =
  ## Add what a switch that folds nothing requires, given what its body
  ## requires under the switched flags.  The accept set is the body's -- its
  ## ASCII bytes do not depend on the ASCII-only flags, and ``nonAscii`` is a
  ## superset -- but not the leaf, which the lazy arm tests under the flags
  ## it runs under.  A body that consumes nothing first (``(?m:\b)``) puts no
  ## node at the position, so the leaf after it still stands.
  if body.step == fsUnknown:
    return fsUnknown
  if body.req.acceptKnown:
    f.accept.joinAccept(body.req.accept)
  else:
    f.acceptKnown = false
  # Every arm that adds to ``accept``, or gives it up, notes a leaf in
  # lockstep ([noteLeaf]), so the leaf track alone says whether one did.
  when not defined(release):
    doAssert body.req.leaf != nil or body.req.leafMulti or
      (body.req.acceptKnown and body.req.accept == AcceptSet()),
      "flagBodyInto: a body that consumes first noted no leaf"
  if body.req.leaf != nil or body.req.leafMulti:
    f.noteLeaf(nil)
  body.step

proc repeatStep(node: Node, body: FollowStep): FollowStep =
  ## Whether the node after a repeat that can run its body speaks too.
  if body == fsUnknown:
    fsUnknown
  elif node.quantMin >= 1:
    body
  else:
    fsPass

proc nonAsciiDisjoint(a, b: NonAsciiSet): bool =
  ## Whether two non-ASCII families provably share no character.  Only these
  ## two pairs are claimed, and ``test_engine.nim`` pins both against every
  ## code point.
  (a == naWord and b == naSpace) or (a == naSpace and b == naWord) or
    (a == naDigit and b == naSpace) or (a == naSpace and b == naDigit)

proc disjointAccept(a, b: AcceptSet): bool =
  ## Whether no character is in both sets.  An empty intersection proves it
  ## on either half: ``ascii`` is exact, and ``nonAscii`` is a superset.
  if a.ascii * b.ascii != {}:
    return false
  for x in a.nonAscii:
    for y in b.nonAscii:
      if not nonAsciiDisjoint(x, y):
        return false
  true

proc posixNonAscii(cls: PosixClassName): set[NonAsciiSet] =
  ## A family holding every character above U+007F that ``[[:cls:]]`` accepts
  ## under any flags.  ``test_engine_passes.nim`` pins each answer against
  ## every code point.
  case cls
  of pcAlnum, pcAlpha, pcLower, pcUpper, pcWord:
    {naWord}
  of pcDigit:
    {naDigit}
  of pcBlank, pcSpace:
    {naSpace}
  of pcAscii, pcXdigit:
    {}
  of pcCntrl, pcGraph, pcPrint, pcPunct:
    {naOther}

proc classNonAscii(node: Node): set[NonAsciiSet] =
  ## The families of the characters above U+007F a bracket class that is not
  ## negated accepts, for a class [classAsciiMatches] could read.  A superset,
  ## as ``nonAscii`` is.
  for atom in node.atoms:
    case atom.kind
    of ccLiteral:
      if int32(atom.rune) >= 128:
        result.incl naOther
    of ccRange:
      if int32(atom.rangeTo) >= 128:
        result.incl naOther
    of ccCharType:
      case atom.charType
      of ctWord:
        result.incl naWord
      of ctDigit:
        result.incl naDigit
      of ctSpace:
        result.incl naSpace
      of ctHexDigit:
        discard
      else:
        result.incl naOther
    of ccPosix:
      result = result + posixNonAscii(atom.posixClass)
    else:
      result.incl naOther

proc leafAccept(node: Node, flags: RegexFlags, s: var AcceptSet): bool =
  ## The set ``node`` accepts as its first character, or false when it cannot
  ## be stated -- always under case folding, which widens a leaf to its ASCII
  ## case closure plus every character above U+007F folding into it.
  if node == nil or foldsCase(flags):
    return false
  case node.kind
  of nkLiteral, nkEscapedLiteral:
    var ascii: set[uint8]
    if not exactAsciiLeaf(node, ascii):
      return false
    s = AcceptSet(ascii: ascii)
    true
  of nkCharClass:
    # Below U+0080 the atoms read the same under every ASCII-only flag, so the
    # byte set is exact and a negated class may complement it; above, a family
    # that holds the class's characters is all a reader needs.
    var ascii: set[uint8]
    var nonAscii, predicate: bool
    if not classAsciiMatches(node, ascii, nonAscii, predicate):
      return false
    ascii = ascii * AllAsciiBytes
    s =
      if node.negated:
        AcceptSet(ascii: AllAsciiBytes - ascii, nonAscii: {naOther})
      else:
        AcceptSet(ascii: ascii, nonAscii: classNonAscii(node))
    true
  of nkString:
    # Only the first character stands at the position in question.
    if node.runes.len == 0 or int32(node.runes[0]) >= 128:
      return false
    s = AcceptSet(ascii: {uint8(int32(node.runes[0]))})
    true
  of nkCharType:
    # ``\h`` is ASCII throughout; ``.``, ``\O``, ``\R`` and ``\X`` state no
    # fixed set of characters at all.
    let family =
      case node.charType
      of ctWord:
        {naWord}
      of ctDigit:
        {naDigit}
      of ctSpace:
        {naSpace}
      of ctHexDigit:
        {}
      of ctNotWord, ctNotDigit, ctNotSpace, ctNotHexDigit, ctNotNewline:
        {naOther}
      else:
        return false
    s = AcceptSet(ascii: AsciiCharTypeSets[node.charType], nonAscii: family)
    true
  else:
    false

const LeafKinds = {nkLiteral, nkEscapedLiteral, nkCharClass, nkCharType, nkString}
  ## The kinds [addReq] answers as one leaf, and a repeat over one reads no
  ## follower for its body ([annotateContinuations]).

proc leafTestable(node: Node): bool =
  ## Whether ``leadLeafEnd`` can answer this node at a position.  Only kinds
  ## with a ``leadLeafMatches`` arm qualify, and no type in
  ## [NoLeadLeafTypes].  Case folding widens every leaf, so the lazy arm tests
  ## one only while folding is off ([addReq]).
  case node.kind
  of nkLiteral, nkEscapedLiteral, nkCharClass, nkString:
    true
  of nkCharType:
    node.charType notin NoLeadLeafTypes
  else:
    false

proc addReq(node: Node, flags: RegexFlags, f: var ContinuationReq): FollowStep =
  ## Add what ``node`` requires at the start of the continuation to ``f``, and
  ## say whether the node after it speaks too.
  ##
  ## ``f.accept`` must stay a *superset* of what the continuation can begin
  ## with: an extra leaf costs a refusal, a missing one drops matches.  So a
  ## node that cannot be stated stops the walk, unless it is zero-width and
  ## can only refuse positions.  ``f.leaf`` carries the same direction, and
  ## survives only where exactly one node can consume first.
  ##
  ## Every reader asks about a position with a character after it: a
  ## give-back hands the continuation the character it gave back, and the
  ## follow byte is read at give-backs only ([retreatToFollowByte]).  So an
  ## anchor that holds at the end of the subject requires what it requires
  ## before a character; the lazy arm's leaf, which is tested at the end as
  ## well, stops there.
  if node == nil:
    return fsUnknown
  case node.kind
  of nkAnchor:
    case node.anchor
    of akLineEnd, akStringEndOrNewline:
      # Before a character, both hold only before ``\n``.
      f.accept.ascii.incl uint8('\n')
      f.noteLeaf(nil)
      fsStop
    of akStringEnd:
      # Before a character, ``\z`` never holds.
      f.noteLeaf(nil)
      fsStop
    else:
      fsPass # zero-width, ``\K`` included: a failed continuation rolls it back
  of nkLookaround:
    if node.lookKind == lkAhead:
      # The body walks into its own ``ContinuationReq`` so a refusal inside it
      # leaves ``f`` alone.
      var body = PassOwn
      body.step = addReq(node.lookBody, flags, body.req)
      f.lookAheadInto(body)
    else:
      # A negative look-ahead and both look-behinds only refuse positions.
      fsPass
  of nkConcat:
    for child in node.children.view:
      case addReq(child, flags, f)
      of fsStop:
        return fsStop
      of fsUnknown:
        return fsUnknown
      of fsPass:
        discard
    fsPass
  of nkGroup:
    addReq(node.groupBody, flags, f)
  of nkCapture:
    addReq(node.captureBody, flags, f)
  of nkNamedCapture:
    addReq(node.namedCaptureBody, flags, f)
  of nkAtomicGroup:
    # Atomic cuts backtracking only; its first character is its body's.
    addReq(node.atomicBody, flags, f)
  of nkAlternation:
    # Every branch can consume first, so two that state a leaf leave none
    # required -- which [noteLeaf] already says.
    var mayPass = false
    for alt in node.alternatives.view:
      case addReq(alt, flags, f)
      of fsUnknown:
        return fsUnknown
      of fsPass:
        mayPass = true
      of fsStop:
        discard
    if mayPass: fsPass else: fsStop
  of nkQuantifier:
    if node.quantMax == 0:
      return fsPass # ``{0,0}`` matches empty, so the node after it speaks
    node.repeatStep(addReq(node.quantBody, flags, f))
  of nkFlagGroup:
    # Under folding, recursing would not help: [leafAccept] states no folded
    # leaf's set.  The isolated ``(?imx)`` form carries ``flagBody == nil``
    # and moves its *siblings*' flags, which this walk cannot carry either.
    # Any other switch is [flagBodyInto]'s.
    if node.flagBody == nil or
        (node.flagsOn * {rfIgnoreCase, rfIgnoreCaseAscii}).card != 0:
      return fsUnknown
    var body = PassOwn
    body.step = addReq(node.flagBody, (flags + node.flagsOn) - node.flagsOff, body.req)
    f.flagBodyInto(body)
  of LeafKinds:
    # Under folding [leafAccept] states no set, so the accept track is given
    # up.  The leaf is still claimed: no join carries it ([joinReq]), a switch
    # that folds nothing drops it, and the lazy arm drops it at match time
    # wherever folding is on.
    var a: AcceptSet
    let stated = leafAccept(node, flags, a)
    let testable = leafTestable(node)
    if not stated and not testable:
      return fsUnknown # ``.``, ``\X``, ``\R``: neither track has anything
    if stated:
      f.accept.joinAccept(a)
    else:
      f.acceptKnown = false
    f.noteLeaf(if testable: node else: nil)
    fsStop
  else:
    fsUnknown

proc ownReq(node: Node, flags: RegexFlags): OwnReq =
  ## What ``node`` requires at its start on its own.
  result = PassOwn
  result.step = addReq(node, flags, result.req)

const
  HighBytes = {0x80'u8 .. 0xFF'u8} ## The bytes past ASCII.
  AllBytes = {0'u8 .. 0xFF'u8} ## What a bucket holds where nothing is known.
  MaxLeadPrevTerms = 8

type PrevDnf = seq[LeadPrevTerm]
  ## An OR of [LeadPrevTerm]s.  ``@[]`` is false; a term of two full sets is
  ## true.

template TruePrev(): PrevDnf =
  @[LeadPrevTerm(cur: AllBytes, prev: AllBytes)]

proc acceptBytes(a: AcceptSet): set[uint8] =
  ## The bytes a character from ``a`` can begin on: past ASCII, any high
  ## one.  Not what it can end on, which [lastBytes] states.
  result = a.ascii
  if a.nonAscii != {}:
    result = result + HighBytes

proc isTrue(a: PrevDnf): bool =
  ## Whether ``a`` is [TruePrev], which [orPrev] leaves as the only term.
  a.len == 1 and a[0].cur == AllBytes and a[0].prev == AllBytes

proc addTerm(a: var PrevDnf, t: LeadPrevTerm) =
  ## Or ``t`` in, joined to the term that reads the same bytes before, so
  ## that many branches of one kind count once against [MaxLeadPrevTerms].
  for x in a.mitems:
    if x.prev == t.prev:
      x.cur = x.cur + t.cur
      return
  a.add t

proc andPrev(a, b: PrevDnf): PrevDnf =
  ## Both hold.  Past [MaxLeadPrevTerms] terms, the side with fewer: a
  ## weaker condition.  Neither is true there, which would leave the other's
  ## terms as they are.
  for x in a:
    for y in b:
      let t = LeadPrevTerm(cur: x.cur * y.cur, prev: x.prev * y.prev)
      if t.cur != {} and t.prev != {}:
        result.addTerm t
  if result.len > MaxLeadPrevTerms:
    result = if a.len <= b.len: a else: b

proc orPrev(a: var PrevDnf, b: PrevDnf) =
  ## Either holds.  Past [MaxLeadPrevTerms] terms, or with a term that is
  ## true by itself, true.
  for t in b:
    a.addTerm t
  var whole = a.len > MaxLeadPrevTerms
  for t in a:
    if t.cur == AllBytes and t.prev == AllBytes:
      whole = true
  if whole:
    a = TruePrev

proc lastBytes(node: Node, flags: RegexFlags, s: var set[uint8]): bool =
  ## The bytes the last character ``node`` consumes can end on, or false
  ## where unsure, or where ``node`` may consume nothing.
  if node == nil:
    return false
  case node.kind
  of nkLiteral, nkEscapedLiteral, nkCharClass, nkCharType:
    # A leaf that takes a character past ASCII takes malformed bytes the
    # decode reads as one, which may end on any byte: ``\w`` reads
    # ``"\xC3-"`` as one character.
    var a: AcceptSet
    if not leafAccept(node, flags, a):
      return false
    s = if a.nonAscii != {}: AllBytes else: a.ascii
    true
  of nkString:
    # Compared byte for byte, so its last byte is its own.
    if foldsCase(flags) or node.runes.len == 0:
      return false
    let r = int32(node.runes[^1])
    s =
      if r < 128:
        {uint8(r)}
      else:
        HighBytes
    true
  of nkConcat:
    # The last child that consumes, past the assertions after it.
    for i in countdown(node.children.high, 0):
      let c {.cursor.} = node.children[i]
      if c.kind in {nkAnchor, nkLookaround}:
        continue
      return surelyConsumes(c) and lastBytes(c, flags, s)
    false
  of nkAlternation:
    if node.alternatives.len == 0:
      return false
    var all: set[uint8]
    for alt in node.alternatives.view:
      var one: set[uint8]
      if not lastBytes(alt, flags, one):
        return false
      all = all + one
    s = all
    true
  of nkCapture:
    lastBytes(node.captureBody, flags, s)
  of nkNamedCapture:
    lastBytes(node.namedCaptureBody, flags, s)
  of nkGroup:
    lastBytes(node.groupBody, flags, s)
  of nkAtomicGroup:
    # It only cuts backtracking: the last byte is still the body's.
    lastBytes(node.atomicBody, flags, s)
  of nkFlagGroup:
    node.flagBody != nil and
      lastBytes(node.flagBody, (flags + node.flagsOn) - node.flagsOff, s)
  of nkQuantifier:
    node.quantMin >= 1 and lastBytes(node.quantBody, flags, s)
  else:
    false

const MaxLeadPrevWalk = 256
  ## [leadPrevSeq] calls one pattern may spend; past it, true.  Each
  ## alternation a sequence leads with walks the rest once per branch.

type PrevRest = ref object
  ## The nodes still to match, a list the walk shares between branches: one
  ## node, or a concat's children from ``idx`` on, then ``tail``.  ``flags``
  ## are those in effect for the nodes it holds: a scoped flag group's body
  ## gets the changed flags, while ``tail`` resumes under the outer ones.
  node {.cursor.}: Node
  concat {.cursor.}: Node
  idx: int
  flags: RegexFlags
  tail: PrevRest

proc head(r: PrevRest): Node =
  if r.concat != nil:
    r.concat.children[r.idx]
  else:
    r.node

proc next(r: PrevRest): PrevRest =
  if r.concat != nil and r.idx + 1 < r.concat.children.len:
    PrevRest(concat: r.concat, idx: r.idx + 1, flags: r.flags, tail: r.tail)
  else:
    r.tail

proc leadPrevSeq(cs: PrevRest, budget: var int): PrevDnf =
  ## What the nodes ``cs`` matching at a start need of the start's byte and
  ## the one before: their leading assertions and the first character they
  ## consume.  True where unsure.
  dec budget
  if budget < 0 or cs == nil:
    return TruePrev
  let c {.cursor.} = cs.head
  let flags = cs.flags
  let rest = cs.next
  if c == nil:
    return leadPrevSeq(rest, budget)
  template thenRest(body: Node): PrevDnf =
    leadPrevSeq(PrevRest(node: body, flags: flags, tail: rest), budget)

  case c.kind
  of nkConcat:
    result =
      if c.children.len == 0:
        leadPrevSeq(rest, budget)
      else:
        leadPrevSeq(PrevRest(concat: c, idx: 0, flags: flags, tail: rest), budget)
  of nkCapture:
    result = thenRest(c.captureBody)
  of nkNamedCapture:
    result = thenRest(c.namedCaptureBody)
  of nkGroup:
    result = thenRest(c.groupBody)
  of nkFlagGroup:
    # The body runs under the switched flags; the continuation after it
    # resumes under the outer ones.  A body-less group (not produced by the
    # parser today) stays true.
    result =
      if c.flagBody == nil:
        TruePrev
      else:
        leadPrevSeq(
          PrevRest(
            node: c.flagBody, flags: (flags + c.flagsOn) - c.flagsOff, tail: rest
          ),
          budget,
        )
  of nkAlternation:
    # The rest follows whichever branch runs.
    for alt in c.alternatives.view:
      result.orPrev(thenRest(alt))
      if budget < 0:
        return TruePrev
      if result.isTrue:
        break # No branch left can narrow it: keep the budget for the rest.
  of nkAnchor:
    result = leadPrevSeq(rest, budget)
  of nkLookaround:
    var own =
      case c.lookKind
      of lkAhead:
        # On half of what is left, so that a long body does not leave the
        # nodes after it, a look-behind among them, unread.
        let share = budget div 2
        var left = share
        let body = leadPrevSeq(PrevRest(node: c.lookBody, flags: flags), left)
        budget -= share - max(left, 0)
        body
      of lkBehind:
        var s: set[uint8]
        if lastBytes(c.lookBody, flags, s):
          @[LeadPrevTerm(cur: AllBytes, prev: s)]
        else:
          TruePrev
      else:
        TruePrev
    result = andPrev(own, leadPrevSeq(rest, budget))
  of nkLiteral, nkEscapedLiteral, nkCharClass, nkCharType, nkString:
    var a: AcceptSet
    result =
      if leafAccept(c, flags, a):
        @[LeadPrevTerm(cur: acceptBytes(a), prev: AllBytes)]
      else:
        TruePrev
  else:
    if c.kind == nkQuantifier and c.quantMin >= 1:
      # Its first iteration consumes first, or hands on to the rest.
      result = thenRest(c.quantBody)
    elif c.kind == nkAtomicGroup and surelyConsumes(c.atomicBody):
      result = leadPrevSeq(PrevRest(node: c.atomicBody, flags: flags), budget)
    else:
      # It may match empty: the start's byte is any the nodes from here can
      # begin with, up to one that consumes.
      result = TruePrev
      var cur: set[uint8]
      var r = cs
      while r != nil and budget >= 0:
        dec budget
        let own = ownReq(r.head, r.flags)
        if own.step == fsUnknown or not own.req.acceptKnown:
          break
        cur = cur + acceptBytes(own.req.accept)
        if own.step == fsStop:
          result = @[LeadPrevTerm(cur: cur, prev: AllBytes)]
          break
        r = r.next

proc leadPrevOf(ast: Node, flags: RegexFlags, first: FirstCharInfo): LeadPrev =
  ## [LeadPrev] for a pattern, or nil where no start's byte depends on the
  ## one before it: the lead byte set already reads the start's own.  A walk
  ## that ran out of budget still states what it read: the rest is true.
  ## ``first`` is the pattern's lead bytes, which hold where the walk states
  ## no start byte: a folded leaf, or a string that starts past ASCII.
  var budget = MaxLeadPrevWalk
  let dnf = leadPrevSeq(PrevRest(node: ast, flags: flags), budget)
  if dnf.len == 0:
    # Nothing can start; leave that to the matcher.
    return nil
  result = LeadPrev()
  for t in dnf:
    if t.prev == AllBytes:
      result.free = result.free + t.cur
  for t in dnf:
    if t.prev != AllBytes and t.cur - result.free != {}:
      result.terms.add LeadPrevTerm(cur: t.cur - result.free, prev: t.prev)
  if result.terms.len == 0:
    # Every byte a start may stand on passes whatever comes before.
    return nil
  result.starts = result.free
  result.halt = result.free + {0x80'u8 .. 0xFF'u8}
  for t in result.terms:
    result.halt = result.halt + t.prev
    result.starts = result.starts + t.cur
  if first.kind == fcByteSet:
    # Left at every byte, the walk would never hand over to the lead scan.
    result.starts = result.starts * first.bytes

type RegionStep = enum
  ## Walk-back result on the mandatory path to the required byte.
  rsNone ## no byte found; bytes seen joined the union
  rsFound ## required byte found
  rsRefuse ## unstated leaf; region stays off

proc foldedLeadBytes(cp: int32): set[uint8] =
  ## The lead bytes of every subject character that can stand where the
  ## ASCII ``cp`` stands under ``(?i)``: its simple-fold variants (``ſ`` for
  ## ``s``, ``K`` for ``k``), and every character whose multi-character fold
  ## holds it (``ß`` for ``s``, ``ﬁ`` for ``i``), which [stringAdvance]
  ## matches against a run of pattern characters at once.  A non-ASCII one
  ## counts in its overlong forms too ([readLeadBytes]), which the decode
  ## reads as it.  Taken from the tables the matcher reads, so it cannot
  ## drift from them.
  for v in caseFoldVariants(Rune(cp)):
    if int32(v) < 0x80:
      result.incl uint8(v)
    else:
      result.incl readLeadBytes(int32(v))
  result.incl uint8(cp)
  for f in MultiCharFolds:
    for j in 0 ..< f.len:
      if caseInsensitiveMatch(Rune(f.expansion[j]), Rune(cp), {rfIgnoreCase}):
        result.incl readLeadBytes(f.source)

const FoldedLeadBytes = block:
  ## [foldedLeadBytes] for every ASCII character, worked out once.
  var t: array[128, set[uint8]]
  for c in 0 .. 127:
    t[c] = foldedLeadBytes(int32(c))
  t

proc regionAccept(node: Node, flags: RegexFlags, s: var AcceptSet): bool =
  ## [leafAccept] for the required-byte region and its chain, which read
  ## ``ascii`` as every one-byte character the leaf may consume and
  ## ``nonAscii`` only as whether it may consume more: under case folding
  ## too.  There ``ascii`` widens to the case closure (a superset, which
  ## moves the region left and rules out less), and a character past ASCII
  ## (ſ, K, ß for ``ss``) to every high byte, at which the chain answers its
  ## floor.  What may consume ASCII past its own closure refuses: a literal
  ## past ASCII (ß consumes ``ss``), and a class [leafLeadBytes] gives up on
  ## (a member past ASCII, a predicate).  Callers pass literals, classes and
  ## types: a string's letters are read through [stringRequiredAt].
  if not flags.foldsCase:
    return leafAccept(node, flags, s)
  case node.kind
  of nkCharType:
    # A type reads no fold.
    leafAccept(node, flags - {rfIgnoreCase, rfIgnoreCaseAscii}, s)
  of nkLiteral, nkEscapedLiteral:
    let cp =
      if node.kind == nkLiteral:
        int32(node.rune)
      else:
        int32(node.escapedRune)
    if cp >= 0x80:
      return false
    let bs = FoldedLeadBytes[cp]
    s = AcceptSet(ascii: bs * AllAsciiBytes)
    if bs - AllAsciiBytes != {}:
      s.nonAscii = {naOther}
    true
  of nkCharClass:
    let bs = leafLeadBytes(node, flags)
    if bs == {}:
      return false
    s = AcceptSet(ascii: bs * AllAsciiBytes)
    if bs - AllAsciiBytes != {}:
      s.nonAscii = {naOther}
    true
  else:
    false

proc addAccept(s: var set[uint8], a: AcceptSet) =
  s = s + a.ascii
  if a.nonAscii != {}:
    # Over-approximation only moves the region left.
    s = s + {0x80'u8 .. 0xFF'u8}

proc addRune(s: var set[uint8], cp: int32, flags: RegexFlags): bool =
  ## Add the bytes a literal ``cp`` may consume; false where they cannot be
  ## stated ([regionAccept]).
  if flags.foldsCase:
    if cp >= 0x80:
      return false
    let bs = FoldedLeadBytes[cp]
    s = s + bs * AllAsciiBytes
    if bs - AllAsciiBytes != {}:
      s = s + {0x80'u8 .. 0xFF'u8}
  elif cp < 128:
    s.incl uint8(cp)
  else:
    s = s + {0x80'u8 .. 0xFF'u8}
  true

proc consumable(
    node: Node, flags: RegexFlags, s: var set[uint8], folded: var bool
): bool =
  ## A superset of the bytes ``node`` can consume, exact but for case folding
  ## ([regionAccept]); false where a leaf cannot be stated.  ``folded`` is
  ## set where a leaf is read as folding ([foldsCase]: not under ``(?I)``
  ## alone).
  if node == nil:
    return false
  case node.kind
  of nkAnchor, nkLookaround, nkCalloutMax, nkCalloutCount, nkCalloutCmp:
    true # zero-width
  of nkLiteral:
    folded = folded or flags.foldsCase
    addRune(s, int32(node.rune), flags)
  of nkEscapedLiteral:
    folded = folded or flags.foldsCase
    addRune(s, int32(node.escapedRune), flags)
  of nkString:
    folded = folded or flags.foldsCase
    for r in node.runes:
      if not addRune(s, int32(r), flags):
        return false
    true
  of nkCharClass, nkCharType:
    folded = folded or flags.foldsCase
    var a: AcceptSet
    if not regionAccept(node, flags, a):
      return false
    addAccept(s, a)
    true
  of nkFlagGroup:
    # One without a body sets the flags for the rest of its concatenation,
    # which this walk does not carry: refuse.  The parser gives every one a
    # body today.
    node.flagBody != nil and
      consumable(node.flagBody, flags + node.flagsOn - node.flagsOff, s, folded)
  of nkConcat:
    for child in node.children.view:
      if not consumable(child, flags, s, folded):
        return false
    true
  of nkAlternation:
    for alt in node.alternatives.view:
      if not consumable(alt, flags, s, folded):
        return false
    true
  of nkGroup:
    consumable(node.groupBody, flags, s, folded)
  of nkCapture:
    consumable(node.captureBody, flags, s, folded)
  of nkNamedCapture:
    consumable(node.namedCaptureBody, flags, s, folded)
  of nkAtomicGroup:
    consumable(node.atomicBody, flags, s, folded)
  of nkQuantifier:
    node.quantMax == 0 or consumable(node.quantBody, flags, s, folded)
  else:
    # Anything else states no byte set.
    false

proc regionWalk(
    node: Node,
    flags: RegexFlags,
    prefix: var set[uint8],
    found: var uint8,
    path: var seq[int32],
    folded: var bool,
): RegionStep =
  ## Collect bytes before the required byte into ``prefix``; byte in ``found``.
  ## On ``rsFound``, ``path`` holds the index of the child taken at each
  ## concatenation on the way down, innermost first ([chainPath] reads it).
  ## ``folded`` is set where a leaf, the byte's own included, is read as
  ## folding ([consumable]).
  if node == nil:
    return rsRefuse
  case node.kind
  of nkAnchor, nkCalloutMax, nkCalloutCount, nkCalloutCmp:
    rsNone # zero-width
  of nkLookaround:
    # Positive look-ahead only; its body precedes the byte.
    if node.lookKind == lkAhead and extractRequiredByte(node.lookBody, flags).valid:
      if regionWalk(node.lookBody, flags, prefix, found, path, folded) == rsFound:
        rsFound
      else:
        rsRefuse
    else:
      rsNone
  of nkLiteral, nkEscapedLiteral, nkString:
    # Extraction source.
    folded = folded or flags.foldsCase
    let rb = extractRequiredByte(node, flags)
    if not rb.valid:
      # Under folding a letter is no source, and [extractRequiredByte] looks
      # past it, as here.
      if flags.foldsCase and consumable(node, flags, prefix, folded):
        return rsNone
      return rsRefuse
    if node.kind == nkString:
      # Under folding the byte may follow letters of the string.
      for i in 0 ..< stringRequiredAt(node, flags):
        discard addRune(prefix, int32(node.runes[i]), flags)
    found = rb.byte
    rsFound
  of nkCharClass, nkCharType:
    folded = folded or flags.foldsCase
    var a: AcceptSet
    if not regionAccept(node, flags, a):
      return rsRefuse
    addAccept(prefix, a)
    rsNone
  of nkFlagGroup:
    if node.flagBody == nil:
      rsRefuse # flags for the rest of the concatenation ([consumable])
    else:
      regionWalk(
        node.flagBody, flags + node.flagsOn - node.flagsOff, prefix, found, path, folded
      )
  of nkConcat:
    for i, child in node.children.view:
      case regionWalk(child, flags, prefix, found, path, folded)
      of rsFound:
        path.add int32(i)
        return rsFound
      of rsRefuse:
        return rsRefuse
      of rsNone:
        discard
    rsNone
  of nkGroup:
    regionWalk(node.groupBody, flags, prefix, found, path, folded)
  of nkCapture:
    regionWalk(node.captureBody, flags, prefix, found, path, folded)
  of nkNamedCapture:
    regionWalk(node.namedCaptureBody, flags, prefix, found, path, folded)
  of nkAtomicGroup:
    regionWalk(node.atomicBody, flags, prefix, found, path, folded)
  of nkQuantifier:
    if node.quantMax != 0 and node.quantMin >= 1:
      # Mandatory: a byte inside is in the first iteration.
      let step = regionWalk(node.quantBody, flags, prefix, found, path, folded)
      if step != rsNone:
        return step
      if not consumable(node.quantBody, flags, prefix, folded):
        return rsRefuse
      rsNone
    else:
      # Optional: all may precede the byte.
      if not consumable(node.quantBody, flags, prefix, folded):
        return rsRefuse
      rsNone
  of nkAlternation:
    # Never the source; all of it is walk-back.
    if not consumable(node, flags, prefix, folded):
      return rsRefuse
    rsNone
  else:
    rsRefuse

proc requiredByteRegion(
    ast: Node,
    flags: RegexFlags,
    rb: RequiredByteInfo,
    path: var seq[int32],
    folded: var bool,
): RequiredByteInfo =
  ## Attach the walk-back set; off under ``\g<...>``.  ``path``:
  ## [regionWalk]'s, for [regionChainOf]; ``folded``: whether the walk read a
  ## leaf as folding.  [re] drops the region where it did, the scan
  ## reads a prefix (``leadScan`` has runs), and the prefix is rarer than the
  ## byte ([RequiredByteInfo.regionOk]).
  result = rb
  if not rb.valid:
    return
  if hasSubexpCall(ast):
    return
  var prefix: set[uint8]
  var found = 0'u8
  # Both walks must agree on the byte.
  if regionWalk(ast, flags, prefix, found, path, folded) == rsFound and found == rb.byte:
    result.regionOk = true
    result.prefix = prefix

proc chainPush(ch: RegionChain | LeadChain, accept: set[uint8], lo, hi: int): bool =
  ## Append the element past the last one (left of it in a [RegionChain],
  ## right of it in a [LeadChain]), or false where the chain ends:
  ## full, or a variable element this one may stand next to would no longer
  ## have its width decided by the bytes, its set sharing a byte with this
  ## one's.  Past an element that may be empty, the one beyond it may stand
  ## next to this one too.
  if ch.len == MaxChainElems or hi == 0 or accept == {}:
    return false
  var k = ch.len - 1
  while k >= 0:
    let r = ch.elems[k].addr
    if r.min != r.max and (r.accept * accept) != {}:
      return false
    if r.min > 0:
      break
    dec k
  ch.elems[ch.len] = ChainElem(accept: accept, min: int32(lo), max: int32(hi))
  inc ch.len
  true

proc chainLeft(node: Node, flags: RegexFlags, ch: RegionChain): bool =
  ## Add what ``node`` consumes to the chain, right to left; false where the
  ## chain ends inside it (what was added still holds).
  if node == nil:
    return false
  case node.kind
  of nkLiteral, nkEscapedLiteral, nkCharClass, nkCharType:
    # A literal only under a repeat that may skip it, or under folding a
    # letter, which is never the source: the first one a match must consume
    # otherwise is where the required byte comes from.
    var a: AcceptSet
    if not regionAccept(node, flags, a):
      return false
    chainPush(ch, a.ascii, 1, 1)
  of nkConcat:
    for i in countdown(node.children.len - 1, 0):
      if not chainLeft(node.children[i], flags, ch):
        return false
    true
  of nkGroup:
    chainLeft(node.groupBody, flags, ch)
  of nkCapture:
    chainLeft(node.captureBody, flags, ch)
  of nkNamedCapture:
    chainLeft(node.namedCaptureBody, flags, ch)
  of nkAtomicGroup:
    chainLeft(node.atomicBody, flags, ch)
  of nkFlagGroup:
    node.flagBody == nil or
      chainLeft(node.flagBody, flags + node.flagsOn - node.flagsOff, ch)
  of nkQuantifier:
    let body = node.quantBody
    if body == nil:
      return false
    if body.kind in {nkLiteral, nkEscapedLiteral, nkCharClass, nkCharType}:
      var a: AcceptSet
      if not regionAccept(body, flags, a):
        return false
      return chainPush(ch, a.ascii, node.quantMin, node.quantMax)
    if node.quantMin < 1:
      return false
    # The last ``quantMin`` iterations stand right before what follows.  One
    # that adds nothing consumes nothing, nor will the rest: stop there, or
    # nested counts multiply into the compile time.
    for _ in 1 .. node.quantMin:
      let before = ch.len
      if not chainLeft(body, flags, ch):
        return false
      if ch.len == before:
        break
    node.quantMax == node.quantMin
  else:
    false

const
  SpaceHigh = {0x80'u8 .. 0xC2'u8, 0xE0'u8 .. 0xE3'u8, 0xF0'u8 .. 0xFF'u8}
    ## The bytes past ASCII a character of ``naSpace`` may hold: every lead
    ## byte of one, of an overlong form, which the matcher decodes all the
    ## same, and what may follow a lead or stand alone.
  DigitHigh = {
    0x80'u8 .. 0xC1'u8,
    0xD9'u8,
    0xDB'u8,
    0xDF'u8,
    0xE0'u8,
    0xE1'u8,
    0xEA'u8,
    0xEF'u8 .. 0xFF'u8,
  } ## As ``SpaceHigh``, for ``naDigit``.

proc highBytes(families: set[NonAsciiSet]): set[uint8] =
  ## ``MinRun.high`` for a leaf of ``families``: over text of another script
  ## ``\s`` and ``\d`` refuse nearly every character by its first byte.
  if families * {naWord, naOther} != {}:
    return {0x80'u8 .. 0xFF'u8}
  if naSpace in families:
    result = SpaceHigh
  if naDigit in families:
    result = result + DigitHigh

proc leadPush(
    ch: var LeadChain, accept: set[uint8], families: set[NonAsciiSet], lo, hi: int
): bool =
  ## [chainPush] onto ``ch``, made on the first element: most patterns end
  ## the walk before one.
  if ch == nil:
    ch = LeadChain(leadHigh: highBytes(families))
  chainPush(ch, accept, lo, hi)

proc chainRight(node: Node, flags: RegexFlags, ch: var LeadChain): bool =
  ## Add what ``node`` consumes to the chain, left to right: [chainLeft]
  ## mirrored.  False where the chain ends inside it (what was added still
  ## holds).  What consumes nothing adds nothing.
  if node == nil:
    return false
  case node.kind
  of nkLiteral, nkEscapedLiteral, nkCharClass, nkCharType:
    var a: AcceptSet
    if not regionAccept(node, flags, a):
      return false
    leadPush(ch, a.ascii, a.nonAscii, 1, 1)
  of nkString:
    for r in node.runes:
      # [regionAccept]'s reading of a literal: a letter under folding stands
      # for its ASCII case closure, and one past ASCII ends the chain.
      var bs: set[uint8]
      if int32(r) >= 0x80 or not addRune(bs, int32(r), flags):
        return false
      let families: set[NonAsciiSet] =
        if bs <= AllAsciiBytes:
          {}
        else:
          {naOther}
      if not leadPush(ch, bs * AllAsciiBytes, families, 1, 1):
        return false
    true
  of nkConcat:
    for c in node.children:
      if not chainRight(c, flags, ch):
        return false
    true
  of nkGroup:
    chainRight(node.groupBody, flags, ch)
  of nkCapture:
    chainRight(node.captureBody, flags, ch)
  of nkNamedCapture:
    chainRight(node.namedCaptureBody, flags, ch)
  of nkAtomicGroup:
    chainRight(node.atomicBody, flags, ch)
  of nkFlagGroup:
    # One without a body switches the flags for what follows it, which the
    # walk does not carry.
    node.flagBody != nil and
      chainRight(node.flagBody, flags + node.flagsOn - node.flagsOff, ch)
  of nkAnchor, nkLookaround:
    true
  of nkQuantifier:
    let body = node.quantBody
    if body == nil:
      return false
    if body.kind in {nkLiteral, nkEscapedLiteral, nkCharClass, nkCharType}:
      var a: AcceptSet
      if not regionAccept(body, flags, a):
        return false
      return leadPush(ch, a.ascii, a.nonAscii, node.quantMin, node.quantMax)
    if node.quantMin < 1:
      return false
    # The first ``quantMin`` iterations stand right after what precedes.
    for _ in 1 .. node.quantMin:
      let before = (if ch == nil: 0 else: ch.len)
      if not chainRight(body, flags, ch):
        return false
      if ch == nil or ch.len == before:
        break
    node.quantMax == node.quantMin
  else:
    false

static:
  # [leadChainAt] counts a ``MinRun``'s bytes as taken.
  doAssert LeadChainCounted < LeadChainMost

proc leadChainOf(
    ast: Node, flags: RegexFlags, region: RegionChain, literalScan: bool
): LeadChain =
  ## [LeadChain] of what every match consumes first, or nil where reading it
  ## would not pay.  It is made in two cases:
  ##
  ## - The first element takes ``MinRunProbe`` characters or more, and the
  ##   scan is no literal one.  It gets a [MinRun] then, and may be the only
  ##   element, or every element of fixed width.
  ## - There are two elements or more, one of them of variable width.  A
  ##   single one is the first-byte scan's, or ``leadLeaf``'s, and unbounded
  ##   would be read to its run's end at every start; fixed bytes are what
  ##   the prefix scan and the lead string look for, ahead of any start.
  ##
  ## Nil in either where it reads no further than the required byte
  ## ``region`` ends at (``\w+\s*=``): the scan starts from that chain's
  ## start, which has read the same bytes, and the check would refuse next to
  ## nothing.
  var ch: LeadChain = nil
  discard chainRight(ast, flags, ch)
  if ch == nil:
    return nil
  # Holds past the trimming below: it keeps the element that stops the run.
  ch.wholeRuns =
    if literalScan:
      0
    else:
      chainWholeRuns(ch[])
  # A last element that may be empty decides nothing.
  while ch.len > 0 and ch.elems[ch.len - 1].min == 0:
    dec ch.len
  if ch.len == 0:
    return nil
  var varies = false
  for j in 0 ..< ch.len:
    if ch.elems[j].min != ch.elems[j].max:
      varies = true
  # Only the minimum of a counted last element refuses a start: what it takes
  # past that is the matcher's to read.
  if ch.len > 1 and ch.elems[ch.len - 1].max > 0:
    ch.elems[ch.len - 1].max = ch.elems[ch.len - 1].min
  # Of the elements left only: one dropped above is not read.  A sum past 64
  # bits takes more elements than a chain holds.
  var most = 0'i64
  for j in ch.wholeRuns ..< ch.len:
    most += max(0'i64, int64(ch.elems[j].max))
  ch.mayPassCount = most > LeadChainMost
  ch.detour = ch.mayPassCount or ch.wholeRuns > 0
  let minRun = ch.elems[0].min >= MinRunProbe and not literalScan
  if ch.len == 1 and not minRun:
    return nil
  if region != nil and region.complete and ch.len <= region.len + 1:
    return nil
  if not (minRun or varies):
    return nil
  ch.farStops = chainFarStops(ch[])
  ch

const SoleRunProbe: array[bool, int] = [5, 8]
  ## The shortest minimum ``api``'s scan of a [SoleScan] looks for at once,
  ## where it reads the gaps a byte at a time and where in blocks.  It runs
  ## no attempt, so a short run costs it less than it does the search, the
  ## less in blocks, and the read pays off later.

func leadsApart(bs: set[uint8]): bool

proc minRunOf(r: Regex): MinRun =
  ## [MinRun] for the first element of ``r.leadChain``.
  let ch {.cursor.} = r.leadChain
  let fc {.cursor.} = r.firstCharInfo
  # Whether the search looks for its lead bytes by ``memchr``, or in blocks.
  let leadMemchr = fc.kind == fcByte or fc.kind == fcByteSet and fc.pairOk
  let leadFast = r.leadScan.runs > 0 or leadMemchr
  # And whether a look-ahead leaves it few of the run's bytes to stop at.
  let narrowed =
    case fc.kind
    of fcByte:
      ch.elems[0].accept + ch.leadHigh != {fc.byte} and leadsApart({fc.byte})
    of fcByteSet:
      not (ch.elems[0].accept <= fc.bytes) and leadsApart(fc.bytes)
    else:
      false
  result = MinRun(
    # Read again at every start, for no step, so not all of a long one.
    n: min(int(ch.elems[0].min), LeadChainCounted),
    accept: ch.elems[0].accept,
    high: ch.leadHigh,
    # As ``scanRuns``, and not where a look-behind's literal or the prefix
    # scan gives the next start, which the search finds faster: going on
    # from a refused ``(?i)a{4,}b`` stopped at every ``a``, 2-7x slower.
    # Nor where its lead bytes are fewer than the run's and it looks for them
    # fast: ``(?=[A-Z])\w{8,}`` took strides through every word between two
    # capitals, 15-45x slower.  ``(?=[a-m])\w{8,}`` goes on: it has one in
    # most words, and strides pass those 2-3x faster.
    # Nor, without the block scan, where it looks for them by ``memchr``: with
    # no ``gap``, ``[QZ]{4,}\b`` took strides to the subject's end, 48x slower.
    goOn:
      not (r.requiredByte.valid and r.requiredByte.regionOk) and
      r.regionFold.kind == rlNone and not r.leadBehind.valid and r.prefixScan == nil and
      not (leadFast and narrowed) and (BlockScan or not leadMemchr),
  )
  # As [soleScanOf]: in blocks where the search reads its lead set so, or
  # looks for its one or two bytes by ``memchr``.  Without the block scan
  # that would be a byte at a time, slower than any stride.
  when BlockScan:
    if result.goOn and leadFast:
      result.gapSet = result.accept
      if result.high != {}:
        result.gapSet = result.gapSet + {0x80'u8 .. 0xFF'u8}
      result.gap = initByteSetScan(result.gapSet)

proc chainWholeSteps(ast: Node, flags: RegexFlags, ch: LeadChain): int =
  ## [LeadChainObj.wholeSteps]: where ``ast`` is a sequence of one-byte
  ## leaves and unbounded greedy or possessive repeats of them, one element
  ## each, every element's set the ASCII bytes its leaf takes, the steps
  ## the machine charges for a match beyond its length: one for the
  ## sequence, one per leaf, and per repeat one for it, one per repetition
  ## and one for the repetition that fails (no ``qmax`` stops it).  A leaf
  ## takes one byte, a repetition one, so they sum to the length.  Else 0.
  ##
  ## Each repeat takes its whole run: the next element's set shares no byte
  ## with it ([chainPush]), so the machine's first answer, the run's end,
  ## is the one the rest goes on from, and giving some back would not help.
  ## Not under ``(?L)``, whose scan wants every answer.
  if ch == nil or ast == nil or ast.kind != nkConcat or ast.children.len != ch.len or
      rfFindLongest in flags:
    return 0
  var repeats = 0
  for i in 0 ..< ast.children.len:
    var leaf {.cursor.} = ast.children[i]
    if leaf.kind == nkQuantifier:
      if leaf.quantKind == qkLazy or leaf.quantMax >= 0:
        return 0
      inc repeats
      leaf = leaf.quantBody
    if leaf == nil or not singleWayLeaf(leaf, flags):
      return 0
    var accept: set[uint8]
    case leaf.kind
    of nkCharClass, nkCharType:
      if not leafRunAccepts(leaf, flags, accept):
        return 0
    of nkLiteral, nkEscapedLiteral:
      # Case folding may take a byte past ASCII for it (``k``, ``s``).
      let r = if leaf.kind == nkLiteral: leaf.rune else: leaf.escapedRune
      if int32(r) >= 0x80 or rfIgnoreCase in flags:
        return 0
      accept = {uint8(r)}
    else:
      return 0
    if accept != ch.elems[i].accept:
      return 0
  1 + 2 * repeats

proc chainPath(
    node: Node, flags: RegexFlags, ch: RegionChain, path: seq[int32], depth: int
): tuple[found, going: bool] =
  ## Descend to the literal [regionWalk] takes the required byte from, by the
  ## ``path`` it recorded (``depth`` concatenations taken so far), then add
  ## what stands before it on the way out.  ``going``: the chain may still
  ## grow leftwards.
  case node.kind
  of nkLiteral, nkEscapedLiteral:
    (true, true)
  of nkString:
    # Under folding the byte may follow letters of the string, each one
    # byte of its case closure or a character past ASCII ([regionAccept]).
    var going = true
    var i = stringRequiredAt(node, flags) - 1
    while going and i >= 0:
      let bs = FoldedLeadBytes[int32(node.runes[i])] * AllAsciiBytes
      going = chainPush(ch, bs, 1, 1)
      dec i
    (true, going)
  of nkConcat:
    # Read from the end: the walk added the outermost index last.
    let k = path.len - 1 - depth
    if k < 0 or path[k] >= node.children.len:
      return (false, false)
    let i = int(path[k])
    var (found, going) = chainPath(node.children[i], flags, ch, path, depth + 1)
    if not found:
      return (false, false)
    var j = i - 1
    while going and j >= 0:
      going = chainLeft(node.children[j], flags, ch)
      dec j
    (true, going)
  of nkGroup:
    chainPath(node.groupBody, flags, ch, path, depth)
  of nkCapture:
    chainPath(node.captureBody, flags, ch, path, depth)
  of nkNamedCapture:
    chainPath(node.namedCaptureBody, flags, ch, path, depth)
  of nkAtomicGroup:
    chainPath(node.atomicBody, flags, ch, path, depth)
  of nkFlagGroup:
    if node.flagBody == nil:
      # Never on the path: [regionWalk] refuses one without a body.
      (false, false)
    else:
      chainPath(node.flagBody, flags + node.flagsOn - node.flagsOff, ch, path, depth)
  of nkQuantifier:
    # The byte is in the first iteration: nothing of the repeat before it.
    if node.quantMin >= 1 and node.quantMax != 0:
      chainPath(node.quantBody, flags, ch, path, depth)
    else:
      (false, false)
  else:
    # A look-ahead's byte, or anything else: no chain.
    (false, false)

proc regionChainOf(
    ast: Node, flags: RegexFlags, rb: RequiredByteInfo, path: seq[int32], used: bool
): RegionChain =
  ## [RegionChain] for ``rb``, or nil.  Only where the byte is not in its
  ## prefix: then the first occurrence at or after a start is the one every
  ## match from that start ends its prefix at, so ruling it out rules out
  ## every start up to it.  ``used``: the search reads the region at all (see
  ## ``useRegion`` in [searchScan]); else no chain is built.
  if not used or not rb.regionOk or rb.byte in rb.prefix:
    return nil
  let ch = RegionChain()
  let (found, going) = chainPath(ast, flags, ch, path, 0)
  ch.complete = going
  # A last element that may be empty decides nothing, and leaves the one
  # before it next to whatever precedes the chain.
  while ch.len > 0 and ch.elems[ch.len - 1].min == 0:
    dec ch.len
    ch.complete = false
  if not found or ch.len == 0:
    return nil
  ch

type FoldFollow = object
  ## The bytes after ``lead`` in the characters past ASCII that may stand
  ## where an ASCII character stands under ``(?i)`` ([foldedLeadBytes]),
  ## position by position, every byte past the last character's end.
  lead: uint8
  next: array[MaxPrefixLen - 1, set[uint8]]

proc foldFollows(cp: int32): seq[FoldFollow] =
  ## A [FoldFollow] for every byte past ASCII in [foldedLeadBytes] of
  ## ``cp``.  [decodeAt] reads a continuation byte's low six bits only, so
  ## each is the four bytes that hold those: ``K`` (``\xE2\x84\xAA``) is
  ## ``\xE2`` then ``{x | x and 0x3F == 0x04}``, ``{x | x and 0x3F == 0x2A}``.
  ## Taken from the same characters and leads, so every byte
  ## [foldedLeadBytes] takes past ASCII has one.
  var sources: seq[int32]
  for v in caseFoldVariants(Rune(cp)):
    if int32(v) >= 0x80:
      sources.add int32(v)
  for f in MultiCharFolds:
    for j in 0 ..< f.len:
      if caseInsensitiveMatch(Rune(f.expansion[j]), Rune(cp), {rfIgnoreCase}):
        sources.add f.source
  for src in sources:
    for lead in readLeadBytes(src):
      let n = encLen(lead)
      var next: array[MaxPrefixLen - 1, set[uint8]]
      for i in 0 ..< next.len:
        if i + 1 < n:
          let bits = int((src shr (6 * (n - 2 - i))) and 0x3F)
          for x in 0 .. 255:
            if (x and 0x3F) == bits:
              next[i].incl uint8(x)
        else:
          next[i] = {0'u8 .. 0xFF'u8}
      var found = false
      for f in result.mitems:
        if f.lead == lead:
          for i in 0 ..< next.len:
            f.next[i] = f.next[i] + next[i]
          found = true
      if not found:
        result.add FoldFollow(lead: lead, next: next)

const FoldFollows = block:
  ## [foldFollows] for every ASCII character, worked out once.
  var t: array[128, seq[FoldFollow]]
  for c in 0 .. 127:
    t[c] = foldFollows(int32(c))
    var leads: set[uint8]
    for f in t[c]:
      leads.incl f.lead
    doAssert leads == FoldedLeadBytes[c] * {0x80'u8 .. 0xFF'u8}
  t

const ByteWeight = block:
  ## Rough frequency of each byte in source text, for choosing what is
  ## least likely to be present.  Only the order matters.
  var t: array[256, int]
  for b in 0 .. 255:
    t[b] = 1
  t[ord(' ')] = 30
  for c in "etaoinsrl":
    t[ord(c)] = 12
  for c in "cdumphfgywb_":
    t[ord(c)] = 6
  for c in "vkxjqz0123456789\t":
    t[ord(c)] = 3
  for c in "ETAOINSRLCDUMPHFGYWB":
    t[ord(c)] = 3
  t

func rareBytes(str: string): tuple[at, at2: int] =
  ## Where ``str``'s least likely byte stands by ``ByteWeight``, the first
  ## of a tie, and where its next least likely one does, at another place.
  ## A copy of the first's byte weighs a little more than a space there: it
  ## comes in runs (``\t\t``, ``qq``), so it rules out few starts the first
  ## does not, and a space at its own distance from the first rules out more
  ## (``\t\t `` in tab-indented code).  A one-byte ``str`` gets ``at2`` 0.
  for i in 1 ..< str.len:
    if ByteWeight[uint8(str[i])] < ByteWeight[uint8(str[result.at])]:
      result.at = i
  template weight2(i: int): int =
    if str[i] == str[result.at]:
      ByteWeight[uint8(' ')] + 1
    else:
      ByteWeight[uint8(str[i])]

  result.at2 = -1
  for i in 0 ..< str.len:
    if i != result.at and (result.at2 < 0 or weight2(i) < weight2(result.at2)):
      result.at2 = i
  if result.at2 < 0:
    result.at2 = 0

const ByteWeights = block:
  ## The weights ``ByteWeight`` gives, lightest first.
  var weights: seq[int]
  for w in ByteWeight:
    if w notin weights:
      weights.add w
  weights.sort()
  weights

const WeightSteps = block:
  ## ``ByteWeight`` as steps: each weight a byte has, how far it stands above
  ## the next lighter one, and the bytes that weigh at least that much.  A
  ## set weighs the sum over the steps of the step times how many of its
  ## bytes the step holds.
  var steps: array[ByteWeights.len, tuple[step: int, bytes: set[uint8]]]
  var below = 0
  for i, w in ByteWeights:
    for b in 0 .. 255:
      if ByteWeight[b] >= w:
        steps[i].bytes.incl uint8(b)
    steps[i].step = w - below
    below = w
  steps

func popCount(x: uint64): int {.inline.} =
  ## The builtin is a libgcc call without ``-mpopcnt``.
  var v = x - ((x shr 1) and 0x5555555555555555'u64)
  v = (v and 0x3333333333333333'u64) + ((v shr 2) and 0x3333333333333333'u64)
  v = (v + (v shr 4)) and 0x0F0F0F0F0F0F0F0F'u64
  int((v * 0x0101010101010101'u64) shr 56)

const SmallSet = 8 ## The members [setWeight] reads one by one before it counts.

proc setWeight(bs: set[uint8]): int =
  ## The sum of ``ByteWeight`` over ``bs``, a word at a time: the walk weighs
  ## every class and every join, and a set read member by member tests all
  ## 256 bytes.
  when nimvm:
    for b in bs:
      result += ByteWeight[b]
  else:
    let words = cast[array[4, uint64]](bs)
    when cpuEndian == littleEndian:
      # A letter's leads are a few bytes, and cheaper read by them.  Elsewhere
      # a set's storage is not its bit order, which counting does not need.
      var left = SmallSet
      block small:
        for i in 0 .. 3:
          var w = words[i]
          while w != 0:
            if left == 0:
              break small
            dec left
            result += ByteWeight[uint8(i * 64 + countTrailingZeroBits(w))]
            w = w and (w - 1)
        return
      result = 0
    for s in WeightSteps:
      let held = cast[array[4, uint64]](s.bytes)
      var n = 0
      for i in 0 .. 3:
        n += popCount(words[i] and held[i])
      result += s.step * n

func weighedLeads(bs: set[uint8], classLeads: bool): set[uint8] {.inline.} =
  ## ``bs`` as it is weighed: under ``classLeads``, where it holds a class's
  ## lead bytes past ASCII ([classLeadBytes]), with every lead byte.  The
  ## class's leads are as common as its script, which ``ByteWeight`` does not
  ## know: over German text ``foo|[äöü]q`` took 130 ms by ``{f, C3, E0, F0}``,
  ## which weighs as ``{f, q}``, and none by ``{f, q}``.  A literal's leads
  ## are weighed as they are: the prefix scan reads on past them
  ## ([matchPrefix]).  So the narrowed leads change what is scanned, not
  ## which set the search looks for nor how (notes/GREP_WORKLOAD.md §3.18).
  ## [matchPrefix] weighs the hint as it is, as it weighs its own sets, taken
  ## from the same classes: weighed against the hint with every lead byte, a
  ## prefix over ``[α-ω]{3}`` won and took 11% longer over Greek text.
  if classLeads:
    bs + ClassLeadBytes
  else:
    bs

func hintWeight(fc: FirstCharInfo): int =
  ## [setWeight] of the first-byte hint's set, [weighedLeads] applied.
  case fc.kind
  of fcByte:
    ByteWeight[fc.byte]
  of fcByteSet:
    setWeight(weighedLeads(fc.bytes, fc.classLeads))
  else:
    0

const FoldedWeight = block:
  ## [setWeight] of each [FoldedLeadBytes] entry.
  var t: array[128, int]
  for c in 0 .. 127:
    t[c] = setWeight(FoldedLeadBytes[c])
  t

const TotalWeight = block:
  var t = 0
  for w in ByteWeight:
    t += w
  t

func leadsApart(bs: set[uint8]): bool =
  ## Whether few words hold a byte of ``bs``: its lower-case letters are none,
  ## or rare ones.  Not by the weight of all of ``bs``: ``[A-Z]`` weighs more
  ## than ``[a-f]``, and capitals stand far apart in prose and in code.
  setWeight(bs * {uint8('a') .. uint8('z')}) * 32 <= TotalWeight

func weightShare(bs: set[uint8]): float =
  ## The share of bytes expected to be in ``bs``.
  setWeight(bs).float / TotalWeight.float

const CasePair = block:
  ## An ASCII letter's two cases, as a set; ``{}`` for the rest.
  var t: array[128, set[uint8]]
  for c in 'a' .. 'z':
    t[ord(c)] = {uint8(c), uint8(c) - 0x20}
    t[ord(c) - 0x20] = t[ord(c)]
  t

const PairOrSpelled = block:
  ## Whether an ASCII letter's simple fold variants are its two cases alone,
  ## so that only a multi-character fold brings another character
  ## ([spelledAround]): every letter but ``k`` and ``s``.
  var t: array[128, bool]
  for c in 'a' .. 'z':
    var only = true
    for v in caseFoldVariants(Rune(ord(c))):
      if int32(v) >= 0x80:
        only = false
    t[ord(c)] = only
    t[ord(c) - 0x20] = only
  t

func casePairOf(bs: set[uint8]): int =
  ## The lower case of the ASCII letter whose two cases ``bs`` is, or -1.
  ## By words: a set read member by member tests every byte up to its first.
  when cpuEndian == littleEndian:
    let words = cast[array[4, uint64]](bs)
    let w = words[1] # 0x40 .. 0x7F
    if (words[0] or words[2] or words[3]) != 0 or w == 0:
      return -1
    let upper = countTrailingZeroBits(w) # 'A' is bit 1
    if upper in 1 .. 26 and w == ((1'u64 shl upper) or (1'u64 shl (upper + 32))):
      int(0x60 + upper)
    else:
      -1
  else:
    for b in bs:
      let lower = b or 0x20
      if lower in uint8('a') .. uint8('z') and bs == CasePair[lower]:
        return int(lower)
      return -1
    -1

const
  PrefixRarity = 50
    ## A prefix is to leave at most one start in this many ([matchPrefix]).
  FoldGain = 4
    ## How many times rarer than the start scan's a fold string is to be
    ## ([requiredLiteral]), as [PrefixGain] has it for a prefix.
  FoldStartRate = 1.0 / PrefixRarity
    ## The fewest starts the scan may leave for a fold string to be taken
    ## at all: [PrefixRarity]'s.  Under it (a word's bucket prefix), its rate
    ## overlaps the prefix's and tells nothing; over the GREP corpus, plain /
    ## line ms, main → with it: ``(?i)filter`` 64 → 97 / 88 → 110,
    ## ``(?i)string`` 111 → 120, ``(?i)select`` 58 → 64, where
    ## ``(?i)static`` 85 → 75 / 112 → 86 and ``(?i)status`` 88 → 83.

func foldRate(str, mask: string): float =
  ## The share of positions an ``rlFoldString`` of ``str`` and ``mask`` is
  ## expected to stand at, its bytes taken apart.
  result = 1.0
  for i in 0 ..< str.len:
    let b = uint8(str[i])
    result *=
      weightShare(
        if mask[i] == '\0':
          {b}
        else:
          CasePair[b]
      )

func exactRate(str: string): float =
  ## [foldRate] for a string compared byte for byte.
  result = 1.0
  for c in str:
    result *= weightShare({uint8(c)})

func rarestWindow(str, mask: string): int =
  ## Where the [MaxFoldNeedle] bytes of ``str`` that [foldRate] finds least
  ## likely begin.
  var best = Inf
  for at in 0 .. str.len - MaxFoldNeedle:
    let r = foldRate(str[at ..< at + MaxFoldNeedle], mask[at ..< at + MaxFoldNeedle])
    if r < best:
      best = r
      result = at

proc scanRate(p: PrefixScan): float {.gcsafe.}

proc startRate(fc: FirstCharInfo, prefix: PrefixScan, lead: RequiredLiteral): float =
  ## The share of positions the search's scan for a start leaves: under a
  ## ``lead`` string ([leadLiteral]) its own, which the scan looks for whole.
  ## Under ``prefix`` that scan may read a rare pair by ``memchr``
  ## instead ([leadSetScan]); either rate is then under [FoldStartRate]
  ## (``RarePairWeight / TotalWeight`` is 6/518), which refuses the same.
  if lead.kind == rlString:
    exactRate(lead.str)
  elif prefix != nil:
    scanRate(prefix)
  elif fc.kind in {fcByte, fcByteSet}:
    hintWeight(fc).float / TotalWeight.float
  else:
    1.0

func foldRareBytes(str, mask: string): tuple[at, at2: int] =
  ## [rareBytes] for an ``rlFoldString``: a letter weighs as both its cases,
  ## the only bytes [findFoldNeedle] compares it with (as in [foldRate]).
  template weight(i: int): int =
    let b = uint8(str[i])
    if mask[i] == '\0':
      ByteWeight[b]
    else:
      ByteWeight[b] + ByteWeight[b xor 0x20]

  for i in 1 ..< str.len:
    if weight(i) < weight(result.at):
      result.at = i
  template weight2(i: int): int =
    if str[i] == str[result.at]:
      ByteWeight[uint8(' ')] + 1
    else:
      weight(i)

  result.at2 = -1
  for i in 0 ..< str.len:
    if i != result.at and (result.at2 < 0 or weight2(i) < weight2(result.at2)):
      result.at2 = i

func orderPair(fc: var FirstCharInfo, flags: RegexFlags) =
  ## Puts the likelier byte of a pair first: [findEither] reads a whole window
  ## for the first, and for the other only up to its hit, so ``[eE]`` by its
  ## ``E`` first would read a window at every ``e``.  ``\n`` counts as a middling
  ## letter here: ``ByteWeight`` has it as rare as a control byte, but nearly
  ## every text holds it, and may well lack the other.  Under ``rfLineMode`` it
  ## goes last: the scan reads a line's view, which holds none.  A tie is left
  ## as it is.
  func weight(b: uint8): int =
    if b == uint8('\n'):
      if rfLineMode in flags:
        -1
      else:
        ByteWeight[uint8('c')]
    else:
      ByteWeight[b]

  if fc.kind == fcByteSet and fc.pairOk and weight(fc.pair[1]) > weight(fc.pair[0]):
    swap(fc.pair[0], fc.pair[1])

const LeadScanWeight = 120
  ## The heaviest lead set ([setWeight]) the scan looks for a block at a
  ## time.  A heavier one, such as ``[a-z]`` (192) or ``\w``'s, is met within
  ## a few bytes of most positions, where a byte at a time is cheaper than a
  ## call: the block scan cost ``(\w+\s+){3}\w+\(`` 5.1% more instructions
  ## over the GREP corpus (notes/GREP_WORKLOAD.md §3.8).
  ## ``[A-Z]`` weighs 66 and ``{b, c, f, g, q, z}`` 30.

const RarePairWeight = 6
  ## A pair no heavier than this keeps its ``memchr`` scan ([findEither]) even where
  ## there is a set prefix: it looks for both bytes by ``memchr`` from the start,
  ## where [findPrefix] does only after a stretch without either.  A bucket
  ## prefix (``shuffle``) is read instead either way: ``TODO|FIXME``.

proc leadSetScan(fc: FirstCharInfo, prefix: PrefixScan): ByteSetScan =
  ## The scan's lead set laid out for the block scan, or ``runs`` 0 where it
  ## reads a byte at a time: a heavy set, and a pair, which the scan looks
  ## for by ``memchr`` ([findEither]).  Under ``prefix`` the first
  ## position's, some or all of ``fc.bytes``, so that ``runs`` sends the scan
  ## to the block loop.  Under a bucket prefix, where that has too many runs,
  ## a range around it instead, which no one reads but for ``runs``: the
  ## scan reads the prefix, and line mode reads ``leadScan`` only without
  ## one.
  if prefix != nil:
    if not fc.pairOk or hintWeight(fc) > RarePairWeight or prefix.shuffle != 0:
      result = prefix.scans[0]
      if result.runs == 0 and prefix.shuffle != 0:
        # Too many runs for the block test, which the bucket scan does not
        # read: one run from its least byte to its greatest sends it there.
        # [shuffleLayOut] refuses an empty set, and a range of every byte.
        var lo, hi = -1
        for b in prefix.sets[0]:
          if lo < 0:
            lo = int(b)
          hi = int(b)
        result = initByteSetScan({uint8(lo) .. uint8(hi)})
        when not defined(release):
          doAssert result.runs != 0
  elif fc.kind == fcByteSet and not fc.pairOk and hintWeight(fc) <= LeadScanWeight:
    result = initByteSetScan(fc.bytes)

type
  ReqSet = object
    ## The least likely byte set some node requires, for an alternation
    ## branch.  Any one required byte will do, so no run is kept.
    weight: int ## -1 while nothing is required.
    bs: set[uint8]
    classLeads: bool ## As [FirstCharInfo] has it: ``weight`` is [weighedLeads]'.

  ReqWalk = object
    ## [requiredLiteral]'s walk, which keeps the best string and set as it
    ## goes.  ``run`` holds the bytes read since the last node that was not a
    ## literal: the subject holds them back to back.
    run: string
    runAtStart: bool
    atStart: bool ## Nothing a match must consume has been passed yet.
    skipStart: bool
      ## Leave out what begins at the match start: the first-byte scan
      ## already looks for it.
    skipByte: int ## The byte ``requiredByte`` tests, or -1.
    str: string ## Longest required string of two or more bytes.
    set: ReqSet
    foldRun: string
      ## ``run``'s bytes and, under ``(?i)``, the letters it breaks at that
      ## stand for both their cases only (no other character folds to them
      ## one for one, and none whose multi-character fold holds them may
      ## stand here: [spelledAround]), lower case, back to back: what
      ## [RequiredLiteral]'s ``rlFoldString`` looks for.  Kept only from the
      ## first such letter on (``foldOn``); till then it is ``run`` itself,
      ## which costs the patterns without one nothing.
    foldMask: string ## 0x20 for such a letter in ``foldRun``, else 0.
    foldRunAtStart: bool
    foldOn: bool
    foldStr, foldStrMask: string
      ## Longest ``foldRun`` of two bytes or more holding such a letter,
      ## uncut.
    noFold: bool ## Keep no fold run: no one reads ``foldStr`` ([lineLiteral]).
    hist: array[2, int32]
      ## The last two literals since the last node that is none, latest
      ## first, for [spelledAround]: no multi-character fold is longer than
      ## three.  ``histLen`` of them are known.
    histLen: int

proc offer(s: var ReqSet, bs: set[uint8], weight: int, classLeads = false) =
  if s.weight < 0 or weight < s.weight:
    s.weight = weight
    s.bs = bs
    s.classLeads = classLeads

proc offerSet(
    w: var ReqWalk, bs: set[uint8], weight: int, atStart: bool, classLeads = false
) =
  if atStart and w.skipStart:
    return
  if w.skipByte >= 0 and bs == {uint8(w.skipByte)}:
    return
  w.set.offer(bs, weight, classLeads)

proc flushFold(w: var ReqWalk) =
  if not w.foldOn:
    return
  w.foldOn = false
  if w.foldRun.len >= 2 and w.foldRun.len > w.foldStr.len and
      not (w.foldRunAtStart and w.skipStart):
    # Whole: [requiredLiteral] cuts it to its rarest [MaxFoldNeedle] bytes.
    w.foldStr = w.foldRun
    w.foldStrMask = w.foldMask

proc addFold(w: var ReqWalk, b: char) {.inline.} =
  ## A byte compared as itself, after ``run``'s.
  if w.foldOn:
    w.foldRun.add b
    w.foldMask.add '\0'

proc addFoldLetter(w: var ReqWalk, lower: char) =
  ## A letter that stands for both its cases.  Before ``run`` is flushed:
  ## the fold run begins with it, where it has not begun yet.
  if w.noFold:
    return
  if not w.foldOn:
    w.foldOn = true
    w.foldRun = w.run
    w.foldMask = newString(w.run.len) # zeroed
    w.foldRunAtStart = if w.run.len > 0: w.runAtStart else: w.atStart
  w.foldRun.add lower
  w.foldMask.add '\x20'

proc histAdd(w: var ReqWalk, cp: int32) {.inline.} =
  w.hist[1] = w.hist[0]
  w.hist[0] = cp
  w.histLen = min(w.histLen + 1, 2)

proc flushExact(w: var ReqWalk) =
  if w.run.len == 0:
    return
  if w.run.len == 1:
    let b = uint8(w.run[0])
    w.offerSet({b}, ByteWeight[b], w.runAtStart)
  elif not (w.runAtStart and w.skipStart) and w.run.len > w.str.len:
    w.str = w.run
  w.run.setLen(0)

proc flushRun(w: var ReqWalk) =
  w.flushExact()
  w.flushFold()

proc reqBreak(w: var ReqWalk) =
  ## A node that may consume, but whose bytes are not known: what follows is
  ## neither next to the run nor at the match start, nor folds with the
  ## literals before it.
  w.flushRun()
  w.histLen = 0
  w.atStart = false

const MultiAt = block:
  ## For each ASCII character, the [MultiCharFolds] expansions that hold it,
  ## with where: what [spelledAround] reads.
  var t: array[128, seq[tuple[exp: array[3, int32], len, at: int]]]
  for c in 0 .. 127:
    for f in MultiCharFolds:
      for j in 0 ..< f.len:
        if caseInsensitiveMatch(Rune(f.expansion[j]), Rune(c), {rfIgnoreCase}):
          t[c].add (f.expansion, f.len, j)
  t

proc spelledAround(w: ReqWalk, cp: int32, next: openArray[Rune]): bool =
  ## Whether the literals around ``cp`` may spell a multi-character fold
  ## that holds it (``st`` around a ``t``, for ``ﬆ``), so that a subject
  ## character with no byte of ``cp``'s may stand there.  ``w.hist`` holds
  ## the literals before it back to the last node that is none, which no fold
  ## reaches across ([stringAdvance] folds within a run of literals); what
  ## lies past ``next`` is not known, and may spell one.
  for (exp, n, at) in MultiAt[cp]:
    var spelled = true
    for k in 0 ..< n:
      let d = k - at
      if d < 0:
        if -d > w.histLen or
            not caseInsensitiveMatch(Rune(exp[k]), Rune(w.hist[-d - 1]), {rfIgnoreCase}):
          spelled = false
          break
      elif d > 0 and d <= next.len and
          not caseInsensitiveMatch(Rune(exp[k]), next[d - 1], {rfIgnoreCase}):
        spelled = false
        break
    if spelled:
      return true
  false

proc reqRune(w: var ReqWalk, cp: int32, flags: RegexFlags, next: openArray[Rune] = []) =
  ## A literal character the match consumes here; ``next`` the literals of
  ## its string after it.
  if w.run.len == 0:
    w.runAtStart = w.atStart
  if not flags.foldsCase:
    # Compared byte for byte ([matchBytes]), ``(?I)`` alone too.
    var buf: array[4, char]
    let n = utf8Encode(cp, buf)
    for i in 0 ..< n:
      w.run.add buf[i]
      w.addFold(buf[i])
  elif cp >= 0x80:
    w.flushRun()
    if foldsAboveAscii(flags) and foldsPlainly(Rune(cp)):
      # Its fold class alone matches it, each member by any lead byte
      # [decodeAt] reads ([foldClassLeads]): ``(?i)ш`` holds one of
      # ``[\xD0\xD1\xE0\xF0]``.  Line mode's prefix for it ([addFoldClass])
      # leaves [prefixPicksLines] this set to weigh.
      let bs = foldClassLeads(Rune(cp))
      w.offerSet(bs, setWeight(bs), w.atStart)
    # Else a fold reaches other encodings, and nothing is stated.  It may
    # still spell a fold with the letters around it (``ʼn``), so ``hist``
    # keeps it.
    w.atStart = false
    w.histAdd cp
    return
  elif FoldedLeadBytes[cp] == {uint8(cp)}:
    # No other character folds to it: still its own byte, next to the run.
    w.run.add char(cp)
    w.addFold(char(cp))
  elif FoldedLeadBytes[cp] == CasePair[cp] or
      (PairOrSpelled[cp] and not w.noFold and not w.spelledAround(cp, next)):
    # Its other case alone folds to it, one byte too, and no character
    # whose multi-character fold holds it may stand here ([foldedLeadBytes]
    # counts every one): the fold run goes on.
    w.addFoldLetter(char(uint8(cp) or 0x20))
    w.flushExact()
    w.offerSet(FoldedLeadBytes[cp], FoldedWeight[cp], w.atStart)
  else:
    w.flushRun()
    w.offerSet(FoldedLeadBytes[cp], FoldedWeight[cp], w.atStart)
  w.histAdd cp
  w.atStart = false

proc reqClassBytes(node: Node, flags: RegexFlags): set[uint8] =
  ## [leafLeadBytes], less the set of every byte, which no subject lacks.
  result = leafLeadBytes(node, flags)
  if result == {0'u8 .. 255'u8}:
    result = {}

type ReqPair = object
  ## [reqBest]'s answer twice: ``plain`` from the literals alone, ``wide``
  ## counting classes and types too, and never likelier.  A class can be a
  ## branch's least likely set and still join into a likelier one:
  ## ``[uU]r|[bB]r|r`` joins ``{u, U, b, B, r}`` where the literals give
  ## ``{r}``.  So an alternation joins both, and ``wide`` keeps the lighter.
  plain, wide: ReqSet

const NoReqPair = ReqPair(plain: ReqSet(weight: -1), wide: ReqSet(weight: -1))

proc offer(p: var ReqPair, bs: set[uint8], weight: int) =
  p.plain.offer(bs, weight)
  p.wide.offer(bs, weight)

proc offerByte(p: var ReqPair, cp: int32, flags: RegexFlags) =
  ## A literal character's lead byte, or under folding what may stand for it.
  if not flags.foldsCase:
    var buf: array[4, char]
    discard utf8Encode(cp, buf)
    let b = uint8(buf[0])
    p.offer({b}, ByteWeight[b])
  elif cp < 0x80:
    p.offer(FoldedLeadBytes[cp], FoldedWeight[cp])
  elif foldsAboveAscii(flags) and foldsPlainly(Rune(cp)):
    # As [reqRune] has it: ``(?i)Шерлок|Джон`` joins its branches' sets.
    let bs = foldClassLeads(Rune(cp))
    p.offer(bs, setWeight(bs))

proc reqUnion(node: Node, flags: RegexFlags): ReqPair {.gcsafe.}

proc reqBest(p: var ReqPair, node: Node, flags: RegexFlags) =
  ## The least likely byte set ``node`` requires, into ``p``.
  if node == nil:
    return
  case node.kind
  of nkLiteral:
    p.offerByte(int32(node.rune), flags)
  of nkEscapedLiteral:
    p.offerByte(int32(node.escapedRune), flags)
  of nkString:
    for r in node.runes:
      p.offerByte(int32(r), flags)
  of nkConcat:
    var cur = flags
    for child in node.children.view:
      if child.kind == nkFlagGroup and child.flagBody == nil:
        cur = cur + child.flagsOn - child.flagsOff
      else:
        p.reqBest(child, cur)
  of nkCapture:
    p.reqBest(node.captureBody, flags)
  of nkNamedCapture:
    p.reqBest(node.namedCaptureBody, flags)
  of nkGroup:
    p.reqBest(node.groupBody, flags)
  of nkAtomicGroup:
    p.reqBest(node.atomicBody, flags)
  of nkFlagGroup:
    if node.flagBody != nil:
      p.reqBest(node.flagBody, flags + node.flagsOn - node.flagsOff)
  of nkLookaround:
    if node.lookKind == lkAhead:
      p.reqBest(node.lookBody, flags)
  of nkQuantifier:
    if node.quantMin >= 1:
      p.reqBest(node.quantBody, flags)
  of nkAlternation:
    let u = reqUnion(node, flags)
    if u.plain.weight >= 0:
      p.plain.offer(u.plain.bs, u.plain.weight)
    if u.wide.weight >= 0:
      p.wide.offer(u.wide.bs, u.wide.weight, u.wide.classLeads)
  of nkCharClass, nkCharType:
    let bs = reqClassBytes(node, flags)
    if bs != {}:
      let leads = narrowedLeads(bs)
      p.wide.offer(bs, setWeight(weighedLeads(bs, leads)), leads)
  else:
    discard

proc reqUnion(node: Node, flags: RegexFlags): ReqPair =
  ## One least likely set from each branch of the alternation ``node``,
  ## joined, as [ReqPair] keeps them; ``weight`` -1 where some branch
  ## requires nothing.
  result = NoReqPair
  if node.alternatives.len == 0:
    return
  var plain, wide: set[uint8]
  var plainHeld = true
  var leads = false ## Whether ``wide`` holds a class's narrowed leads.
  for alt in node.alternatives.view:
    var b = NoReqPair
    b.reqBest(alt, flags)
    if b.wide.weight < 0:
      # Nor does ``plain``, which takes no offer ``wide`` does not.
      return
    wide = wide + b.wide.bs
    leads = leads or b.wide.classLeads
    if b.plain.weight < 0:
      plainHeld = false
    else:
      plain = plain + b.plain.bs
  result.wide =
    ReqSet(weight: setWeight(weighedLeads(wide, leads)), bs: wide, classLeads: leads)
  if plainHeld:
    result.plain = ReqSet(weight: setWeight(plain), bs: plain)
    if result.plain.weight < result.wide.weight:
      result.wide = result.plain

proc reqWalk(w: var ReqWalk, node: Node, flags: RegexFlags) {.gcsafe.}

proc reqLookAhead(w: var ReqWalk, body: Node, flags: RegexFlags) =
  ## [reqWalk] of a look-ahead's ``body``, from the run and back to it.  Its
  ## own proc: the state it saves are strings, whose destructors in
  ## [reqWalk] cost every call (grammar compile +0.06% Ir).
  # ``var``, so a copy: under refc a ``let`` shares the buffer the body
  # goes on to append to.
  var run = w.run
  # Copied only where kept ([addFoldLetter]).
  var foldRun, foldMask: string
  if w.foldOn:
    foldRun = w.foldRun
    foldMask = w.foldMask
  let hist = w.hist
  let histLen = w.histLen
  let foldOn = w.foldOn
  let foldRunAtStart = w.foldRunAtStart
  let runAtStart = w.runAtStart
  let atStart = w.atStart
  # What it reads at the start stays even where the match consumes the
  # scan's byte: ``(?=enum\b)\w+`` scans for ``e``, and one ``memmem``
  # for ``enum`` turns away the lines where every ``e`` would be tried.
  # A run it goes on from is the match's own (``a(?=bc)``), and stays
  # with the scan.
  # So is a fold run, whose last letter flushed ``run`` (``(?i)e(?=num)``).
  let skipStart = w.skipStart
  if w.run.len == 0 and not w.foldOn:
    w.skipStart = false
  w.reqWalk(body, flags)
  w.flushRun()
  w.skipStart = skipStart
  w.run = run
  w.runAtStart = runAtStart
  w.foldRun = foldRun
  w.foldMask = foldMask
  w.hist = hist
  w.histLen = histLen
  w.foldOn = foldOn
  w.foldRunAtStart = foldRunAtStart
  w.atStart = atStart

proc reqWalk(w: var ReqWalk, node: Node, flags: RegexFlags) =
  if node == nil:
    return
  case node.kind
  of nkLiteral:
    w.reqRune(int32(node.rune), flags)
  of nkEscapedLiteral:
    w.reqRune(int32(node.escapedRune), flags)
  of nkString:
    if not flags.foldsCase:
      # [stringAdvance] compares ``bytes``, ``(?I)`` alone too.
      if w.run.len == 0:
        w.runAtStart = w.atStart
      w.run.add node.bytes
      if w.foldOn:
        for b in node.bytes:
          w.addFold(b)
      # Only the last two are kept.
      for i in max(0, node.runes.len - 2) ..< node.runes.len:
        w.histAdd int32(node.runes[i])
      w.atStart = false
    else:
      for i, r in node.runes:
        w.reqRune(int32(r), flags, node.runes.toOpenArray(i + 1, node.runes.high))
  of nkConcat:
    var cur = flags
    for child in node.children.view:
      if child.kind == nkFlagGroup and child.flagBody == nil:
        cur = cur + child.flagsOn - child.flagsOff
      else:
        w.reqWalk(child, cur)
  of nkCapture:
    w.reqWalk(node.captureBody, flags)
  of nkNamedCapture:
    w.reqWalk(node.namedCaptureBody, flags)
  of nkGroup:
    w.reqWalk(node.groupBody, flags)
  of nkAtomicGroup:
    w.reqWalk(node.atomicBody, flags)
  of nkFlagGroup:
    if node.flagBody != nil:
      w.reqWalk(node.flagBody, flags + node.flagsOn - node.flagsOff)
  of nkAnchor, nkCalloutMax, nkCalloutCount, nkCalloutCmp:
    discard # Zero-width: the run goes on past it.
  of nkLookaround:
    # Zero-width too.  A look-ahead reads from where the match stands, so
    # its body goes on from the run, but the match goes on from before it.
    # A look-behind reads before the search start, and a negative form
    # needs nothing.
    if node.lookKind == lkAhead:
      w.reqLookAhead(node.lookBody, flags)
  of nkQuantifier:
    # The first iteration is mandatory and follows the run; what comes after
    # it is neither.
    if node.quantMin >= 1:
      w.reqWalk(node.quantBody, flags)
    w.reqBreak()
  of nkAlternation:
    # Every branch requires something, or nothing is stated: then one byte
    # set from each, joined.
    w.flushRun()
    let u = reqUnion(node, flags).wide
    if u.weight >= 0:
      w.offerSet(u.bs, u.weight, false, u.classLeads)
    w.reqBreak()
  of nkCharClass, nkCharType:
    # One character whose bytes are not known, only those it begins with:
    # a set, as for an alternation.  ``[a-zA-Z_]`` turns away a line of
    # ``/****/``, which Oniguruma's map refuses too.
    # [offerSet] would leave it to the scan too, and so would [flushFold] a
    # fold run there; testing first saves the weighing.
    let bs =
      if w.atStart and w.skipStart:
        {}
      else:
        reqClassBytes(node, flags)
    let pair = casePairOf(bs)
    if pair >= 0:
      # A letter's two cases and nothing else (``[tT]``), each one byte: the
      # fold run goes on, as for a letter under ``(?i)``.
      w.addFoldLetter(char(pair))
      w.flushExact()
      w.offerSet(bs, setWeight(bs), w.atStart)
      w.histLen = 0
      w.atStart = false
      return
    w.flushRun()
    if bs != {}:
      let leads = narrowedLeads(bs)
      w.offerSet(bs, setWeight(weighedLeads(bs, leads)), w.atStart, leads)
    w.reqBreak()
  else:
    # References, calls, conditions and absent operators state no byte here.
    w.reqBreak()

proc leadBytes(node: Node, flags: RegexFlags, str: var string, alts: bool): bool =
  ## Adds to ``str`` the bytes every match consumes first from ``node`` on,
  ## compared byte for byte; true where ``node`` consumes nothing else, so
  ## what follows it goes on from them.  Walks concats and groups, passes
  ## over what consumes nothing ([consumesNothing]) and stops inside an
  ## alternation, after what its branches share, or before it without
  ## ``alts``; [leadLiteral] holds its string to the scan's first byte.
  if node == nil:
    return true
  case node.kind
  of nkLiteral, nkEscapedLiteral:
    if flags.foldsCase:
      return false
    let cp =
      if node.kind == nkLiteral:
        int32(node.rune)
      else:
        int32(node.escapedRune)
    var buf: array[4, char]
    let n = utf8Encode(cp, buf)
    for i in 0 ..< n:
      str.add buf[i]
    true
  of nkString:
    if flags.foldsCase:
      return false
    # [stringAdvance] compares ``bytes``.
    str.add node.bytes
    true
  of nkCapture:
    leadBytes(node.captureBody, flags, str, alts)
  of nkNamedCapture:
    leadBytes(node.namedCaptureBody, flags, str, alts)
  of nkGroup:
    leadBytes(node.groupBody, flags, str, alts)
  of nkAtomicGroup:
    leadBytes(node.atomicBody, flags, str, alts)
  of nkFlagGroup:
    node.flagBody == nil or
      leadBytes(node.flagBody, flags + node.flagsOn - node.flagsOff, str, alts)
  of nkQuantifier:
    # The first iteration is the match's; what follows it is not known.
    if node.quantMin >= 1:
      discard leadBytes(node.quantBody, flags, str, alts)
    false
  of nkConcat:
    var cur = flags
    for child in node.children.view:
      if child.kind == nkFlagGroup and child.flagBody == nil:
        cur = cur + child.flagsOn - child.flagsOff
      elif child.kind in
          {nkAnchor, nkLookaround, nkCalloutMax, nkCalloutCount, nkCalloutCmp} or
          consumesNothing(child):
        discard
      elif not leadBytes(child, cur, str, alts):
        return false
    true
  of nkAlternation:
    # What the branches' strings share: ``fn is_|fn as_`` begins with
    # ``fn ``, as ``fn (?:is_|as_)`` does.  Where they part is not known.
    if not alts:
      return false
    var shared = ""
    for i, alt in node.alternatives.view:
      var s = ""
      discard leadBytes(alt, flags, s, alts)
      if i == 0:
        shared = s
      else:
        var n = 0
        while n < min(s.len, shared.len) and s[n] == shared[n]:
          inc n
        shared.setLen(n)
      if shared.len == 0:
        break
    str.add shared
    false
  else:
    false

proc leadLiteral(
    ast: Node, flags: RegexFlags, fc: FirstCharInfo, alts: bool
): RequiredLiteral =
  ## The string every match begins with, for the scan to look for whole
  ## ([Regex.leadLit]): two bytes or more, where the scan would look for its
  ## first byte alone (``fcByte``).  Whatever ``literalScan`` says: where it
  ## is false (Oniguruma's optimizer picks a later string) the scan still
  ## looks for this one, in its second form ([Regex.altScan]), and walks
  ## characters only past a hit inside one.
  ## Under ``rfLineMode`` too, where the scan inside a line looks for it
  ## (notes/GREP_WORKLOAD.md §3.28).  ``alts`` is [leadBytes]'s.
  if fc.kind != fcByte:
    return
  var str = ""
  discard leadBytes(ast, flags, str, alts)
  if str.len < 2 or uint8(str[0]) != fc.byte:
    return
  result.kind = rlString
  result.str = str
  (result.at, result.at2) = rareBytes(str)

func pickRate(str: string): float =
  ## The share of lines ``str`` is expected to stand in, for weighing it
  ## against a byte that would be looked for instead: its least likely
  ## byte's ([lineShare]), a quarter of that for each further character, two
  ## at most.  A word is as common as its text makes it, however long:
  ## ``return`` is not rarer than ``$``.  [exactRate] takes the bytes apart,
  ## and has ``in`` rarer than ``@``; ``ByteWeight`` has ``=`` as rare as
  ## ``@``.  A run of one character counts once: an indentation is as common
  ## as a blank.  One the end of ``str`` cuts short, as where two branches part
  ## inside it, does not count.
  ##
  ## A byte past ASCII counts as in every line, and a character's bytes as
  ## one: a text in its script is full of it, which the shares, measured over
  ## source code, do not show.
  result = 1.0
  for c in str:
    if uint8(c) < 0x80:
      result = min(result, lineShare(uint8(c)))
  var further = 0
  var prev = -1 # where the character before begins; its length is ``prevLen``
  var prevLen = 0
  var i = 0
  while i < str.len:
    let n =
      case uint8(str[i])
      of 0xC2'u8 .. 0xDF'u8: 2
      of 0xE0'u8 .. 0xEF'u8: 3
      of 0xF0'u8 .. 0xF4'u8: 4
      else: 1
    if i + n > str.len:
      break
    if prev >= 0 and
        (n != prevLen or str.toOpenArray(i, i + n - 1) != str.toOpenArray(prev, i - 1)):
      inc further
    prev = i
    prevLen = n
    i += n
  for _ in 0 ..< min(further, 2):
    result /= 4

func picksBetter(lead, other: string): bool =
  ## Whether to look for ``lead``, what an alternation's branches share,
  ## rather than for ``other``, which every match holds too: where it holds
  ## ``other``, or is [FoldGain] times rarer ([pickRate]) than an ``other`` of
  ## one byte.  Not over a longer one: a line is asked for one byte beside
  ## ``lead`` (``Regex.lineByte``), and one with that byte but not the whole of
  ## ``other`` would be searched (``(?:gets|geta).*\)\)``).  Nor over a byte
  ## past ASCII, which source code hardly holds: [pickRate] calls it common
  ## for want of knowing.
  if other in lead:
    return true
  if other.len != 1 or uint8(other[0]) >= 0x80:
    return false
  pickRate(lead) * FoldGain < pickRate(other)

proc requiredLiteral(
    ast: Node,
    flags: RegexFlags,
    fc: FirstCharInfo,
    fcConsumed: bool,
    rb: RequiredByteInfo,
    leadAnchors: set[AnchorKind],
    semiEnd: bool,
    prefix: PrefixScan,
    lead: RequiredLiteral,
    setRefused: var bool,
): RequiredLiteral =
  ## What every match holds at or after the search start, for the search to
  ## test before it tries a position: the longest byte string, a caseless
  ## string where that is many times rarer ([FoldGain]), or else the byte set
  ## least likely to occur.  What the match consumes first is left
  ## out while ``fc`` scans for its first byte anyway (``fcConsumed``: the
  ## match consumes that byte, not only a look-ahead reads it), and so is the
  ## byte ``rb`` already tests.  What a look-ahead reads at the start stays
  ## ([reqWalk]).  Nothing is taken where ``\A``, ``\G``, ``\Z`` or a bounded
  ## ``\z`` (``semiEnd``: the scan jumps to the anchor) leaves few starts to
  ## try: reading the subject for it would cost more than the attempts it
  ## might save.  ``setRefused`` becomes true only where a byte set is given
  ## up as no rarer than the first-byte scan's, and the result is then empty;
  ## ``re()`` walks for a required run on that flag, so any other early
  ## return that gives up a set must set it too.
  if fc.kind == fcAnchorStart or akSearchBegin in leadAnchors or semiEnd:
    return
  var w = ReqWalk(
    atStart: true,
    skipStart: fcConsumed,
    skipByte:
      if rb.valid:
        int(rb.byte)
      else:
        -1,
    set: ReqSet(weight: -1),
  )
  w.reqWalk(ast, flags)
  w.flushRun()
  var foldTaken = false
  if w.foldStr.len > 0:
    if w.foldStr.len > MaxFoldNeedle:
      let at = rarestWindow(w.foldStr, w.foldStrMask)
      w.foldStr = w.foldStr[at ..< at + MaxFoldNeedle]
      w.foldStrMask = w.foldStrMask[at ..< at + MaxFoldNeedle]
    let fold = foldRate(w.foldStr, w.foldStrMask)
    let rate = startRate(fc, prefix, lead)
    # Only where the scan for a start leaves many (``\s+todo``), and it is
    # many times rarer: a fold string the prefix scan finds next to every
    # start (``(?i)RESULT``'s ``ul``) is read a second time for nothing.
    # Nor over an exact string that is not many times likelier, which
    # ``memmem`` finds for less; one flushed where the fold run began
    # (``(?i)\s+--todo``'s ``--``) is.
    foldTaken =
      rate > FoldStartRate and fold * FoldGain < rate and
      (w.str.len == 0 or fold * FoldGain < exactRate(w.str))
  if foldTaken:
    result.kind = rlFoldString
    result.str = w.foldStr
    result.mask = w.foldStrMask
    (result.at, result.at2) = foldRareBytes(w.foldStr, w.foldStrMask)
  elif w.str.len > 0:
    result.kind = rlString
    result.str = w.str
    (result.at, result.at2) = rareBytes(w.str)
  elif w.set.weight >= 0:
    # A set no less likely than the first-byte scan's own only reads the
    # subject a second time.
    if fc.kind in {fcByte, fcByteSet} and w.set.weight >= hintWeight(fc):
      setRefused = true
      return
    if w.set.bs.card == 1:
      # A string of one, which the search hands to ``memchr``.
      result.kind = rlString
      for b in w.set.bs:
        result.str = $char(b)
    else:
      result.kind = rlSet
      result.set = w.set.bs

type FoldRegion = object
  ## [foldRegionWalk]'s state: what every match consumes before its first
  ## caseless string, and the string, which [RequiredLiteral]'s
  ## ``rlFoldString`` spells.
  prefix: set[uint8]
  needle, mask: string
  open: bool ## The string may go on past the node read last.
  w: ReqWalk ## Only ``hist`` and ``histLen``, for [spelledAround].

proc needleByte(
    f: FoldRegion, cp: int32, flags: RegexFlags, next: openArray[Rune]
): tuple[ok: bool, b, m: char] =
  ## What a literal ``cp`` stands for in the string, as [reqRune] has it: its
  ## own byte, or under folding a letter's lower case with mask 0x20 where
  ## only its other case stands for it.
  if cp >= 0x80:
    return
  if not flags.foldsCase or FoldedLeadBytes[cp] == {uint8(cp)}:
    return (true, char(cp), '\0')
  if FoldedLeadBytes[cp] == CasePair[cp] or
      (PairOrSpelled[cp] and not f.w.spelledAround(cp, next)):
    return (true, char(uint8(cp) or 0x20), '\x20')

proc needleAdd(f: var FoldRegion, b, m: char): bool =
  ## Append a byte; false once the string is as long as [findFoldNeedle]
  ## takes, which ends it.
  if f.needle.len == MaxFoldNeedle:
    f.open = false
    return false
  f.needle.add b
  f.mask.add m
  true

proc needleRunes(f: var FoldRegion, runes: openArray[Rune], flags: RegexFlags): bool =
  ## Go on with ``runes``; false where the string ends inside them.
  for i in 0 ..< runes.len:
    let cp = int32(runes[i])
    let (ok, b, m) = f.needleByte(cp, flags, runes.toOpenArray(i + 1, runes.high))
    if not ok or not f.needleAdd(b, m):
      f.open = false
      return false
    f.w.histAdd cp
  true

proc needleExtend(f: var FoldRegion, node: Node, flags: RegexFlags): bool =
  ## Go on with ``node``, which the match consumes right after the string:
  ## false where the string ends inside it.
  if node == nil:
    f.open = false
    return false
  case node.kind
  of nkLiteral:
    f.needleRunes([node.rune], flags)
  of nkEscapedLiteral:
    f.needleRunes([node.escapedRune], flags)
  of nkString:
    f.needleRunes(node.runes, flags)
  of nkAnchor, nkLookaround, nkCalloutMax, nkCalloutCount, nkCalloutCmp:
    true # zero-width: the bytes go on
  of nkConcat:
    for child in node.children.view:
      if not f.needleExtend(child, flags):
        return false
    true
  of nkGroup:
    f.needleExtend(node.groupBody, flags)
  of nkCapture:
    f.needleExtend(node.captureBody, flags)
  of nkNamedCapture:
    f.needleExtend(node.namedCaptureBody, flags)
  of nkAtomicGroup:
    f.needleExtend(node.atomicBody, flags)
  of nkFlagGroup:
    if node.flagBody == nil:
      f.open = false
      return false
    f.needleExtend(node.flagBody, flags + node.flagsOn - node.flagsOff)
  of nkCharClass:
    let pair = casePairOf(reqClassBytes(node, flags))
    if pair < 0 or not f.needleAdd(char(pair), '\x20'):
      f.open = false
      return false
    f.w.histLen = 0
    true
  else:
    f.open = false
    false

proc foldRegionWalk(f: var FoldRegion, node: Node, flags: RegexFlags): RegionStep =
  ## [regionWalk] for a string rather than a byte: collect into ``prefix``
  ## what the match consumes before the first literal that stands for one or
  ## two bytes of its own ([needleByte]), and from there the string.  The
  ## letters before it go into ``prefix`` as [regionWalk] takes them;
  ## ``hist`` follows [reqWalk]'s, which [spelledAround] reads.
  if node == nil:
    return rsRefuse
  var folded = false
  case node.kind
  of nkAnchor, nkLookaround, nkCalloutMax, nkCalloutCount, nkCalloutCmp:
    rsNone # zero-width; a look-ahead's string is not the match's
  of nkLiteral, nkEscapedLiteral, nkString:
    let runes =
      case node.kind
      of nkLiteral:
        @[node.rune]
      of nkEscapedLiteral:
        @[node.escapedRune]
      else:
        node.runes
    for i in 0 ..< runes.len:
      let cp = int32(runes[i])
      let (ok, b, m) = f.needleByte(cp, flags, runes.toOpenArray(i + 1, runes.high))
      if ok:
        f.open = true
        discard f.needleAdd(b, m)
        f.w.histAdd cp
        discard f.needleRunes(runes.toOpenArray(i + 1, runes.high), flags)
        return rsFound
      if not addRune(f.prefix, cp, flags):
        return rsRefuse
      f.w.histAdd cp
    rsNone
  of nkCharClass, nkCharType:
    if node.kind == nkCharClass:
      let pair = casePairOf(reqClassBytes(node, flags))
      if pair >= 0:
        f.open = true
        discard f.needleAdd(char(pair), '\x20')
        f.w.histLen = 0
        return rsFound
    var a: AcceptSet
    if not regionAccept(node, flags, a):
      return rsRefuse
    addAccept(f.prefix, a)
    f.w.histLen = 0
    rsNone
  of nkFlagGroup:
    if node.flagBody == nil:
      rsRefuse # flags for the rest of the concatenation ([consumable])
    else:
      f.foldRegionWalk(node.flagBody, flags + node.flagsOn - node.flagsOff)
  of nkConcat:
    for i, child in node.children.view:
      case f.foldRegionWalk(child, flags)
      of rsFound:
        var j = i + 1
        while f.open and j < node.children.len:
          discard f.needleExtend(node.children[j], flags)
          inc j
        return rsFound
      of rsRefuse:
        return rsRefuse
      of rsNone:
        discard
    rsNone
  of nkGroup:
    f.foldRegionWalk(node.groupBody, flags)
  of nkCapture:
    f.foldRegionWalk(node.captureBody, flags)
  of nkNamedCapture:
    f.foldRegionWalk(node.namedCaptureBody, flags)
  of nkAtomicGroup:
    f.foldRegionWalk(node.atomicBody, flags)
  of nkQuantifier:
    if node.quantMax != 0 and node.quantMin >= 1:
      # Mandatory: a string inside begins in the first iteration, and goes
      # on past it only where there is no other.
      let step = f.foldRegionWalk(node.quantBody, flags)
      if step == rsFound:
        f.open = f.open and node.quantMax == 1
      if step != rsNone:
        return step
    if not consumable(node.quantBody, flags, f.prefix, folded):
      return rsRefuse
    f.w.histLen = 0
    rsNone
  of nkAlternation:
    # Never the source; all of it is walk-back.
    if not consumable(node, flags, f.prefix, folded):
      return rsRefuse
    f.w.histLen = 0
    rsNone
  else:
    rsRefuse

proc foldRegion(
    ast: Node,
    flags: RegexFlags,
    rb: RequiredByteInfo,
    lit: RequiredLiteral,
    fc: FirstCharInfo,
    scan: PrefixScan,
    lead: RequiredLiteral,
    literalScan: bool,
    prefix: var set[uint8],
): RequiredLiteral =
  ## [Regex.regionFold]: the caseless string every match begins with past
  ## what ``prefix`` holds, where there is no required byte to start a region
  ## from and the search looks for a caseless string anyway (``lit``), and it
  ## is as rare against the scan's rate ([startRate] of ``fc``, ``scan`` and
  ## ``lead``) as [requiredLiteral] asks of that one.  ``rlNone`` otherwise.
  ##
  ## Also the string (``nn`` of ``\w+nn\b``, ``nnerr`` of ``\w+nn[eE]rr``)
  ## where there is a required byte but the match may consume it before
  ## (``rb.prefix`` holds it): the region then stops at every ``n``, and no
  ## chain ([regionChainOf]) rules any out, so every word with one was tried.
  ## Not under ``literalScan`` (``(?=\w+n)nn[eE]r\d+foo``, the run in a
  ## look-ahead): the search has no region there.
  let overlap =
    rb.valid and rb.regionOk and rb.byte in rb.prefix and
    lit.kind in {rlString, rlFoldString} and not literalScan
  if not overlap and (rb.valid or lit.kind != rlFoldString) or hasSubexpCall(ast):
    return
  var f = FoldRegion(w: ReqWalk(set: ReqSet(weight: -1)))
  if f.foldRegionWalk(ast, flags) != rsFound:
    return
  var bare = false # compared byte for byte, without the mask
  if overlap:
    # Only a string that begins with the byte, so that it stands no more often
    # than the byte does: ``er`` of ``\w+[eE][rR][\w$]*\$=`` would take the
    # place of a rare ``$``.
    var n = 0
    while n < f.needle.len and f.mask[n] == '\0':
      inc n
    if n == 0 or uint8(f.needle[0]) != rb.byte:
      return
    # Not cut at the first letter of either case, even where ``lit`` is an
    # exact string further on: ``stream`` of ``\w+st(?i:ream)\d+identifier``
    # reads 4 MB of code 19 times faster than ``st``, and costs 30 us more
    # where the exact start is rare itself (``__`` of ``\w+__[iI]nit``).
    bare = n == f.needle.len
  if f.needle.len < 2:
    return
  if foldRate(f.needle, f.mask) * FoldGain >= startRate(fc, scan, lead):
    return
  prefix = f.prefix
  if overlap:
    # ``dist_scan`` still walks back from the byte over the same set.
    prefix = prefix + rb.prefix
    if AllAsciiBytes <= prefix:
      # ``[\s\S]{0,100}Result``: the walk back stops nowhere and skips nothing.
      # Not by [weightShare]: ``[\w\s]`` weighs more than ``[ -~]``, and
      # ``\w+\s+the`` reads prose and code 1.8-7 times faster from the string.
      # A text of little else than the prefix's bytes is about 2.5 times
      # slower for it.  A set a few bytes short of all is kept for the same
      # reason: ``[^,]+nn!`` pays that where no ``,`` stands, but reads a text
      # with one on every line 200 times faster.
      return
  result.kind = rlFoldString
  result.str = f.needle
  if not bare:
    # Without a mask it is looked for as any other string ([findRegionFold]),
    # over wider blocks.
    result.mask = f.mask
  (result.at, result.at2) = foldRareBytes(f.needle, f.mask)

proc lineLiteral(ast: Node, flags: RegexFlags): RequiredLiteral =
  ## Under ``rfLineMode``: what every match holds in its line, for
  ## ``line_mode``'s pass over the whole subject that picks the lines worth
  ## searching.  [requiredLiteral]'s walk, but nothing is left out: not what
  ## the match begins with, nor the byte ``requiredByte`` tests, which the scan
  ## inside a line looks for again but cannot skip the lines between with.
  ## Nor is anything given up for ``\A`` or ``\Z``, which hold at every line's
  ## start and end.
  var w = ReqWalk(atStart: true, skipByte: -1, set: ReqSet(weight: -1), noFold: true)
  w.reqWalk(ast, flags)
  w.flushRun()
  if w.str.len > 0:
    result.kind = rlString
    result.str = w.str
    (result.at, result.at2) = rareBytes(w.str)
  elif w.set.weight >= 0:
    if w.set.bs.card == 1:
      result.kind = rlString
      for b in w.set.bs:
        result.str = $char(b)
    else:
      result.kind = rlSet
      result.set = w.set.bs

func hasHigh(bs: set[uint8]): bool {.inline.} =
  ## Whether ``bs`` holds a byte past ASCII, by its last two words.
  when cpuEndian == littleEndian:
    let words = cast[array[4, uint64]](bs)
    (words[2] or words[3]) != 0
  else:
    bs * HighBytes != {}

type MatchPrefix = object
  ## The bytes a node's matches begin with, a set for each of the first
  ## ``len``.  ``whole`` when every match consumes exactly those, so what
  ## follows the node goes on from them.  ``early`` as [PrefixScan] has it:
  ## a set may then hold bytes past ASCII and the prefix go on after it,
  ## for the matches whose byte there is ASCII.
  len: int
  whole: bool
  early: bool
  sets: array[MaxPrefixLen, set[uint8]]
  bits: uint8
    ## [ways] in [WaysBit], and the low [MaxPrefixLen] bits [unfolded]'s.
    ## One field for both: a field of its own made gcc call
    ## ``MatchPrefix``'s copy in [runWalk] rather than inline it, and line
    ## mode compile the grammar patterns with 1.2% more instructions.
  alts: seq[array[MaxPrefixLen, set[uint8]]]
    ## ``sets`` way by way; their union by position is ``sets``.  For a
    ## prefix (kept under ``ways``), each way is the bytes of the matches one
    ## way through the alternations.  For a run of [runWalk] (kept under
    ## ``RunWalk.ways``, with ``ways`` false), each is one branch's run,
    ## which may begin anywhere in the branch.  Empty for a single way,
    ## ``sets`` itself, so a pattern without an alternation allocates nothing.

const MaxPrefixAlts = 64
  ## Ways an alternation may leave before they are kept as their union.

const WaysBit = 0x80'u8 ## [MatchPrefix.bits]'s bit for [ways].

static:
  # [unfolded]'s bits lie below [WaysBit].
  doAssert MaxPrefixLen < 8

template ways(p: MatchPrefix): bool =
  ## Whether [addPrefix] keeps ``alts``, for [shuffleLayOut].
  (p.bits and WaysBit) != 0

template unfolded(p: MatchPrefix): uint8 =
  ## Bit ``k`` where some byte past ASCII at ``k``, in some way, may lead a
  ## character no ASCII one stands for under ``(?i)`` ([addRune]): a
  ## class's, a literal's compared byte for byte.  Where it is clear, the
  ## ASCII bytes there tell which character's folds they are
  ## ([FoldFollows]).  Set where such bytes are put, and never cleared: a
  ## position put again keeps it, which only loses what is known.  A
  ## position's, not a way's: one branch's class there takes the
  ## continuation bytes from every branch's folds there, so
  ## ``(?i)(?:k|(?-i:℀))ind`` leaves every byte after ``k``'s ``\xE2`` too.
  p.bits and not WaysBit

template markUnfolded(p: var MatchPrefix, k: int) =
  p.bits = p.bits or uint8(1 shl k)

proc merge(
    all: var MatchPrefix, unfolded: uint8, sets: array[MaxPrefixLen, set[uint8]]
) {.inline.} =
  ## A branch's ``sets`` joined to ``all``'s, up to ``all.len``, after its
  ## ways are.  Where no ways are kept, a position whose sets differ may
  ## hold two characters' folds, which its ASCII bytes do not tell apart
  ## (both ``k`` and ``s`` fold to a character led by ``\xF0``), so it is
  ## [MatchPrefix.unfolded].
  var u = all.bits or unfolded
  if all.alts.len == 0:
    for k in 0 ..< all.len:
      if all.sets[k] != sets[k]:
        u = u or uint8(1 shl k)
  for k in 0 ..< all.len:
    all.sets[k] = all.sets[k] + sets[k]
  all.bits = u

func branched(p: MatchPrefix): bool =
  ## Whether [addPrefix], begun with ``ways``, went through an alternation of
  ## two branches or more: its ways are in ``alts``, or past [MaxPrefixAlts]
  ## their union is one and ``ways`` is off.  [matchPrefix] weighs such a
  ## prefix's buckets as an alternation's.  A field for it instead made gcc
  ## call ``MatchPrefix``'s copy rather than inline it: compiling the grammar
  ## patterns plain and in line mode took 0.29% more instructions.
  p.alts.len > 1 or not p.ways

template ended(a: array[MaxPrefixLen, set[uint8]]): bool =
  ## Whether way ``a`` ended before the prefix did ([addFoldClass]): every
  ## byte at each position after its own.
  a[MaxPrefixLen - 1] == AllBytes

const LeadBytes = {0xC0'u8 .. 0xFF'u8} ## The bytes that begin a character past ASCII.

func limit(p: MatchPrefix): int =
  ## The positions ``p`` may take: [MaxPrefixLen] where one of the first
  ## [MaxSetPrefixLen] holds bytes past ASCII alone, else those.  Only the
  ## bucket scan reads a fourth, and not a lead byte alone ([add],
  ## [addRune], [addFoldClass]): ``夏洛克`` would read its second character's
  ## lead byte, common in Chinese text, and the bucket scan took 5.5% longer
  ## over rebar's ``sherlock-zh``.  It took Russian text from a candidate
  ## every 60 bytes to one every 190 (``Шерлок|Джон``'s lead bytes lead
  ## every other character there), but ASCII words are told apart by three
  ## already: the fourth's table cost ``\b(proc|func|method|iterator)\b``
  ## 8.9% more instructions over the bench's code, and a fourth character
  ## took the grammars' long alternations past [MaxPrefixAlts] ways.
  if p.len < MaxSetPrefixLen:
    return MaxPrefixLen
  # Such a position is [MatchPrefix.unfolded]: tested first, so that the
  # sets of an ASCII prefix are not.
  if (p.unfolded and uint8((1 shl MaxSetPrefixLen) - 1)) == 0:
    return MaxSetPrefixLen
  for k in 0 ..< MaxSetPrefixLen:
    if p.sets[k] != {} and p.sets[k] <= HighBytes:
      return MaxPrefixLen
  MaxSetPrefixLen

proc put(p: var MatchPrefix, bs: set[uint8]) =
  ## ``bs`` at the next position, in every way too but one that holds every
  ## byte there already, as one that [ended] does, and so does the union
  ## then.  Read at the position itself, not as [ended]: a way longer than
  ## the alternation it was joined in keeps its bytes past the join's
  ## length, and every byte at its last would have kept the bytes it had
  ## here too (``(?i)(?:шx[\x00-\xFF]|ж)е`` would have kept ``x`` for ``е``).
  ## Every byte holds whatever comes.
  var all = bs
  for a in p.alts.mitems:
    if a[p.len] == AllBytes:
      all = AllBytes
    else:
      a[p.len] = bs
  if all != bs:
    p.markUnfolded(p.len)
  p.sets[p.len] = all
  inc p.len

proc add(p: var MatchPrefix, bs: set[uint8], goesOn: bool, folded = false) =
  ## One more character, which begins with a byte of ``bs``.  Only a byte
  ## below 0x80 is known to be all of its character, and ``goesOn`` says
  ## whether even that is.  ``folded``: its bytes past ASCII are an ASCII
  ## character's folds ([MatchPrefix.unfolded]).
  if bs == {} or p.len == MaxSetPrefixLen and bs <= LeadBytes:
    # A fourth position that only begins a character tells little ([limit]).
    p.whole = false
    return
  let high = bs.hasHigh
  if high and not folded:
    p.markUnfolded(p.len)
  p.put(bs)
  if p.len >= p.limit or not goesOn or not p.early and high:
    p.whole = false

proc join(all: var MatchPrefix, b: MatchPrefix, first: bool) {.inline.} =
  ## One more way ``b`` of an alternation into ``all``, the ways so far, for
  ## [addPrefix]; ``first`` where ``b`` is the first, which ``all`` becomes.
  if first:
    all = b
    return
  var dropped = not all.ways ## Whether ``b`` joins a union of no ways.
  if all.ways:
    # Before the union below: the first branch's sets are its way.
    if all.alts.len == 0:
      all.alts = @[all.sets]
    if all.alts.len + max(b.alts.len, 1) > MaxPrefixAlts:
      for a in all.alts:
        if a.ended:
          all.whole = false
      all.bits = all.bits and not WaysBit
      all.alts = @[]
      dropped = true
    elif b.alts.len == 0:
      all.alts.add b.sets
    else:
      all.alts.add b.alts
  if dropped:
    # A way that [ended] is not told from the others in the union, which
    # then cannot go on: ``b``'s too where earlier branches dropped the ways
    # (``(?i)(?:00|…|64|ш)5`` would have put ``5`` where an overlong ``ш``
    # has its last byte).
    for a in b.alts:
      if a.ended:
        all.whole = false
    if b.alts.len == 0 and b.sets.ended:
      all.whole = false
  all.whole = all.whole and b.whole and all.len == b.len
  all.len = min(all.len, b.len)
  all.merge(b.unfolded, b.sets)

proc addFoldClass(p: var MatchPrefix, r: Rune) =
  ## A ``(?i)`` character past ASCII that [foldsPlainly]: an alternation of
  ## the ways the subject may spell the characters sharing its fold, each as
  ## [decodeAt] reads it.  Every byte that leads one ([readLeadBytes]), then
  ## for each continuation byte the four whose payload bits are the same
  ## (``ш`` takes ``\xD1`` and ``[\x08\x48\x88\xC8]``).  The ways are cut
  ## to the shortest: an overlong form (``\xE0`` for ``ш``) is longer than
  ## the character's own, so what follows is not known after it.
  ##
  ## Where ways are kept and room is left, the prefix goes on after the
  ## shortest spellings, and a longer one's way [ended]: every byte follows
  ## it.  ``(?i)Шерлок`` is ``[\xD0][\x28…][\xD0…][\x35…]`` and the like,
  ## where by ``ш`` alone the Russian text left five starts in six of the
  ## ones a case-sensitive prefix of four leaves.  The character after one
  ## that went on so is one way, the union of its spellings, after every way
  ## that did not end: a way for each would leave too many to keep.
  var n = 4 ## The shortest spelling's length.
  for v in caseFoldVariants(r):
    let cp = int32(v)
    n = min(
      n,
      if cp < 0x800:
        2
      elif cp < 0x10000:
        3
      else:
        4,
    )
  if p.len >= MaxSetPrefixLen:
    # Its lead byte would be the fourth position ([limit]).
    p.whole = false
    return
  let keep = min(n, p.limit - p.len)
  var after = false ## Whether ``p`` went on past an earlier such character.
  for a in p.alts:
    if a.ended:
      after = true
      break
  if after:
    # The shortest spellings' bytes after every way that goes on, and the
    # longer ones' lead bytes after a copy of it that then ends: they lead
    # an overlong form, which would widen the shortest ones' sets.
    var u: array[MaxPrefixLen, set[uint8]]
    var longLeads: set[uint8]
    for v in caseFoldVariants(r):
      let cp = int32(v)
      for lead in readLeadBytes(cp):
        let len = encLen(lead)
        if len > n:
          longLeads.incl lead
          continue
        u[0].incl lead
        for j in 1 ..< keep:
          let bits = uint8((cp shr (6 * (len - 1 - j))) and 0x3F)
          u[j] = u[j] + {bits, bits or 0x40, bits or 0x80, bits or 0xC0}
    var live: seq[array[MaxPrefixLen, set[uint8]]]
      ## The ways that go on, as they are before the character.
    for a in p.alts:
      if not a.ended:
        live.add a
    let copies = longLeads != {} and p.alts.len + live.len <= MaxPrefixAlts
    if longLeads != {} and not copies:
      for j in 0 ..< keep:
        if j == 0:
          u[0] = u[0] + longLeads
        else:
          u[j] = AllBytes
    let at = p.len
    for j in 0 ..< keep:
      p.markUnfolded(p.len)
      p.put(u[j])
    if copies:
      # After [put]: a copy holds the lead bytes at ``at``, not every byte,
      # and would take the shortest spellings' bytes there.
      for a in live.mitems:
        a[at] = longLeads
        for k in at + 1 ..< MaxPrefixLen:
          a[k] = AllBytes
        p.alts.add a
      p.sets[at] = p.sets[at] + longLeads
      for k in at + 1 ..< p.len:
        p.sets[k] = AllBytes
    # Some spelling is longer than the shortest: an overlong one is.
    p.whole = false
    return
  let goesOn = p.ways and p.len + n < MaxPrefixLen
    ## Whether the shortest spellings' ways go on past the character.
  var all: MatchPrefix
  var first = true
  var seen: seq[(uint8, array[3, uint8])]
    ## The ways taken, by lead byte and payload bits: ``ш``'s and ``Ш``'s
    ## ``\xF0`` forms share their first two bytes' sets, and a way taken
    ## twice would count twice towards [MaxPrefixAlts].  Only the bytes the
    ## prefix keeps: after ``(?i)xz`` a way keeps its lead byte alone, and
    ## ``ш``'s and ``Ш``'s ``\xE0`` forms are one way.
  for v in caseFoldVariants(r):
    let cp = int32(v)
    for lead in readLeadBytes(cp):
      let len = encLen(lead)
      let shown = if keep > 0: lead else: 0'u8
      var key = (shown, [0'u8, 0, 0])
      for j in 1 ..< keep:
        key[1][j - 1] = uint8((cp shr (6 * (len - 1 - j))) and 0x3F)
      if key in seen:
        continue
      seen.add key
      var b = p
      for j in 0 ..< n:
        if b.len >= b.limit:
          break
        b.markUnfolded(b.len)
        if j == 0:
          b.put({lead})
        else:
          let bits = uint8((cp shr (6 * (len - 1 - j))) and 0x3F)
          b.put({bits, bits or 0x40, bits or 0x80, bits or 0xC0})
      if goesOn and len > n:
        for k in b.len ..< MaxPrefixLen:
          b.sets[k] = AllBytes
          for a in b.alts.mitems:
            a[k] = AllBytes
      all.join(b, first)
      first = false
  all.whole = goesOn and all.whole and all.ways
  p = all

proc addRune(p: var MatchPrefix, cp: int32, flags: RegexFlags) =
  ## A literal character.
  if not flags.foldsCase:
    # Compared byte for byte, a non-ASCII character too.
    var buf: array[4, char]
    if cp >= 0x80 and p.len == MaxSetPrefixLen:
      # Its lead byte alone would be the fourth position ([limit]).
      p.whole = false
      return
    for i in 0 ..< utf8Encode(cp, buf):
      if p.len < p.limit:
        if cp >= 0x80:
          p.markUnfolded(p.len)
        p.put({uint8(buf[i])})
    if p.len >= p.limit:
      p.whole = false
  elif cp >= 0x80:
    if foldsAboveAscii(flags) and foldsPlainly(Rune(cp)):
      p.addFoldClass(Rune(cp))
    else:
      p.whole = false
  else:
    # No run of ASCII characters stands for one ASCII character.
    p.add(FoldedLeadBytes[cp], true, folded = true)

proc addPrefix(p: var MatchPrefix, node: Node, flags: RegexFlags) =
  ## Append what ``node`` consumes first to ``p``, which is ``whole``.
  if node == nil:
    p.whole = false
    return
  case node.kind
  of nkLiteral:
    p.addRune(int32(node.rune), flags)
  of nkEscapedLiteral:
    p.addRune(int32(node.escapedRune), flags)
  of nkString:
    for i in 0 ..< node.runes.len:
      p.addRune(int32(node.runes[i]), flags)
      if not p.whole:
        break
  of nkCharClass:
    # ``(?i)[ß]`` takes "ss", an ASCII byte and not all of it.
    let bs = leafLeadBytes(node, flags)
    p.add(bs, not flags.foldsCase or bs * {0x80'u8 .. 0xFF'u8} == {})
  of nkCharType:
    # ``\R`` takes "\r\n", and ``\X`` a cluster.
    p.add(
      leafLeadBytes(node, flags), node.charType notin {ctNewlineSeq, ctGraphemeCluster}
    )
  of nkConcat:
    var cur = flags
    for child in node.children.view:
      if child.kind == nkFlagGroup and child.flagBody == nil:
        cur = cur + child.flagsOn - child.flagsOff
        continue
      p.addPrefix(child, cur)
      if not p.whole:
        break
  of nkCapture:
    p.addPrefix(node.captureBody, flags)
  of nkNamedCapture:
    p.addPrefix(node.namedCaptureBody, flags)
  of nkGroup:
    p.addPrefix(node.groupBody, flags)
  of nkAtomicGroup:
    p.addPrefix(node.atomicBody, flags)
  of nkFlagGroup:
    if node.flagBody != nil:
      p.addPrefix(node.flagBody, flags + node.flagsOn - node.flagsOff)
    else:
      p.whole = false
  of nkQuantifier:
    for _ in 1 .. node.quantMin:
      let before = p.len
      p.addPrefix(node.quantBody, flags)
      if not p.whole or p.len == before:
        break
    if node.quantMax != node.quantMin:
      p.whole = false
  of nkAlternation:
    if node.alternatives.len == 0:
      p.whole = false
      return
    var all: MatchPrefix
    for i, alt in node.alternatives.view:
      var b = p
      b.addPrefix(alt, flags)
      all.join(b, i == 0)
      if all.len == p.len and not all.whole:
        # No branch can make it longer again.
        break
    p = all
  of nkAnchor, nkLookaround, nkCalloutMax, nkCalloutCount, nkCalloutCmp:
    discard # Zero-width: the match goes on from where it stands.
  else:
    p.whole = false

proc secondByteRows(node: Node, flags: RegexFlags) =
  ## Fill ``node.altMask.second`` from each branch's [MatchPrefix] read with
  ## ``early``: its second set holds what follows a first byte below 0x80
  ## (``PrefixScan.early``), and a branch whose prefix is shorter takes every
  ## byte.
  ## Where neither rows tell a branch from another, the alternation keeps
  ## no mask, nor hints: [annotateTree] kept them for this walk alone.
  let mask = node.altMask
  let words = mask.words
  var crowded = false
  for r in 0 .. 255:
    # Two bits or more in the row, without a population count (a libgcc
    # call here).
    var seen = false
    for w in 0 ..< words:
      let x = mask.bits[r * words + w]
      if x != 0:
        if seen or (x and (x - 1)) != 0:
          crowded = true
          break
        seen = true
    if crowded:
      break
  if not crowded:
    # The first byte already names one branch at most: the second rules out
    # nothing more worth its prefixes.
    return
  var rows = newSeq[uint64](256 * words)
  var every = newSeq[uint64](words)
  var tells = false
  for i, alt in node.alternatives.view:
    var p = MatchPrefix(whole: true, early: true)
    p.addPrefix(alt, flags)
    let w = i shr 6
    let bit = 1'u64 shl (i and 63)
    if p.len >= 2 and p.sets[1] != AllBytes:
      tells = true
      for b in setBytes(p.sets[1]):
        rows[b * words + w] = rows[b * words + w] or bit
    else:
      every[w] = every[w] or bit
  if tells:
    fillRows(rows, 256, words, every)
    mask.second = rows
  elif not mask.tellsApart:
    node.altMask = nil
    node.altFirst = @[]

proc clearSecondRows(node: Node) =
  ## Drop every second-byte row: an isolated flag group's flags reach past
  ## the scopes [annotateTree] read them under.  ``parseConcat`` rewrites
  ## every such group into a scoped one, so no pattern spells this today.
  if node == nil:
    return
  if node.kind == nkAlternation and node.altMask != nil:
    node.altMask.second = @[]
  for child in node.childNodes:
    clearSecondRows(child)

const
  PrefixGain = 4
    ## How many times fewer starts than the first byte alone the prefix is
    ## to leave, by weight.
  PrefixMinWeight = 4
    ## A set no heavier than this ([setWeight]) is rare enough by itself for
    ## a set prefix: line mode took ``日本|中国`` (2) 85 ms over the GREP
    ## corpus by its set and 163 by the prefix.  A bucket prefix may still be
    ## laid out over it ([matchPrefix]).

const CommonLeads = {
  uint8('0') .. uint8('9'),
  uint8('A') .. uint8('Z'),
  uint8('a') .. uint8('z'),
  uint8('\t'),
  uint8(' '),
  uint8('"'),
  uint8('#'),
  uint8('\''),
  uint8('(') .. uint8('/'),
  uint8(':') .. uint8('>'),
  uint8('[') .. uint8(']'),
  uint8('_') .. uint8('`'),
  uint8('{') .. uint8('}'),
}
  ## The bytes past one in a thousand of the GREP corpus's
  ## (notes/GREP_WORKLOAD.md §3.17), which ``ByteWeight`` does not tell from
  ## the rarer ones: a match's one lead byte among them is looked for by a
  ## bucket prefix where one serves, the rest by ``memchr``.  ``%``
  ## (0.012%) took plain ``%[*/ox]%`` from 18.8M instructions to 39.1M by
  ## buckets, ``?`` (0.051%) ``\?[a-z][0-9]`` from 43.1M to 62.7M; ``;``
  ## (0.19%) ``;[a-z][0-9]`` went from 129.3M to 56.6M.
  ## ``\n`` and ``\r`` are past it too but left out: no match in line mode
  ## begins with one, and they would take a bucket slot only for plain
  ## patterns led by a line break.

proc prefixRate(p: MatchPrefix | PrefixScan, len = MaxPrefixLen): float =
  ## The share of positions ``p``'s first ``len`` sets, at most, are expected
  ## to leave.  A set the prefix has
  ## already counts for nothing: what is in it comes in runs (``[A-Z]{3}``).
  ## A wider one counts in full: to count it for nothing too took
  ## ``[0-9][0-9a-f]{3}`` from 250 ms to 897 over the GREP corpus, and
  ## ``[A-Z][A-Z_]+_[A-Z]`` from 84 to 76.  So does one whose first is cut to
  ## ``fc.bytes``: without its second set ``(?i)ss|zz`` took 4.0 ms over 2 MB
  ## of words and 0.6 with it.
  result = 1.0
  for k in countdown(min(p.len, len) - 1, 0):
    let bs = p.sets[k]
    if k == 0 or bs notin p.sets.toOpenArray(0, k - 1):
      if p.early:
        result =
          result * weightShare(bs * {0'u8 .. 0x7F'u8}) +
          weightShare(bs * {0x80'u8 .. 0xFF'u8})
      else:
        result = result * weightShare(bs)

proc scanRate(p: PrefixScan): float =
  ## The share of positions the scan leaves by ``p``: by its buckets where it
  ## has them, which the union of its sets ([prefixRate]) overstates.
  if p.shuffle != 0:
    p.rate
  else:
    prefixRate(p)

proc prefixServes(p: MatchPrefix | PrefixScan, share: float, len = MaxPrefixLen): bool =
  ## Whether ``p``'s first ``len`` sets leave few enough positions next to
  ## one that leaves ``share`` of them.
  let rate = prefixRate(p, len)
  rate * PrefixGain <= share and rate * PrefixRarity <= 1.0

proc layOut(p: MatchPrefix, share: float): PrefixScan =
  ## ``p`` laid out for the scan, or nil where what leaves ``share`` of the
  ## positions serves as well.  Weighed before anything is laid out: most
  ## patterns end here.  Cutting it short, as below, only leaves more.
  ## The set scan reads [MaxSetPrefixLen] sets at most.
  let n = min(p.len, MaxSetPrefixLen)
  if n < 2 or not prefixServes(p, share, n):
    return nil
  result = PrefixScan(len: n, early: p.early)
  for k in 0 ..< n:
    result.sets[k] = p.sets[k]
  for k in 0 ..< n:
    result.scans[k] = initByteSetScan(p.sets[k])
    if result.scans[k].runs == 0:
      # Too many runs for the block test.
      if k < 2:
        return nil
      result.len = k
      if not prefixServes(result, share):
        return nil
      break

func isSingleByte(bs: set[uint8]): bool =
  ## Whether ``bs`` has one member, without ``card``'s library call.
  let words = cast[array[4, uint64]](bs)
  var seen = false
  for w in words:
    if w != 0:
      if seen or (w and (w - 1)) != 0:
        return false
      seen = true
  seen

func leastByte(bs: set[uint8]): int =
  ## The least member of ``bs``, or 256 for none, without walking its bytes.
  when cpuEndian == littleEndian:
    let words = cast[array[4, uint64]](bs)
    for i, w in words:
      if w != 0:
        return i * 64 + countTrailingZeroBits(w)
  else:
    for x in bs:
      return int(x)
  256

proc nibbleShare(bs: set[uint8]): float =
  ## [weightShare] of what the bucket scan takes for ``bs``: each byte whose
  ## nibbles both come from bytes of it.
  let (lo, hi) = nibbleMasks(bs)
  var w = 0
  var h = hi
  while h != 0:
    let hb = countTrailingZeroBits(h)
    h = h and (h - 1)
    var l = lo
    while l != 0:
      w += ByteWeight[uint8((hb shl 4) or countTrailingZeroBits(l))]
      l = l and (l - 1)
  w.float / TotalWeight.float

func isOneLetter(bs: set[uint8]): bool =
  ## Whether ``bs`` is one byte, or an ASCII letter in both cases: what
  ## ``(?i)`` leaves of one, the bytes past ASCII cut off.
  if isSingleByte(bs):
    return true
  let lo = leastByte(bs)
  lo in ord('A') .. ord('Z') and bs == {uint8(lo), uint8(lo + 0x20)}

proc bucketRate(sets: openArray[set[uint8]]): float =
  ## [prefixRate] of one bucket, as the bucket scan reads it.  A repeated
  ## letter counts again (``foo``, ``(?i)foo``), a repeated class does not.
  result = 1.0
  for k in countdown(sets.len - 1, 0):
    if k == 0 or sets[k] notin sets.toOpenArray(0, k - 1) or isOneLetter(sets[k]):
      result = result * nibbleShare(sets[k])

const MaxBuckets = 8 ## The bucket scan's, a bit of a byte each.

const OneWaySlack = 3.0
  ## How many times the positions a set scan leaves one way's buckets may
  ## leave and still be read instead: their nibbles take more bytes than the
  ## sets hold (``[0-9a-f]`` takes the backtick and ``g``-``i``, 1.32x; the
  ## way past ASCII after ``(?i)li`` takes nine lead bytes for ``İ``'s four,
  ## 2.17x), and they still read faster.  Over the GREP corpus, line mode /
  ## plain: ``[0-9][0-9a-f]{3}`` 652 / 465 ms by its sets, 638 / 411 by
  ## buckets; ``(?i)result`` (1.43x) 226 / 201, 107 / 79; ``(?i)warning``
  ## (1.82x) 84 / 79, 48 / 43; ``(?i)license`` (2.17x) 192 / 176, 62 / 55.
  ## An alternation takes a tie only: ``(?i)todo|fixme`` (1.88x) took 52 ms
  ## in line mode by the runs of its branches, and 245 by buckets, which then
  ## picked its lines ([prefixPicksLines], [lineRun]).  (Its lead bytes past
  ## ASCII now take a bucket each, which wins without the slack; [lineRun]
  ## keeps its branches' runs over such a prefix.)  So does one past
  ## [MaxPrefixAlts] ways, where they are one ([branched]):
  ## ``[0-9](?:9[0-9]|a0|…|f9)`` (70 ways) took 142 / 99 ms by buckets and
  ## 102 / 86 by sets, its matches many.

proc foldedAt(p: MatchPrefix, k: int, bs: set[uint8]): int =
  ## The ASCII character whose folds are ``bs``'s bytes past ASCII, a way's
  ## set at ``k``, or -1 where that is not known: ``bs``'s ASCII bytes are
  ## one character's and its folds' ([FoldedLeadBytes]).  A class's bytes
  ## past ASCII may lead other characters (``(?i)[k\u2100]``), and set
  ## [MatchPrefix.unfolded].
  if (p.unfolded and uint8(1 shl k)) != 0:
    return -1
  let ascii = bs * {0'u8 .. 0x7F'u8}
  var c = leastByte(ascii)
  if c > 0x7F:
    return -1
  if c in ord('A') .. ord('Z'):
    c += ord('a') - ord('A')
  let all = FoldedLeadBytes[c]
  if ascii <= all and bs * HighBytes <= all: c else: -1

proc follow(
    h: var array[MaxPrefixLen, set[uint8]], k: int, leads: set[uint8], c, len: int
) =
  ## Under ``early``, what follows ``leads`` at ``k`` in ``h``: the
  ## continuation bytes of the folds of ``c`` ([FoldFollows]) where it is
  ## known, else every byte.
  for j in k + 1 ..< len:
    h[j] =
      if c < 0:
        AllBytes
      else:
        {}
  if c < 0:
    return
  for f in FoldFollows[c]:
    if f.lead in leads:
      for j in k + 1 ..< len:
        h[j] = h[j] + f.next[j - k - 1]

proc addWays(
    p: MatchPrefix,
    w: int,
    follows: bool,
    ways: var seq[array[MaxPrefixLen, set[uint8]]],
    highAt: var array[MaxBuckets, (int, int, int)],
    highs: var int,
    followed: var bool,
) =
  ## [shuffleLayOut]'s ways for ``p``'s way ``w``: its bytes past ASCII,
  ## position by position, a way each, then its ASCII bytes.  ``follows``:
  ## whether a way past ASCII is followed by its folds' continuation bytes
  ## where they are known ([follow]); ``followed`` is set where some were.
  template offer(t: array[MaxPrefixLen, set[uint8]]) =
    # Past a few, alike ways are found next to each other once sorted.
    if p.alts.len > MaxBuckets or t notin ways:
      ways.add t

  let ended = p.alts.len > 0 and p.alts[w].ended
    ## Whether way ``w`` [ended]: every byte after its end is no way's.
  var t: array[MaxPrefixLen, set[uint8]]
  for k in 0 ..< p.len:
    t[k] =
      if p.alts.len == 0:
        p.sets[k]
      else:
        p.alts[w][k]
  for k in 0 ..< p.len:
    let high = t[k] * HighBytes
    if high != {} and (p.early or high != t[k]) and not (ended and t[k] == AllBytes):
      var h = t
      h[k] = high
      let c =
        if follows:
          p.foldedAt(k, t[k])
        else:
          -1
      followed = followed or c >= 0
      if p.early:
        h.follow(k, high, c, p.len)
      let at = ways.len
      offer(h)
      if ways.len > at and at < MaxBuckets:
        # By where, the earliest first: it rules out the most.
        var j = highs
        while j > 0 and highAt[j - 1][0] > k:
          highAt[j] = highAt[j - 1]
          dec j
        highAt[j] = (k, at, c)
        inc highs
      t[k] = t[k] - HighBytes
      if t[k] == {}:
        return
  offer(t)

proc shareEnded(
    ways: seq[array[MaxPrefixLen, set[uint8]]],
    len: int,
    buckets: var array[MaxBuckets, array[MaxPrefixLen, set[uint8]]],
    n: var int,
): bool =
  ## [shuffleLayOut]'s buckets for more ways than fit, where some ways
  ## [ended] before ``len``: those that end at one position share a bucket,
  ## and the rest share what is left as neighbours do.  Such a way is led by
  ## an overlong form ([addFoldClass]), rare in any text, but every byte
  ## after it would widen a bucket it shared with one that goes on, and one
  ## that ends at another position: ``(?i)Шерлок|Джон`` took a bucket of
  ## ``[\xD0\xD1\xE0\xF0]`` then any two bytes.  False where none ended.
  var live: seq[array[MaxPrefixLen, set[uint8]]]
  var groups: array[MaxPrefixLen, seq[array[MaxPrefixLen, set[uint8]]]]
  var g = 0 ## Positions some way ends at.
  for t in ways:
    var e = -1
    for k in 1 ..< len:
      if t[k] == AllBytes:
        e = k
        break
    if e < 0:
      live.add t
    else:
      if groups[e].len == 0:
        inc g
      groups[e].add t
  if g == 0 or live.len == 0:
    return false
  let lb = max(1, min(live.len, MaxBuckets - g))
  # Neighbours by their first bytes, as [shuffleLayOut] sorted them, or by
  # their last: the ways one branch's first character leaves differ there
  # alone, and ``(?i)Шерлок|Джон|Ирен`` put ``Дж`` with ``Ир`` by the first.
  # The order whose buckets leave fewer.
  var byLast = live
  byLast.sort do(x, y: array[MaxPrefixLen, set[uint8]]) -> int:
    for k in countdown(len - 1, 0):
      result = cmp(leastByte(x[k]), leastByte(y[k]))
      if result != 0:
        return
  var rates: array[2, float]
  var tries: array[2, array[MaxBuckets, array[MaxPrefixLen, set[uint8]]]]
  for o in 0 .. 1:
    for i in 0 ..< live.len:
      let b = i * lb div live.len
      for k in 0 ..< len:
        tries[o][b][k] = tries[o][b][k] + (if o == 0: live[i][k] else: byLast[i][k])
    for b in 0 ..< lb:
      rates[o] += bucketRate(tries[o][b].toOpenArray(0, len - 1))
  let o = if rates[1] < rates[0]: 1 else: 0
  for b in 0 ..< lb:
    buckets[b] = tries[o][b]
  var b = lb
  for e in 1 ..< len:
    if groups[e].len > 0:
      let at = min(b, MaxBuckets - 1)
      for t in groups[e]:
        for k in 0 ..< len:
          buckets[at][k] = buckets[at][k] + t[k]
      inc b
  n = min(b, MaxBuckets)
  true

proc shuffleLayOut(p: MatchPrefix, share: float, width: uint8, cap: float): PrefixScan =
  ## ``p`` laid out for the bucket scan, a branch of its alternations to a
  ## bucket (and a way's bytes past ASCII a bucket each where buckets are to
  ## spare), or nil where that leaves no fewer positions than ``share``
  ## asks, or more than ``cap`` of them: what it is weighed against.  Both
  ## are weighed before anything is laid out.  Past [MaxBuckets] ways,
  ## neighbours once sorted share one: ``grault|garply`` begin alike.
  ##
  ## Also nil where a position holds no byte, or where the first holds every
  ## run [leadSetScan] could send the block loop by: from 0x00 to 0xFF.
  ##
  ## A way's bytes past ASCII, next to ASCII ones, are a way of their own,
  ## whose nibbles then stay apart from the letters': ``(?i)result``'s third
  ## set ``[Ss\xC3\xC5\xE0-\xE1\xEF-\xF0]`` is ``[Ss]`` and the lead bytes.
  ## Under ``early`` one also ends what is known of its way, so every byte
  ## follows it: ``(?i)bar`` is ``[Bb][Aa][Rr]`` and ``[Bb][\xE1\xF0]..``
  ## (``ẚ`` folds to ``aʾ``).  Where the bytes are an ASCII character's
  ## folds, their continuation bytes follow instead ([follow]): ``(?i)kind``
  ## is ``[\xE2][\x04D\x84\xC4][*j\xAA\xEA]`` for ``K``, where every byte
  ## after ``\xE2`` left more than ``[Kk]`` and the prefix was not laid out
  ## (line mode, 299 ms over the GREP corpus, 67 with it).  Without
  ## ``early`` the way keeps the sets after its own, as every match consumes
  ## a byte of each there: one way's set past ASCII is its last, but a union
  ## of branches whose characters differ in width ([lineRun]) holds both
  ## kinds anywhere.
  for k in 0 ..< p.len:
    if p.sets[k] == {}:
      return nil
  if 0'u8 in p.sets[0] and 0xFF'u8 in p.sets[0] and initByteSetScan(p.sets[0]).runs == 0:
    return nil
  var ways = newSeqOfCap[array[MaxPrefixLen, set[uint8]]](max(p.alts.len, 1))
  var highAt: array[MaxBuckets, (int, int, int)]
    ## The ways past ASCII a bucket each could take: where, which way, and
    ## the ASCII character whose folds they are ([foldedAt]), or -1.
  var highs = 0
  var used = false
  template build(on: bool) =
    ways.setLen 0
    highs = 0
    used = false
    for w in 0 ..< max(p.alts.len, 1):
      p.addWays(w, on, ways, highAt, highs, used)

  # A way past ASCII is followed by its folds' continuation bytes ([follow]),
  # but not where that leaves more ways than buckets and every byte after
  # the lead would not: the ways that differ only there would share buckets
  # with others.  ``(?i)todo|fixme|hack|xxx`` took 108 ms over the GREP
  # corpus by eight ways and 130 by eleven, ``fixme``'s ``f`` then sharing a
  # bucket with ``d`` and ``o`` after it.  Where neither fits, the
  # continuation bytes leave fewer: line mode took
  # ``(?i)final|abstract|public|private|protected|static`` 3,315 ms without
  # them (no prefix) and 570 with them.
  build(p.early)
  if used and ways.len > MaxBuckets:
    var kept = move ways
    let keptAt = highAt
    let keptHighs = highs
    build(false)
    if ways.len > MaxBuckets:
      ways = move kept
      highAt = keptAt
      highs = keptHighs
      used = true
  if ways.len < MaxBuckets:
    # Buckets to spare: a way's bytes past ASCII each to a bucket of its own,
    # the earliest first, whose nibbles then take no byte besides it.
    # ``(?i)select``'s ``[\xC5\xE0\xF0]`` (``ſ`` and the overlong ``s``)
    # takes six bytes by its nibbles, which outweighs ``[Ss]``.  A way whose
    # nibbles take its bytes alone already keeps its bucket, so that the
    # buckets go to a split that gains.
    var covered = false
    for (k, i, c) in highAt.toOpenArray(0, highs - 1):
      var high: array[MaxBuckets, uint8] ## The way's bytes, up to [MaxBuckets].
      var n = 0
      when cpuEndian == littleEndian:
        # The bytes past ASCII are the last two words.
        let words = cast[array[4, uint64]](ways[i][k])
        for wi in 2 .. 3:
          var bits = words[wi]
          while bits != 0 and n < MaxBuckets:
            high[n] = uint8(wi * 64 + countTrailingZeroBits(bits))
            bits = bits and (bits - 1)
            inc n
          if bits != 0:
            n = MaxBuckets + 1 # More than fit.
      else:
        for x in ways[i][k]:
          if n < MaxBuckets:
            high[n] = x
          inc n
      if n < 2 or n > MaxBuckets:
        continue
      let (lo, hi) = nibbleMasks(ways[i][k])
      if countSetBits(lo) * countSetBits(hi) == n:
        continue # Its nibbles take its bytes alone already.
      # A byte another split already gave a way of its own is not one again:
      # ``(?i)s`` in two branches at one position.
      let h = ways[i]
      var fresh = 0
      for j in 0 ..< n:
        var one = h
        one[k] = {high[j]}
        if p.early:
          one.follow(k, {high[j]}, c, p.len)
        if one notin ways:
          high[fresh] = high[j]
          inc fresh
      if ways.len + fresh - 1 > MaxBuckets:
        continue
      if fresh == 0:
        # Every byte has its way: a copy, dropped below.  Its continuation
        # bytes are its byte's, as the copy's.
        ways[i][k] = {high[0]}
        if p.early:
          ways[i].follow(k, {high[0]}, c, p.len)
        covered = true
      for j in 0 ..< fresh:
        var one = h
        one[k] = {high[j]}
        if p.early:
          one.follow(k, {high[j]}, c, p.len)
        if j == 0:
          ways[i] = one
        else:
          ways.add one
    if covered:
      var kept = newSeqOfCap[array[MaxPrefixLen, set[uint8]]](ways.len)
      for t in ways:
        if t notin kept:
          kept.add t
      ways = move kept
  if ways.len > MaxBuckets:
    # By the least byte at each position, the first the most significant;
    # then by the whole sets, so that equal ways end up side by side.
    var keyed = newSeqOfCap[(int, int)](ways.len)
    for i, t in ways:
      var key = 0
      for k in 0 ..< MaxPrefixLen:
        key = key * 512 + leastByte(t[k])
      keyed.add (key, i)
    keyed.sort do(x, y: (int, int)) -> int:
      result = cmp(x[0], y[0])
      if result == 0:
        let a = cast[array[MaxPrefixLen * 4, uint64]](ways[x[1]])
        let b = cast[array[MaxPrefixLen * 4, uint64]](ways[y[1]])
        for j in 0 ..< a.len:
          if a[j] != b[j]:
            return cmp(a[j], b[j])
    var sorted = newSeqOfCap[array[MaxPrefixLen, set[uint8]]](ways.len)
    for (_, i) in keyed:
      if sorted.len == 0 or sorted[^1] != ways[i]:
        sorted.add ways[i]
    ways = move sorted
  var n = min(ways.len, MaxBuckets)
  var buckets: array[MaxBuckets, array[MaxPrefixLen, set[uint8]]]
  var ended = false ## Whether some way [ended], which [shareEnded] reads.
  for a in p.alts:
    if a.ended:
      ended = true
      break
  if ways.len <= MaxBuckets or not ended or not shareEnded(ways, p.len, buckets, n):
    for i, t in ways:
      let b = i * n div ways.len
      for k in 0 ..< p.len:
        buckets[b][k] = buckets[b][k] + t[k]
  var rate = 0.0
  for b in 0 ..< n:
    rate += bucketRate(buckets[b].toOpenArray(0, p.len - 1))
  if rate * PrefixGain > share or rate * PrefixRarity > 1.0 or rate > cap:
    return nil
  result = PrefixScan(
    len: p.len,
    early: p.early,
    sets: p.sets,
    shuffle: width + (if p.len > MaxSetPrefixLen: FourBit else: 0'u8),
    rate: rate,
  )
  for k in 0 ..< p.len:
    result.scans[k] = initByteSetScan(p.sets[k])
  for b in 0 ..< n:
    result.addBucket(b, buckets[b].toOpenArray(0, p.len - 1))

proc matchPrefix(
    ast: Node, flags: RegexFlags, fc: FirstCharInfo, prefixBranched: var bool
): PrefixScan =
  ## The scan's [PrefixScan], or nil where the first byte serves as well.
  ## Without ``early`` first: a case-sensitive ``日本`` is read on past its
  ## lead byte, which is common where there is any such text.  Then with it,
  ## by buckets, where that leaves fewer: ``(?i)picker`` stops at ``i``
  ## without it (``İ`` folds to ``i̇``), and took 137 ms over the GREP corpus
  ## by its two sets, 170 by three sets with ``early`` (a letter's fold leads
  ## being many runs) and 49 by three positions in buckets.
  ##
  ## The bucket scan tests every position at once, where the set scan tests
  ## the rest wherever the first holds, so it takes a tie, and one way takes
  ## it up to [OneWaySlack] times what the sets leave, the buckets laid out
  ## with ``early`` or without it.  ``(?i)error``, a tie, took 212 / 184 ms
  ## (line mode / plain) by its sets and 106 / 73 by buckets.  Buckets with
  ## ``early`` are to leave fewer than buckets without it.
  ##
  ## ``fc.bytes`` is what the prefix is weighed against, and cuts its first
  ## set: it leaves out what a look-ahead or a fold rules out, which the walk
  ## does not see.
  ##
  ## ``prefixBranched`` is set where the prefix is laid out by buckets from
  ## an alternation ([branched]), for [lineRun].
  when BlockScan:
    let width = shuffleWidth()
    if fc.kind != fcByteSet or width == 0 and setWeight(fc.bytes) <= PrefixMinWeight:
      return nil
    let share = weightShare(fc.bytes)
    var high = false
    var plainFull = false ## Whether the prefix without ``early`` is full ([limit]).
    for early in [false, true]:
      if early and (not high or result != nil and (width == 0 or plainFull)):
        # ``early`` changes nothing where every set is ASCII, and reads no
        # further than a prefix that is whole without it.
        return
      var p = MatchPrefix(
        whole: true, early: early, bits: (if width != 0: WaysBit else: 0'u8)
      )
      p.addPrefix(ast, flags)
      if not early:
        plainFull = p.len >= p.limit
        for k in 0 ..< p.len:
          high = high or p.sets[k] * HighBytes != {}
      if p.len > 0:
        # Both hold every byte a match begins with.
        p.sets[0] = p.sets[0] * fc.bytes
        for a in p.alts.mitems:
          a[0] = a[0] * fc.bytes
      # The set scan loses to what it would replace on a light first set,
      # the bucket scan does not.  With ``early``, only where nothing served
      # without it.
      if result == nil and setWeight(fc.bytes) > PrefixMinWeight:
        result = layOut(p, share)
      if p.len >= 2 and width != 0:
        let cap =
          if result == nil:
            Inf
          elif result.shuffle == 0:
            prefixRate(result) * (if p.branched: 1.0 else: OneWaySlack)
          else:
            result.rate
        let s = shuffleLayOut(p, share, width, cap)
        if s != nil and (result == nil or result.shuffle == 0 or s.rate < result.rate):
          result = s
          prefixBranched = p.branched

proc leadSkipAll(
    node: Node,
    flags: RegexFlags,
    prefix: var set[uint8],
    folded: var bool,
    repeats: var int,
): bool =
  ## Whether ``node`` is wholly leading repeats of what [consumable] states
  ## and zero-width anchors (``(\s*)``, ``(?:^\s+)``), their bytes in
  ## ``prefix``, the repeats counted in ``repeats``.
  case node.kind
  of nkQuantifier:
    if node.quantMax == 0 or not consumable(node.quantBody, flags, prefix, folded):
      return false
    inc repeats
    true
  of nkAnchor:
    true
  of nkFlagGroup:
    # One without a body sets the flags for the rest of its concatenation.
    node.flagBody != nil and
      leadSkipAll(
        node.flagBody, flags + node.flagsOn - node.flagsOff, prefix, folded, repeats
      )
  of nkGroup:
    leadSkipAll(node.groupBody, flags, prefix, folded, repeats)
  of nkCapture:
    leadSkipAll(node.captureBody, flags, prefix, folded, repeats)
  of nkNamedCapture:
    leadSkipAll(node.namedCaptureBody, flags, prefix, folded, repeats)
  of nkConcat:
    for child in node.children.view:
      if not leadSkipAll(child, flags, prefix, folded, repeats):
        return false
    true
  else:
    false

proc skipsEmpty(node: Node): bool =
  ## Whether ``node`` is wholly repeats of no required iteration and
  ## zero-width anchors (``(\s*)``, ``()``, ``(\b)``): a rest [leadSkipTail]
  ## looks past for one that must consume.
  case node.kind
  of nkQuantifier:
    node.quantMin == 0
  of nkAnchor:
    true
  of nkFlagGroup:
    node.flagBody == nil or skipsEmpty(node.flagBody)
  of nkGroup:
    skipsEmpty(node.groupBody)
  of nkCapture:
    skipsEmpty(node.captureBody)
  of nkNamedCapture:
    skipsEmpty(node.namedCaptureBody)
  of nkConcat:
    for child in node.children.view:
      if not skipsEmpty(child):
        return false
    true
  else:
    false

proc leadSkipTail(
    node: Node, flags: RegexFlags, prefix: var set[uint8], folded: var bool
): tuple[tail: Node, flags: RegexFlags] =
  ## The rest of the pattern past its leading repeats of what [consumable]
  ## states (``\s*``, ``\s+``) and the zero-width nodes among them, their
  ## bytes in ``prefix``; ``tail`` nil where there is no such repeat or no
  ## rest.  Through a flag group, a group or a capture around the whole
  ## concatenation, or one in it that every child before it skips; a group
  ## or capture that is wholly such repeats is skipped (``^(\s*)(?:proc|…)``).
  ## Where every child is skipped, the rest is the last repeat that takes an
  ## iteration (``(?:TODO|FIXME)+`` of ``\s*(?:TODO|FIXME)+``) or group that
  ## is not [skipsEmpty], the rest of that group where it has one
  ## (``(\s*(?:foo|bar)+)x?``).
  const Groups = {nkFlagGroup, nkGroup, nkCapture, nkNamedCapture}
  case node.kind
  of nkFlagGroup:
    if node.flagBody != nil:
      return leadSkipTail(
        node.flagBody, flags + node.flagsOn - node.flagsOff, prefix, folded
      )
  of nkGroup:
    return leadSkipTail(node.groupBody, flags, prefix, folded)
  of nkCapture:
    return leadSkipTail(node.captureBody, flags, prefix, folded)
  of nkNamedCapture:
    return leadSkipTail(node.namedCaptureBody, flags, prefix, folded)
  of nkConcat:
    # What the caller skipped before this concat: the loop below adds every
    # skipped child to ``prefix``, the branch where all are skipped starts over.
    let start = prefix
    var k = 0
    var repeats = 0
    while k < node.children.len:
      let child = node.children[k]
      if child.kind == nkQuantifier and child.quantMax != 0:
        if not consumable(child.quantBody, flags, prefix, folded):
          return
        inc repeats
      elif child.kind in Groups:
        var inner = prefix
        var innerFolded = folded
        var innerRepeats = repeats
        if leadSkipAll(child, flags, inner, innerFolded, innerRepeats):
          prefix = inner
          folded = innerFolded
          repeats = innerRepeats
        else:
          # Every match of the rest begins with this child's: its rest
          # begins one.
          inner = prefix
          innerFolded = folded
          let (t, tf) = leadSkipTail(child, flags, inner, innerFolded)
          if t != nil:
            prefix = inner
            folded = innerFolded
            return (t, tf)
          break
      elif child.kind != nkAnchor:
        break
      inc k
    if repeats == 0:
      return
    if k == node.children.len:
      # Every child skipped: the rest is the last one that must consume,
      # the bytes of those before it on top of ``start``.
      var j = node.children.high
      while j > 0:
        let c = node.children[j]
        if c.kind == nkQuantifier and c.quantMin >= 1 or
            c.kind in Groups and not skipsEmpty(c):
          break
        dec j
      var bytes = start
      var f = folded
      repeats = 0
      for i in 0 ..< j:
        discard leadSkipAll(node.children[i], flags, bytes, f, repeats)
      let c = node.children[j]
      if c.kind in Groups:
        # Its own leading repeats are skipped too: every match of the rest
        # begins with a match of the group's rest.
        var inner = bytes
        var innerFolded = f
        let (t, tf) = leadSkipTail(c, flags, inner, innerFolded)
        if t != nil:
          prefix = inner
          folded = innerFolded
          return (t, tf)
      if repeats == 0:
        return
      prefix = bytes
      folded = f
      k = j
    let rest =
      if k == node.children.len - 1:
        node.children[k]
      else:
        Node(kind: nkConcat, children: node.children[k ..^ 1])
    return (rest, flags)
  else:
    discard

proc leadSkipRegion(
    ast: Node,
    flags: RegexFlags,
    rb: RequiredByteInfo,
    fold: RequiredLiteral,
    fc: FirstCharInfo,
    scan: PrefixScan,
    lead: RequiredLiteral,
    ahead, calls: bool,
    cache: FirstCharCache,
    prefix: var set[uint8],
): PrefixScan =
  ## The prefix scan of what a pattern's leading repeats are followed by
  ## (``(Empty|False|…)`` of ``\s*\b(Empty|False|…)\b``), where the region
  ## has nothing else to start from (no required byte, no fold string), and
  ## it leaves [FoldGain] times fewer positions than the search's own scan
  ## ([startRate]).  The repeats' bytes go in ``prefix``: a match begins
  ## where the walk back over them from an occurrence stops, or later.  nil
  ## otherwise.  ``calls``: the parser saw a ``\g<…>`` (``p.sawCall``), which
  ## refuses as under [foldRegion], read from the parser because
  ## [hasSubexpCall]'s walk cost every pattern's compile; ``cache`` is
  ## [annotateTree]'s.  (notes/GREP_WORKLOAD.md §3.26)
  if rb.valid or fold.kind != rlNone:
    return
  let rate = startRate(fc, scan, lead)
  if rate <= FoldStartRate or calls:
    # The scan leaves few starts already: as [foldRegion]'s gate, and the
    # walks below cost every pattern's compile.
    return
  # ``folded`` is [consumable]'s and goes unread: ``re`` drops a region read
  # under a fold flag where its byte is commoner than the prefix, and this
  # region already starts from a prefix scan.
  var folded = false
  var bytes: set[uint8]
  let (tail, tailFlags) = leadSkipTail(ast, flags, bytes, folded)
  if tail == nil:
    return
  let tfc =
    if ahead:
      extractSearchFirstChar(tail, tailFlags)
    else:
      # A concat may be the one [leadSkipTail] built, freed on return: the
      # cache is keyed by node address, so it must not hold it.
      extractFirstChar(tail, tailFlags, if tail.kind == nkConcat: nil else: cache)
  if tfc.kind != fcByteSet:
    return
  var branched = false
  let s = matchPrefix(tail, tailFlags, tfc, branched)
  if s == nil or scanRate(s) * FoldGain >= rate:
    return
  prefix = bytes
  s

type SetRegion = object
  ## [setRegionWalk]'s state.  ``want``: the required set
  ## ([requiredLiteral]'s ``rlSet``); ``prefix``: what every match may
  ## consume before the source leaf, which consumes a byte of ``source``;
  ## ``pair``: the one byte every match consumes right before it, or ``{}``
  ## where there is none; ``seen``: nodes read into ``prefix`` so far, for
  ## whether the source is the first a node consumes.
  want, prefix, source, pair: set[uint8]
  pairOpen, folded: bool
  seen: int

proc sourceLeaf(
    node: Node, flags: RegexFlags, want: set[uint8], s: var set[uint8]
): bool =
  ## Whether ``node`` is a class or type that consumes one ASCII byte of
  ## ``want``, its accept set in ``s``.  A character past ASCII refuses: the
  ## scan reads one byte for it.
  if node.kind notin {nkCharClass, nkCharType}:
    return false
  var a: AcceptSet
  if not leafAccept(node, flags, a) or a.nonAscii != {} or a.ascii == {} or
      not (a.ascii <= want):
    return false
  s = a.ascii
  true

proc lastByte(node: Node, flags: RegexFlags): set[uint8] =
  ## The ASCII bytes of the one byte every match of ``node`` ends with, or
  ## ``{}``: a leaf, alone or under a repeat that must run, that consumes
  ## ASCII only.
  var leaf = node
  if node.kind == nkQuantifier:
    if node.quantMin < 1 or node.quantMax == 0:
      return
    leaf = node.quantBody
  if leaf == nil or
      leaf.kind notin {nkLiteral, nkEscapedLiteral, nkCharClass, nkCharType}:
    return
  var a: AcceptSet
  if leafAccept(leaf, flags, a) and a.nonAscii == {}:
    result = a.ascii

proc setRegionWalk(r: var SetRegion, node: Node, flags: RegexFlags): RegionStep =
  ## [regionWalk] for a set: collect into ``r.prefix`` what every match may
  ## consume before the first leaf on its mandatory path whose bytes lie in
  ## ``r.want`` ([sourceLeaf]), and the byte before it into ``r.pair``.
  if node == nil:
    return rsRefuse
  template walkBack(n: Node, f: RegexFlags): RegionStep =
    inc r.seen
    if consumable(n, f, r.prefix, r.folded): rsNone else: rsRefuse

  case node.kind
  of nkAnchor, nkLookaround, nkCalloutMax, nkCalloutCount, nkCalloutCmp:
    rsNone # zero-width
  of nkCharClass, nkCharType:
    var s: set[uint8]
    if sourceLeaf(node, flags, r.want, s):
      r.source = s
      r.pairOpen = true
      return rsFound
    walkBack(node, flags)
  of nkLiteral, nkEscapedLiteral, nkString, nkAlternation:
    walkBack(node, flags)
  of nkFlagGroup:
    if node.flagBody == nil:
      rsRefuse # flags for the rest of the concatenation ([consumable])
    else:
      r.setRegionWalk(node.flagBody, flags + node.flagsOn - node.flagsOff)
  of nkConcat:
    for i, child in node.children.view:
      let seen = r.seen
      case r.setRegionWalk(child, flags)
      of rsFound:
        if r.pairOpen:
          # The first thing this child consumes: the byte before it is the
          # last one of the child before, past zero-width ones.
          r.pairOpen = false
          if r.seen == seen:
            var j = i - 1
            while j >= 0 and
                node.children[j].kind in
                {nkAnchor, nkLookaround, nkCalloutMax, nkCalloutCount, nkCalloutCmp}
            :
              dec j
            if j >= 0:
              r.pair = lastByte(node.children[j], flags)
            else:
              # First in this concatenation too: the enclosing one decides.
              r.pairOpen = true
        return rsFound
      of rsRefuse:
        return rsRefuse
      of rsNone:
        discard
    rsNone
  of nkGroup:
    r.setRegionWalk(node.groupBody, flags)
  of nkCapture:
    r.setRegionWalk(node.captureBody, flags)
  of nkNamedCapture:
    r.setRegionWalk(node.namedCaptureBody, flags)
  of nkAtomicGroup:
    r.setRegionWalk(node.atomicBody, flags)
  of nkQuantifier:
    if node.quantMax == 0:
      rsNone
    elif node.quantMin >= 1:
      # Mandatory: a leaf inside is in the first iteration.
      let step = r.setRegionWalk(node.quantBody, flags)
      if step != rsNone:
        return step
      walkBack(node.quantBody, flags)
    else:
      walkBack(node.quantBody, flags)
  else:
    rsRefuse

proc setRegionScan(
    ast: Node,
    flags: RegexFlags,
    req: RequiredLiteral,
    fc: FirstCharInfo,
    scan: PrefixScan,
    lead: RequiredLiteral,
    calls: bool,
    prefix: var set[uint8],
): PrefixScan =
  ## The scan for the first leaf every match consumes a byte of the required
  ## set ``req`` from (``[0-9]`` of ``[a-z]+[0-9]+[a-z]+``), where the region
  ## has nothing else to start from: no required byte, no fold string, no
  ## [leadSkipRegion].  Where every match consumes one ASCII byte right before
  ## it (``[a-z]``), the scan looks for the two together.  What may come
  ## before goes in ``prefix``.  Only where it leaves [FoldGain] times fewer
  ## positions than the search's own scan ([startRate]); nil otherwise.
  ## ``calls``: the parser saw a ``\g<…>``, which refuses as under
  ## [leadSkipRegion].  The caller ([re]) has checked that ``req`` is an
  ## ``rlSet`` and the region has no required byte or fold string.
  ## (notes/GREP_WORKLOAD.md §3.30)
  if calls or flags.foldsCase or req.set * {0x80'u8 .. 0xFF'u8} != {}:
    # A set past ASCII is no [sourceLeaf]'s: ``\s``, ``\w``.
    return
  let rate = startRate(fc, scan, lead)
  if rate <= FoldStartRate or weightShare(req.set) * FoldGain >= rate:
    # Checked before the walk, which every pattern with a required set would
    # pay otherwise.
    return
  var r = SetRegion(want: req.set)
  if r.setRegionWalk(ast, flags) != rsFound or r.folded:
    return
  var p = PrefixScan(len: 1)
  p.sets[0] = r.source
  if r.pair != {} and r.pair != AllAsciiBytes and setWeight(r.source) > PrefixMinWeight:
    # A source no heavier than [PrefixMinWeight] is rare enough by itself:
    # over 30 MB, ``[a-z]+[~^]`` took 4.2 ms by the pair and 2.5 by ``[~^]``.
    p.len = 2
    p.sets[0] = r.pair
    p.sets[1] = r.source
  for k in 0 ..< p.len:
    p.scans[k] = initByteSetScan(p.sets[k])
  if p.scans[p.len - 1].runs == 0 or p.scans[0].runs == 0:
    if p.len == 1 or p.scans[1].runs == 0:
      return
    # The pair's first set is too wide for the block test: the source alone.
    p.len = 1
    p.sets[0] = r.source
    p.scans[0] = p.scans[1]
  if prefixRate(p) * FoldGain >= rate:
    return
  prefix = r.prefix
  p

proc prefixPicksLines(
    prefix: PrefixScan, lineLit: RequiredLiteral, flags: RegexFlags
): bool =
  ## Whether line mode looks for its lines by ``prefix`` before it looks for
  ## ``lineLit`` in them.  A set, or a string of one byte weighed as a set of
  ## one: ``(?i)todo1`` took 595 ms over the GREP corpus by its ``1`` and 47
  ## by its buckets, ``(?i)todo:`` 221 and 49.  A longer string is found by
  ## two of its bytes at once ([findPair]), or ``memchr`` and ``memmem``.
  if rfLineMode notin flags:
    return false
  when not defined(release):
    # The second position's set is laid out, so it lacks some byte, and
    # [lineLiteral] walks the node it comes from and takes it or a lighter one.
    doAssert lineLit.kind != rlNone
  if lineLit.kind == rlString:
    if lineLit.str.len != 1:
      return false
    return prefixPicksLines(
      prefix, RequiredLiteral(kind: rlSet, set: {uint8(lineLit.str[0])}), flags
    )
  if prefix.shuffle != 0:
    # The bucket scan reads as fast as the set's, and a light set
    # ([PrefixMinWeight]) does not beat it, an alternation's or one way's:
    # over the GREP corpus ``(?i)license.*X`` took 76 ms by its buckets and
    # 170 by ``X``, ``(?i)picker.*X`` 61 and 159, ``(?i)error.*Q`` 168 and
    # 206.
    return scanRate(prefix) < weightShare(lineLit.set)
  setWeight(lineLit.set) > PrefixMinWeight and
    scanRate(prefix) < weightShare(lineLit.set)

type RunWalk = object
  ## [lineRun]'s walk.  ``open`` holds the runs that the node that comes next
  ## goes on from, the longest first: at most two, as they are of one byte and
  ## of two, and [MaxPrefixLen] end one.
  early: bool
  ways: bool ## Whether an alternation's run keeps its branches' as ``alts``.
  plain: bool
    ## For [requiredRun], outside line mode: a match may hold ``\n``, so the
    ## sets keep it.
  high: bool ## Some run had a set that holds a byte past ASCII.
  openLen: int
  open: array[MaxPrefixLen - 1, MatchPrefix]
  best: MatchPrefix ## The rarest run, or none yet (``len`` 0).
  rate: float ## What ``best`` leaves.
  wayBest: MatchPrefix
    ## The rarest run of some ``alts``, by what the bucket scan would leave,
    ## or none yet.  Only a run its ways leave fewer positions of than its
    ## union does ([offer]).  Kept apart from ``best``: [shuffleLayOut] may
    ## refuse it, and ``best`` is then what is left.
  wayRate: float ## What ``wayBest`` leaves.

proc offer(w: var RunWalk, run: MatchPrefix) =
  ## ``run``, which goes on no further: a candidate for ``best``, and for
  ## ``wayBest`` when it keeps ``alts``.
  ##
  ## One of a single byte tells of ``high`` too: the ``s`` of ``(?i)\s+state``
  ## ends its run without ``early``.
  for k in 0 ..< run.len:
    w.high = w.high or run.sets[k] * {0x80'u8 .. 0xFF'u8} != {}
  if run.len < 2:
    return
  var p = run
  if not w.plain:
    for k in 0 ..< p.len:
      # No match holds one under ``rfLineMode``, and every line ends with one.
      p.sets[k].excl uint8('\n')
      for a in p.alts.mitems:
        a[k].excl uint8('\n')
  let rate = prefixRate(p)
  if w.best.len == 0 or rate < w.rate:
    w.best = p
    w.rate = rate
  if p.alts.len > 1:
    # What the bucket scan would leave, a way to a bucket: the union's sets
    # count the ways' bytes in every mix.
    var sum = 0.0
    for a in p.alts:
      sum += bucketRate(a.toOpenArray(0, p.len - 1))
    if sum < rate and (w.wayBest.len == 0 or sum < w.wayRate):
      w.wayBest = p
      w.wayRate = sum

proc close(w: var RunWalk) =
  ## What comes next does not follow what was read.
  for i in 0 ..< w.openLen:
    w.offer(w.open[i])
  w.openLen = 0

template advance(w: var RunWalk, p, body: untyped) =
  ## Take each open run, and one that begins here, on past what ``body``
  ## appends to ``p``.
  let n = w.openLen
  w.openLen = 0
  for i in 0 .. n:
    var p {.inject.} =
      if i < n:
        w.open[i]
      else:
        MatchPrefix(whole: true, early: w.early)
    body
    if p.whole and p.len > 0:
      w.open[w.openLen] = p
      inc w.openLen
    else:
      w.offer(p)

proc runWalk(w: var RunWalk, node: Node, flags: RegexFlags) =
  if node == nil:
    w.close()
    return
  case node.kind
  of nkLiteral, nkEscapedLiteral, nkCharClass, nkCharType:
    w.advance(p):
      p.addPrefix(node, flags)
  of nkAlternation:
    # A run that goes through it, or begins with it, reads every branch.
    w.advance(p):
      p.addPrefix(node, flags)
    # And what some branch holds is one of their runs, joined.  Each branch's
    # is a way too, for the bucket scan: ``(?i)todo|fixme`` holds ``odo`` or
    # ``xme``, and their union takes every ``ode`` and ``ome`` as well.
    var all: MatchPrefix
    for i, alt in node.alternatives.view:
      var b = RunWalk(early: w.early, ways: w.ways, plain: w.plain)
      b.runWalk(alt, flags)
      b.close()
      w.high = w.high or b.high
      if i == 0:
        all = b.best
      else:
        all.len = min(all.len, b.best.len)
        if i == 1 and w.ways and all.alts.len == 0 and all.len > 0:
          # The first branch is a way of its own, kept only now a second
          # one has a run: most alternations end up without one.
          all.alts = @[all.sets]
        if all.alts.len + max(b.best.alts.len, 1) > MaxPrefixAlts:
          all.alts = @[]
        elif all.alts.len > 0:
          if b.best.alts.len == 0:
            all.alts.add b.best.sets
          else:
            all.alts.add b.best.alts
        all.merge(b.best.unfolded, b.best.sets)
      if all.len == 0:
        break
    if all.alts.len < 2:
      all.alts = @[]
    w.offer(all)
  of nkString:
    # By index: a ``for`` over it would copy the seq.
    for i in 0 ..< node.runes.len:
      w.advance(p):
        p.addRune(int32(node.runes[i]), flags)
  of nkConcat:
    var cur = flags
    for child in node.children.view:
      if child.kind == nkFlagGroup and child.flagBody == nil:
        cur = cur + child.flagsOn - child.flagsOff
      else:
        w.runWalk(child, cur)
  of nkCapture:
    w.runWalk(node.captureBody, flags)
  of nkNamedCapture:
    w.runWalk(node.namedCaptureBody, flags)
  of nkGroup:
    w.runWalk(node.groupBody, flags)
  of nkAtomicGroup:
    w.runWalk(node.atomicBody, flags)
  of nkFlagGroup:
    if node.flagBody != nil:
      w.runWalk(node.flagBody, flags + node.flagsOn - node.flagsOff)
    else:
      w.close()
  of nkQuantifier:
    if node.quantMax == 0:
      return
    if node.quantMin == 0:
      w.close()
      return
    # The first iteration is mandatory and follows what was read.
    w.runWalk(node.quantBody, flags)
    w.close()
    # One that begins here and holds all of them goes on where their number
    # is fixed; one that was open ended with the first.
    w.advance(p):
      p.addPrefix(node, flags)
  of nkLookaround:
    # A look-ahead reads on from where the match stands, as [reqWalk] has it,
    # and the match goes on from before it.
    if node.lookKind == lkAhead:
      let openLen = w.openLen
      let open = w.open
      w.runWalk(node.lookBody, flags)
      w.close()
      w.openLen = openLen
      w.open = open
  of nkAnchor, nkCalloutMax, nkCalloutCount, nkCalloutCmp:
    discard # Zero-width: the run goes on past it.
  else:
    w.close()

proc lineRun(
    ast: Node,
    flags: RegexFlags,
    lineLit: RequiredLiteral,
    prefix: PrefixScan,
    prefixLines: bool,
    prefixBranched: bool,
): PrefixScan =
  ## Under ``rfLineMode``: two or three bytes every match holds one after
  ## another anywhere in its line, the rarest there are, as [matchPrefix] has
  ## them at its start; or nil where ``lineLit`` or the prefix picks lines as
  ## well.  Laid out by buckets, it holds a branch's run in each, and a
  ## matching line holds one of them: a hit is no start.  ``^\s*todo`` under
  ## ``(?i)`` has no prefix, and a third of the GREP corpus's lines hold a
  ## ``d``.  ``prefixBranched`` as [matchPrefix] sets it.
  when BlockScan:
    if lineLit.kind != rlSet or setWeight(lineLit.set) <= PrefixMinWeight:
      # [PrefixMinWeight] says why.
      return nil
    var share = weightShare(lineLit.set)
    if prefixLines:
      share = min(share, scanRate(prefix))
    for early in [false, true]:
      if early and prefixLines:
        # ``(?i)picker`` took 79 ms over the GREP corpus by its prefix of two
        # and 91 by a run with ``early``, which costs a test a position.
        return nil
      # The branches' runs, a way to a bucket ([offer]).  Over an
      # alternation's bucket prefix that picks the lines, which reads ways too
      # and finds the starts themselves, only runs of [MaxSetPrefixLen]:
      # ``(?i)todo|fixme|hack|xxx`` took 110 ms over the GREP corpus by its
      # prefix and 208 by runs, ``hack``'s cut to ``ck`` (``h`` and ``a`` fold
      # to ``ẖ`` and ``ẚ``), where ``(?i)todo|fixme`` took 52 by runs and 245
      # by the prefix, ``(?i)license|copyright`` 84 and 169,
      # ``(?i)select|insert|update|delete`` 182 and 319.  Their ``share`` is
      # the prefix's, so a run is to leave [PrefixGain] times fewer.  One
      # way's prefix keeps none from the walk.  The walk keeps the rarest
      # branch run only, so a shorter one that is rarer hides any of three
      # bytes: ``(?i)todo|fixme|hack|xxx`` would take ``odo``/``xme`` if
      # ``ck`` were not rarer.  Left out (GREP §3.19).
      let width = shuffleWidth()
      let overWays = prefixLines and prefix.shuffle != 0 and prefixBranched
      var w = RunWalk(early: early, ways: width != 0)
      w.runWalk(ast, flags)
      w.close()
      result = layOut(w.best, share)
      if w.wayBest.len > 0 and not (overWays and w.wayBest.len < MaxSetPrefixLen):
        let cap =
          if result == nil:
            Inf
          else:
            prefixRate(result)
        # A tie too, as [matchPrefix] takes it.
        let s = shuffleLayOut(w.wayBest, share, width, cap)
        if s != nil:
          result = s
      if width != 0 and w.best.len >= 2 and (result == nil or result.shuffle == 0):
        # One way, as [matchPrefix] takes it: a run, or the union of an
        # alternation's whose branches' buckets gave nothing.  Over a bucket
        # prefix that picks the lines too, what the buckets replace is then a
        # run by sets, not the prefix; over an alternation's, an
        # alternation's run comes here as its union where its branches' runs
        # are shorter than [MaxSetPrefixLen] or their buckets give nothing.
        # Over the GREP corpus, ``(?i)assert``, ``(?i)password`` and
        # ``(?i)license`` took 73, 50 and 55 ms by buckets, 160, 129 and 155
        # by sets and 72, 44 and 67 by the prefix alone.  Unions:
        # ``(?i)select|insert|update|delete`` 280 by buckets and 348 by sets,
        # ``(?i)using\s+(?:namespace|module)\s+\w+`` 95 and 158 (its branches'
        # buckets leave more than the union's sets; timed before its prefix
        # took a bucket a lead byte, which now picks its lines alone), and where there is no run
        # otherwise ``(?i:\s*\b(Empty|False|Nothing|Null|True)\b)`` 22.8 s
        # and 34.0.
        let cap =
          if result == nil:
            Inf
          else:
            prefixRate(result) * OneWaySlack
        # Its union: [shuffleLayOut] reads ``alts`` as the ways.  Nothing below
        # reads them.
        w.best.alts.setLen 0
        let s = shuffleLayOut(w.best, share, width, cap)
        if s != nil:
          result = s
      if result != nil or not w.high:
        # As for the prefix: the cheaper test where it serves.
        return

const RequiredRunMaxPattern = 1024
  ## Longest pattern [requiredRun] walks.  The walk reads every branch of
  ## every alternation, and a run of each: over the grammar patterns it took
  ## 37 ms, half of it one keyword alternation of 282 KB, where the patterns
  ## up to this long took 9 ms and 169 of the 178 runs.

const RequiredRunMinShare = 1e-6
  ## The scan for a start leaves fewer positions than this: no run beats it.
  ## Of the 1,678 grammar patterns once walked, none below it took a run
  ## (most of their scans read a string or a rare pair); not walking them
  ## saved 0.3% of the grammar patterns' compile instructions.

proc requiredRun(ast: Node, flags: RegexFlags, share: float): PrefixScan =
  ## Outside line mode, where nothing else is required (``requiredLit``
  ## none): two to four bytes every match holds one after another somewhere,
  ## the rarest there are, as [lineRun] finds them in a line, for the search
  ## to look for once before it tries a start ([Regex.requiredRun]); or nil
  ## where they leave no fewer positions than the scan for a start does
  ## (``share``, [startRate]).  An alternation's run is its branches' joined,
  ## a bucket each: ``('|")(?:ASIA|AKIA|AROA|AIDA)`` holds one of four, which
  ## every quote the first-byte scan stops at does not.
  ##
  ## Without ``early``: a run past ASCII walked a second time with it cost
  ## the grammar patterns' compile 22 million instructions more for five
  ## runs.
  when BlockScan:
    let width = shuffleWidth()
    var w = RunWalk(ways: width != 0, plain: true)
    w.runWalk(ast, flags)
    w.close()
    result = layOut(w.best, share)
    if w.wayBest.len > 0:
      let cap =
        if result == nil:
          Inf
        else:
          prefixRate(result)
      let s = shuffleLayOut(w.wayBest, share, width, cap)
      if s != nil:
        result = s
    if width != 0 and w.best.len >= 2 and (result == nil or result.shuffle == 0):
      # One way, as [lineRun] takes it.
      let cap =
        if result == nil:
          Inf
        else:
          prefixRate(result) * OneWaySlack
      w.best.alts.setLen 0
      let s = shuffleLayOut(w.best, share, width, cap)
      if s != nil:
        result = s

type
  TailState = enum
    tsOpen ## Nothing is known of where the walk stands.
    tsEnd ## The walk stands at the line's end.
    tsDone ## The line's last byte is consumed, one of ``bytes``.
    tsRefuse ## Some match ends elsewhere, or with a byte not known.

  TailWalk = object
    ## A walk over a pattern from its end to its start.  ``bytes`` is what the
    ## nodes passed may have consumed as the line's last byte.  A subject line
    ## mode searches is well-formed, so a character past ASCII ends with a
    ## byte of [HighBytes] and holds no ASCII byte.
    state: TailState
    bytes: set[uint8]

proc consume(w: var TailWalk, bs: set[uint8]) =
  ## One character that ends with a byte of ``bs``, ``{}`` where not known.
  if w.state == tsEnd and bs != {}:
    w.bytes = w.bytes + bs
    w.state = tsDone
  else:
    w.state = tsRefuse

proc tailRune(cp: int32, flags: RegexFlags): set[uint8] =
  ## What a character that stands for the literal ``cp`` ends with.
  if flags.foldsCase:
    # An expansion (``ss`` for ``ß``) ends with a character of its own.
    if cp < 0x80:
      FoldedLeadBytes[cp] + HighBytes
    else:
      {}
  elif cp in 0'i32 .. 0x7F'i32:
    {uint8(cp)}
  else:
    HighBytes

proc tailLeaf(node: Node, flags: RegexFlags): set[uint8] =
  ## What a character the class or type ``node`` matches ends with.  An ASCII
  ## lead byte is all of its character.
  result = leafLeadBytes(node, flags)
  if node.kind == nkCharType:
    if node.charType in {ctNewlineSeq, ctGraphemeCluster}:
      # More than one character, the last not among the leads.
      return {}
  elif flags.foldsCase and (node.negated or atomsReachNonAscii(node.atoms)):
    # ``(?i)[ß]`` takes "ss", which ends with a character of its own.  A member
    # below U+0080 has no such expansion.
    return {}
  if result * HighBytes != {}:
    result = result + HighBytes

proc tailWalk(w: var TailWalk, node: Node, flags: RegexFlags) =
  ## Walk ``w`` over ``node``, from where a match leaves it to where it
  ## enters it.
  if w.state in {tsDone, tsRefuse}:
    return
  if node == nil:
    w.state = tsRefuse
    return
  case node.kind
  of nkLiteral:
    w.consume(tailRune(int32(node.rune), flags))
  of nkEscapedLiteral:
    w.consume(tailRune(int32(node.escapedRune), flags))
  of nkString:
    if node.runes.len > 0:
      w.consume(tailRune(int32(node.runes[node.runes.len - 1]), flags))
  of nkCharClass, nkCharType:
    w.consume(tailLeaf(node, flags))
  of nkConcat:
    for i in countdown(node.children.len - 1, 0):
      w.tailWalk(node.children[i], flags)
      if w.state in {tsDone, tsRefuse}:
        break
  of nkCapture:
    w.tailWalk(node.captureBody, flags)
  of nkNamedCapture:
    w.tailWalk(node.namedCaptureBody, flags)
  of nkGroup:
    w.tailWalk(node.groupBody, flags)
  of nkAtomicGroup:
    w.tailWalk(node.atomicBody, flags)
  of nkFlagGroup:
    if node.flagBody != nil:
      w.tailWalk(node.flagBody, flags + node.flagsOn - node.flagsOff)
    else:
      # Isolated, which ``parseConcat`` leaves nowhere.  It would hold for what
      # follows it, which the walk has passed.
      w.state = tsRefuse
  of nkQuantifier:
    if node.quantMax == 0:
      return
    let before = w.state
    w.tailWalk(node.quantBody, flags)
    if node.quantMin == 0 and w.state != before:
      # No iteration may run: what stands before the repeat may then be last.
      w.state = if before == tsEnd and w.state == tsDone: tsEnd else: tsRefuse
  of nkAlternation:
    var states: set[TailState]
    let before = w
    for alt in node.alternatives.view:
      var b = before
      b.tailWalk(alt, flags)
      states.incl b.state
      w.bytes = w.bytes + b.bytes
      if b.state == tsRefuse:
        break
    w.state =
      if tsRefuse in states or (tsOpen in states and states != {tsOpen}):
        tsRefuse
      elif tsOpen in states:
        tsOpen
      elif states == {tsDone}:
        tsDone
      elif states == {}:
        tsRefuse
      else:
        tsEnd
  of nkAnchor:
    if node.anchor in {akLineEnd, akStringEnd, akStringEndOrNewline}:
      w.state = tsEnd
  of nkLookaround, nkCalloutMax, nkCalloutCount, nkCalloutCmp:
    discard # Zero-width.
  else:
    w.state = tsRefuse

proc lineTailSet(ast: Node, flags: RegexFlags): set[uint8] =
  ## Under ``rfLineMode``: the bytes a line must end with to hold a match, or
  ## ``{}`` where a match may end before the line does, may be empty, or takes
  ## every printable byte there (``.$``), so that the test would not pay.
  var w: TailWalk
  w.tailWalk(ast, flags)
  if w.state == tsDone and not ({0x20'u8 .. 0x7E'u8} <= w.bytes):
    w.bytes
  else:
    {}

proc tailRepeat(
    node: Node,
    flags: RegexFlags,
    dx: var int,
    leaf: var Node,
    leafFlags: var RegexFlags,
): bool =
  ## Whether ``node`` ends with an unbounded repeat of one character class or
  ## type, followed by nothing that consumes: ``leaf`` the class or type,
  ## ``leafFlags`` the flags it is read under, and ``dx`` the most bytes what
  ## stands before the repeat consumes.  Through flag groups (with a body),
  ## groups and captures that are the whole or last of a concatenation, and
  ## into the repeat's body the same way.  ``\s+$`` and ``foo(\s*)\b$``
  ## qualify; ``(?:a|\s)+$``, ``\s+(?:$|x)`` and ``.*\s+$`` (``dx``
  ## unbounded) do not.
  var n = node
  var f = flags
  dx = 0
  while true:
    if n == nil:
      return false
    case n.kind
    of nkFlagGroup:
      if n.flagBody == nil:
        return false
      f = f + n.flagsOn - n.flagsOff
      n = n.flagBody
    of nkGroup:
      n = n.groupBody
    of nkCapture:
      n = n.captureBody
    of nkNamedCapture:
      n = n.namedCaptureBody
    of nkConcat:
      var k = n.children.high
      while k >= 0 and consumesNothing(n.children[k]):
        dec k
      if k < 0:
        return false
      for i in 0 ..< k:
        let len = anchorDMax(n.children[i], f)
        if len < 0:
          return false
        dx += len
      n = n.children[k]
    of nkQuantifier:
      let (_, hi) = effectiveQuantBounds(n.quantMin, n.quantMax)
      if hi >= 0:
        return false
      var b = n.quantBody
      while b != nil and b.kind in {nkGroup, nkFlagGroup}:
        if b.kind == nkGroup:
          b = b.groupBody
        elif b.flagBody == nil:
          return false
        else:
          f = f + b.flagsOn - b.flagsOff
          b = b.flagBody
      if b == nil or b.kind notin {nkCharClass, nkCharType}:
        return false
      leaf = b
      leafFlags = f
      return true
    else:
      return false

proc lineEndFloor(ast: Node, flags: RegexFlags, dmax: int): LineEndFloor =
  ## Under ``rfLineMode``: the floor [LineEndFloor] states, where every match
  ## ends at the line's end ([endsAtLineEnd]).  Sound because a line's
  ## view holds no ``\n``: a start left of ``e - dx`` would consume more than
  ## ``dx`` bytes before the end, or under ``run`` before the run's head,
  ## past which only the tail repeat's characters stand.  Look-behinds and
  ## ``\b`` read left of a start but consume nothing.
  if rfLineMode notin flags or not endsAtLineEnd(ast):
    return
  var dx = 0
  var leaf: Node = nil
  var leafFlags: RegexFlags
  if tailRepeat(ast, flags, dx, leaf, leafFlags):
    var accept: set[uint8]
    # ``leafRunAccepts`` refuses a class under ``(?i)``, which may take a
    # character past ASCII by its fold (``(?i)[k]`` takes U+212A), and ``\X``
    # and ``\R``, which are not one character.
    if leafRunAccepts(leaf, leafFlags, accept):
      # ``{}`` is "not known", not "none".
      let leads = leafLeadBytes(leaf, leafFlags)
      let ascii = leads != {} and leads * {0x80'u8 .. 0xFF'u8} == {}
      # A character that takes every ASCII byte a view holds and may go past
      # ASCII (``.``, ``[^;]`` without ``;`` in the line) walks back over the
      # whole of an ASCII line to answer 0, or stops at its first byte past
      # ASCII to answer 0: no floor, rather than a walk that costs as much
      # as the scan it was to spare (``=.+$`` +93% Ir on long lines).
      if ascii or ({0'u8 .. 0x7F'u8} - {'\n'.uint8}) - accept != {}:
        let stop = ({0'u8 .. 0x7F'u8} - accept) + {0x80'u8 .. 0xFF'u8}
        let scan = new ByteSetScan
        scan[] = initByteSetScan(stop)
        return LineEndFloor(
          valid: true, dx: dx, run: true, runAscii: ascii, stopSet: stop, stopScan: scan
        )
      return
  if dmax >= 0:
    LineEndFloor(valid: true, dx: dmax)
  else:
    LineEndFloor()

type LeadBehindStep = enum
  lbsNone ## Zero-width; the walk may look past it.
  lbsFound
  lbsRefuse

proc behindLiteral(node: Node, lit: var string): bool =
  ## Whether a look-behind body is one case-sensitive ASCII literal, appended
  ## to ``lit``. ASCII only, so byte length equals its width behind the start;
  ## flag groups are refused since folding is not a byte comparison.
  if node == nil:
    return false
  case node.kind
  of nkLiteral:
    let cp = int32(node.rune)
    if cp >= 128:
      return false
    lit.add char(cp)
    true
  of nkEscapedLiteral:
    let cp = int32(node.escapedRune)
    if cp >= 128:
      return false
    lit.add char(cp)
    true
  of nkString:
    for r in node.runes:
      let cp = int32(r)
      if cp >= 128:
        return false
      lit.add char(cp)
    true
  of nkConcat:
    for child in node.children.view:
      if not behindLiteral(child, lit):
        return false
    true
  of nkGroup:
    behindLiteral(node.groupBody, lit)
  of nkCapture:
    behindLiteral(node.captureBody, lit)
  of nkNamedCapture:
    behindLiteral(node.namedCaptureBody, lit)
  of nkAtomicGroup:
    behindLiteral(node.atomicBody, lit)
  else:
    false

proc leadBehindWalk(node: Node, info: var LeadBehindInfo): LeadBehindStep =
  ## Leading ``(?<=lit)`` every match begins with. Stops at the first
  ## consuming node, past which the assertion no longer stands at the start.
  if node == nil:
    return lbsRefuse
  case node.kind
  of nkAnchor, nkCalloutMax, nkCalloutCount, nkCalloutCmp:
    lbsNone # zero-width
  of nkLookaround:
    # Other lookarounds are zero-width.
    if node.lookKind == lkBehind:
      var lit = ""
      if behindLiteral(node.lookBody, lit) and lit.len > 0:
        info = LeadBehindInfo(valid: true, byte: uint8(lit[0]), offset: lit.len)
        return lbsFound
    lbsNone
  of nkConcat:
    for child in node.children.view:
      case leadBehindWalk(child, info)
      of lbsFound:
        return lbsFound
      of lbsRefuse:
        return lbsRefuse
      of lbsNone:
        discard
    lbsNone
  of nkGroup:
    leadBehindWalk(node.groupBody, info)
  of nkCapture:
    leadBehindWalk(node.captureBody, info)
  of nkNamedCapture:
    leadBehindWalk(node.namedCaptureBody, info)
  of nkAtomicGroup:
    leadBehindWalk(node.atomicBody, info)
  of nkQuantifier:
    # Mandatory repeats only.
    if node.quantMax != 0 and node.quantMin >= 1:
      leadBehindWalk(node.quantBody, info)
    else:
      lbsRefuse
  of nkFlagGroup:
    # Only folding can change what a case-sensitive ASCII byte compare
    # matches, so the walk passes through every other flag.  The isolated
    # ``(?x)`` form carries no body and its flags reach the siblings the
    # concat walks next, which is what makes stepping over it right.
    if (node.flagsOn + node.flagsOff) * {rfIgnoreCase, rfIgnoreCaseAscii} != {}:
      lbsRefuse
    elif node.flagBody == nil:
      lbsNone
    else:
      leadBehindWalk(node.flagBody, info)
  else:
    lbsRefuse

proc leadBehindLiteral(ast: Node, flags: RegexFlags): LeadBehindInfo =
  ## Leading look-behind literal's first byte and offset behind the start,
  ## or invalid. Off under folding and ``\g<...>``.
  if foldsCase(flags) or hasSubexpCall(ast):
    return LeadBehindInfo(valid: false)
  var info = LeadBehindInfo(valid: false)
  if leadBehindWalk(ast, info) == lbsFound:
    info
  else:
    LeadBehindInfo(valid: false)

proc normaliseInvertedRanges(node: Node) =
  ## Rewrite an inverted range into what Oniguruma matches for it: ``{3,1}``
  ## is ``{1,3}`` possessive, whatever kind it was spelled with.  Doing it
  ## once here lets every later pass read ``quantMin`` / ``quantKind`` as
  ## written.
  ##
  ## A possessive repeat is an atomic group around a greedy one, and they part
  ## only when the minimum needs the body to give characters back:
  ## ``(?:a+){4,2}`` matches ``"aaaa"`` as ``"aaa"`` + ``"a"``, a split the
  ## possessive loop -- which keeps each iteration's first match -- never
  ## reaches.  So a minimum above one is spelled out as ``(?>X{m,n})``.  Up to
  ## one rep that first answer is the greedy one already, so those stay
  ## possessive and keep the fast paths that read the kind, [leadSimpleRepeat]
  ## among them.
  if node == nil:
    return
  if node.kind == nkQuantifier and isInvertedRange(node.quantMin, node.quantMax):
    doAssert node.id == NoNodeId,
      "normaliseInvertedRanges: numbering runs later, so no id is set yet"
    swap(node.quantMin, node.quantMax)
    if node.quantMin >= 2:
      # Rewritten in place: a fresh node carries the repeat, and this one --
      # which a parent already points at -- becomes the atomic group over it.
      # Numbering runs on the final tree, so the new node is unnumbered here.
      let repeat = Node(
        kind: nkQuantifier,
        quantBody: node.quantBody,
        quantMin: node.quantMin,
        quantMax: node.quantMax,
        quantKind: qkGreedy,
      )
      node[] = Node(kind: nkAtomicGroup, atomicBody: repeat)[]
    else:
      node.quantKind = qkPossessive
  for child in node.childNodes:
    normaliseInvertedRanges(child)

proc quantTypeNum(node: Node): int {.inline.} =
  ## [quantTypeNum] of a repeat node.  Possessives answer -1 and never reach
  ## [ReduceTable] anyway: [reduceNestedQuantifier] turns them away first,
  ## since Oniguruma spells one as ``(?>...)`` around a greedy repeat and so
  ## never has a possessive repeat node to put in a row.
  if node.quantKind == qkPossessive:
    -1
  else:
    quantTypeNum(node.quantMin, node.quantMax, node.quantKind == qkGreedy)

proc setQuant(node: Node, lo, hi: int, kind: QuantKind) {.inline.} =
  node.quantMin = lo
  node.quantMax = hi
  node.quantKind = kind

proc reduceNestedQuantifier(node: Node) =
  ## Collapse a repeat whose body is itself a repeat, the way Oniguruma's
  ## ``onig_reduce_nested_quantifier`` does: ``(?:a*)*`` is ``a*``,
  ## ``(?:a?)+`` is ``a*``, ``(?:a{2}){3}`` is ``a{6}``.  Every rewrite is an
  ## identity, so on its own this changes no answer; what it changes is the
  ## *shape* the passes after it read.
  ##
  ## A look-behind body is where that shape becomes an answer.
  ## [tuneLookBehinds] pins a leading repeat over a *simple* atom only
  ## -- see ``isSimpleRepeatBody`` -- so it can only reduce ``(?:a*)*\b`` to
  ## the bare ``\b`` Oniguruma ends up with once this pass has flattened the
  ## pair first.  Oniguruma gets the ordering for free by doing this while
  ## parsing, long before any look-behind tuning runs; here it is the
  ## ordering in [re] that has to hold it.
  ##
  ## Bare groups are transparent, as in Oniguruma, where ``(?:...)`` leaves no
  ## node behind.  A capture stops the reduction -- ``(a*)*`` and ``a*`` do
  ## not write the same group -- and so does a possessive on either side,
  ## which in Oniguruma is an atomic group and therefore not a repeat node the
  ## pair could be read from.
  ##
  ## No ``X{1}`` written in the pattern reaches here: the parser has made
  ## each one ``X``, so ``(?:a*){1}+`` comes as the ``(?:a*)+`` it is.  The
  ## counted-outer rule below makes one, ``(?:a*){1,3}`` is ``(?:a*){1}``,
  ## and Oniguruma keeps it too: a repeat around it meets a counted inner
  ## one, so ``(?:(?:a*){1,3})*`` stays a pair there as here.
  let inner = peelBareGroups(node.quantBody)
  if inner == nil or inner.kind != nkQuantifier:
    return
  if node.quantKind == qkPossessive or inner.quantKind == qkPossessive:
    return
  doAssert node.id == NoNodeId and inner.id == NoNodeId,
    "reduceNestedQuantifier: numbering runs later, so no id is set yet"
  let outerNum = quantTypeNum(node)
  let innerNum = quantTypeNum(inner)
  if outerNum < 0 or innerNum < 0:
    if node.quantMin == node.quantMax and inner.quantMin == inner.quantMax:
      # Two exact counts multiply.  A product past ``MaxRepeat`` is left as
      # the pair it was written as: the parser refuses to spell a count that
      # large, and Oniguruma reaching the same match through a product it does
      # allow is no reason to put one in the tree here.
      if inner.quantMin > 0 and node.quantMin > MaxRepeat div inner.quantMin:
        return
      node.quantMin = node.quantMin * inner.quantMin
      node.quantMax = node.quantMin
      node.quantBody = inner.quantBody
    elif innerNum in {1, 2} and node.quantKind == qkGreedy and node.quantMax > 1:
      # An unbounded inner repeat makes every iteration after the first match
      # empty, so a counted outer one needs no more than its minimum:
      # ``(?:a*){n,m}`` is ``(?:a*){n,n}``.  Oniguruma spells this rule out
      # beside the table rather than in it.
      node.quantMax = if node.quantMin == 0: 1 else: node.quantMin
    return
  let body = inner.quantBody
  case ReduceTable[innerNum][outerNum]
  of raAsIs:
    discard
  of raDel:
    node.quantBody = body
    node.setQuant(inner.quantMin, inner.quantMax, inner.quantKind)
  of raStar:
    node.quantBody = body
    node.setQuant(0, -1, qkGreedy)
  of raPlus:
    node.quantBody = body
    node.setQuant(1, -1, qkGreedy)
  of raLazyStar:
    node.quantBody = body
    node.setQuant(0, -1, qkLazy)
  of raLazyOpt:
    node.quantBody = body
    node.setQuant(0, 1, qkLazy)
  of raPlusLazyOpt:
    # The one rule that keeps the nesting rather than flattening it.
    node.setQuant(0, 1, qkLazy)
    inner.setQuant(1, -1, qkGreedy)

proc foldsAnywhere(node: Node, flags: RegexFlags): bool =
  ## Whether case folding is in effect anywhere in the pattern -- the leading
  ## flags, or any ``(?i:...)`` scope inside it.  Answering per node would
  ## mean threading the scopes, and the one caller only needs to know whether
  ## to stand down.
  if foldsCase(flags):
    return true
  if node == nil:
    return false
  if node.kind == nkFlagGroup and
      (node.flagsOn * {rfIgnoreCase, rfIgnoreCaseAscii}).card > 0:
    return true
  for child in node.childNodes:
    if foldsAnywhere(child, flags):
      return true
  false

proc expandStringRepeat(node: Node) =
  ## Write out an exact repeat of a literal run: ``a{2}`` is ``aa``, and
  ## ``(?:ab){3}`` is ``ababab``.  Oniguruma's ``tune_quant`` does this, and
  ## like [reduceNestedQuantifier] it is an identity that matters for the
  ## shape it leaves: a repeat over a *string* is what the look-behind
  ## reduction can pin, a repeat over a repeat is not, so ``(?<=(?:a{2})*\b)``
  ## only reduces to the bare ``\b`` once the inner one is spelled out.
  ##
  ## The result is the node the pattern would have held had it been written
  ## out by hand: ``mergeLiterals`` already folds any run of adjacent literals
  ## into one ``nkString``, so this reaches no case that spelling does not.
  ## Which is exactly why [tuneRepeats] stands it down under case folding.
  ## ``(?i)ff`` matches ``\u{FB00}`` and ``(?i)f{2}`` does not, in Oniguruma
  ## as here: Oniguruma expands a multi-character fold while the repeat still
  ## holds a one-character string, and only writes the repeat out afterwards,
  ## so the pair never becomes one the fold can reach.  Reni folds at match
  ## time instead, so writing the repeat out *would* reach it.
  if node.quantMin != node.quantMax or node.quantMin <= 1 or
      node.quantMin > ExpandStringMaxLength:
    return
  let body = peelBareGroups(node.quantBody)
  if body == nil:
    return
  var runes: seq[Rune]
  var partedLen = 0
  case body.kind
  of nkLiteral:
    runes = @[body.rune]
  of nkEscapedLiteral:
    runes = @[body.escapedRune]
  of nkString:
    # Oniguruma writes out a repeat of one string node, not of a list
    # (``(?:(?:f)o){2}``).  Written out here all the same, for the matcher
    # and the search hints, with ``runCopyLen`` for [hasLiteralPrefix],
    # which reads the repeat Oniguruma keeps.  A repeat of such a string
    # stays: one copy's length is all the mark holds.
    if body.runCopyLen > 0:
      return
    if body.runParted:
      partedLen = body.bytes.len
    runes = body.runes
  else:
    return
  var size = 0
  for r in runes:
    size += r.size
  if size * node.quantMin > ExpandStringMaxLength:
    return
  doAssert node.id == NoNodeId,
    "expandStringRepeat: numbering runs later, so no id is set yet"
  var all = newSeqOfCap[Rune](runes.len * node.quantMin)
  for _ in 1 .. node.quantMin:
    all.add runes
  node[] = newStringNode(all)[]
  node.runFromRepeat = true
  node.runCopyLen = uint8(partedLen)

proc tuneRepeats(node: Node, expand: bool) =
  ## Bring every repeat into the shape Oniguruma compiles it in, innermost
  ## first, so a stack of three collapses the way its bottom-up parse
  ## collapses one.  Each node is offered to each rewrite once, which is all
  ## Oniguruma does too -- it reduces a nested pair while parsing and expands
  ## a string repeat in ``tune_quant``, and this pass stands in for both.
  ##
  ## ``expand`` carries [foldsAnywhere]'s answer, inverted: the reduction is
  ## safe under folding, [expandStringRepeat] is not.
  if node == nil:
    return
  if node.kind == nkAbsent and node.absentLoopsOnExpr:
    # Oniguruma builds an expression that is the loop around the absent
    # pattern from its one character and bounds, and never writes it out:
    # ``a{3}`` stays three steps of ``a``, each a start for the absent
    # pattern, not one ``aaa`` the matcher cannot step through
    # (``findExprAbsentPos``).
    tuneRepeats(node.absentBody, expand)
    tuneRepeats(node.absentExpr, false)
    return
  for child in node.childNodes:
    tuneRepeats(child, expand)
  if node.kind == nkQuantifier:
    # No pass before this one makes an ``X{1}``; [reduceNestedQuantifier] may
    # make this node one, after the check.
    doAssert not node.isOneRepeat, "tuneRepeats: parseConcat drops every X{1} written"
    reduceNestedQuantifier(node)
    if expand:
      expandStringRepeat(node)

template NothingReq(): ContinuationReq =
  ## A continuation never reached: the identity of [joinReq].  The leaf track
  ## is given up already, as [joinReq] gives it up.
  ContinuationReq(acceptKnown: true, leafMulti: true)

proc joinReq(into: var ContinuationReq, r: ContinuationReq): bool =
  ## Widen ``into`` to hold what ``r`` requires as well, for a position either
  ## continuation may follow, and say whether it grew.  Only the accept track
  ## joins: a leaf is necessary for one continuation, not for the other.
  if not into.acceptKnown:
    return false
  if not r.acceptKnown:
    into.acceptKnown = false
    return true
  let was = into.accept
  into.accept.joinAccept(r.accept)
  into.accept != was

proc dropLeaf(r: ContinuationReq): ContinuationReq =
  ## ``r`` on its accept track alone, for a position another continuation
  ## may follow as well: [joinReq] of ``r`` into [NothingReq].
  ContinuationReq(accept: r.accept, acceptKnown: r.acceptKnown, leafMulti: true)

type CallAfters = object
  ## What follows a group a ``\g<...>`` can run, wherever it runs: the join of
  ## what follows it where it is written and at every call to it, by 0-based
  ## group.  A call returns to its own continuation, so the body's end holds
  ## each of them in turn.
  after: seq[ContinuationReq]
  collect: bool ## the joins are being worked out; nothing is written
  body: seq[Node] ## a called group's body, once the walk has been through it
  bodyFlags: seq[RegexFlags] ## the flags it was walked under
  stale: seq[int]
    ## Groups whose join widened after their body was walked, so the calls
    ## inside it read too little.
  queued: seq[bool]
  bodies: seq[Node] ## for [callTarget]
  namedCaptures: seq[(string, int)]
  followSets: seq[FollowSet]
    ## The [FollowSet]s the writing walk named, for ``Regex.followSets``.
    ## Here because every arm carries this object already.

const MaxFollowSets = 256
  ## How many [FollowSet]s one pattern may name.  [followSetIndex] finds a set
  ## by comparing it with every set named so far, so the cap keeps a pattern
  ## with thousands of repeats linear to compile.  The 5,981 grammar patterns
  ## name at most 14.  A repeat past the cap keeps every give-back.

proc followSetIndex(calls: var CallAfters, bytes: set[uint8]): int =
  ## The index of ``bytes`` in ``calls.followSets``, added if new, or -1
  ## where ``MaxFollowSets`` are named already.
  for i in 0 ..< calls.followSets.len:
    if calls.followSets[i].bytes == bytes:
      return i
  if calls.followSets.len >= MaxFollowSets:
    return -1
  calls.followSets.add FollowSet(bytes: bytes, scan: initByteSetScan(bytes))
  calls.followSets.high

proc widen(calls: var CallAfters, g: int, r: ContinuationReq) =
  ## Join ``r`` into group ``g``'s end, and queue its body for another walk
  ## if the walk has been through it already.
  if joinReq(calls.after[g], r) and calls.body[g] != nil and not calls.queued[g]:
    calls.queued[g] = true
    calls.stale.add g

proc annotateContinuations(
    node: Node,
    flags: RegexFlags,
    after: ContinuationReq,
    wantOwn: bool,
    mayRewrite: bool,
    calls: var CallAfters,
): OwnReq =
  ## Give every repeat what its continuation requires at the position it
  ## stops, and rewrite the greedy ones that cannot use a give-back at all --
  ## PCRE2's auto-possessification.
  ##
  ## One walk, because both arms ask the same question: a condition the
  ## continuation must meet where the repeat hands it the subject.  The greedy
  ## arm reads it as a byte set, the lazy arm as a leaf to test, and
  ## [ContinuationReq] carries both.
  ##
  ## Returns what ``node`` requires on its own, as [ownReq] does, built from
  ## its children's answers: a concat folds each child into its tail without
  ## walking the child again.  Only while ``wantOwn`` holds: a caller that
  ## reads nothing back -- a look-behind, the pattern's root -- spares the
  ## leaves below it the set they would state.  Otherwise no arm writes the
  ## answer, and its zero step is ``fsUnknown``: a caller that reads it after
  ## all gives up rather than rewrite on a claim no walk made.  (An explicit
  ## ``result = UnknownOwn`` up front cost every node a store, +1.6% on this
  ## walk.)
  ##
  ## ``mayRewrite`` is false below an inline ``(?i)``.  A group a ``\g<...>``
  ## can run ([markCalledGroups]) ends in ``calls.after``; while
  ## ``calls.collect`` holds, the walk only adds to those joins.
  if node == nil:
    return UnknownOwn
  case node.kind
  of nkConcat:
    # Right to left: what follows child ``i`` is child ``i+1`` folded into the
    # tail already built for it.
    var tail = after
    if wantOwn:
      result = PassOwn
    for i in countdown(node.children.high, 0):
      # The first child's answer feeds no tail, only the concat's own.
      let own = annotateContinuations(
        node.children[i], flags, tail, wantOwn or i > 0, mayRewrite, calls
      )
      if i > 0:
        tail = before(own, tail)
      if wantOwn:
        thenReq(own, result)
  of nkQuantifier:
    # What follows the body is the next iteration, or what follows the repeat.
    # A possessive iteration is atomic, so its body's own continuation ends
    # it; an ``X{0}`` never runs its body here at all, and an ``X?`` runs it
    # once, so only what follows the repeat follows it.  A leaf reads no
    # follower, so the walk does not work one out for it, nor does it walk
    # the body for its first character where the join is unknown anyway.
    var bodyAfter =
      if node.quantMax == 0:
        NothingReq
      elif node.quantKind == qkPossessive or node.quantBody == nil or
        node.quantBody.kind in LeafKinds:
        UnknownReq
      elif node.quantMax == 1:
        after
      elif not after.acceptKnown:
        UnknownReq
      else:
        var r = dropLeaf(after)
        discard joinReq(r, before(ownReq(node.quantBody, flags), after))
        r
    let bodyOwn = annotateContinuations(
      node.quantBody,
      flags,
      bodyAfter,
      wantOwn and node.quantMax != 0,
      mayRewrite,
      calls,
    )
    if wantOwn:
      result =
        if node.quantMax == 0:
          PassOwn # ``{0,0}`` matches empty, so the node after it speaks
        else:
          OwnReq(req: bodyOwn.req, step: node.repeatStep(bodyOwn.step))
    if calls.collect:
      return
    case node.quantKind
    of qkGreedy:
      if mayRewrite and after.acceptKnown:
        var body: AcceptSet
        if leafAccept(node.quantBody, flags, body) and disjointAccept(
          body, after.accept
        ):
          # The body is one leaf, so a shorter split hands the continuation a
          # character that leaf accepted; one that can begin with none of them
          # fails at every split.
          node.quantKind = qkPossessive
        elif after.accept.nonAscii == {} and after.accept.ascii.card == 1:
          # The give-backs stay, but the continuation can begin with one
          # character only, so every other position fails at its first leaf.
          # ``accept`` being a *superset* is what makes a singleton a
          # requirement (C27).
          for b in after.accept.ascii:
            node.quantFollowByte = int16(b)
        elif after.accept.ascii.card < 128:
          # Several characters, yet some ASCII byte is none of their first:
          # the same skip over a byte set.  Every byte past ASCII stays in it
          # ([FollowSet]).
          const PastAscii = {0x80'u8 .. 0xFF'u8}
          let i = calls.followSetIndex(after.accept.ascii + PastAscii)
          if i >= 0:
            node.quantFollowByte = int16(FollowSetBase + i)
    of qkLazy:
      node.quantNextLeaf = after.leaf
    of qkPossessive:
      discard
  of nkAlternation:
    if wantOwn:
      result = OwnReq(req: ContinuationReq(acceptKnown: true), step: fsStop)
    for alt in node.alternatives.view:
      let own = annotateContinuations(alt, flags, after, wantOwn, mayRewrite, calls)
      if wantOwn:
        orReq(result, own)
  of nkCapture, nkNamedCapture:
    let body {.cursor.} =
      if node.kind == nkCapture: node.captureBody else: node.namedCaptureBody
    let called =
      if node.kind == nkCapture: node.captureCalled else: node.namedCaptureCalled
    if called:
      let g = groupSlot(node) - 1
      if calls.collect:
        calls.widen(g, after)
        calls.body[g] = body
        calls.bodyFlags[g] = flags
      # A copy: a call inside the body may widen the join while it is walked.
      var bodyAfter = calls.after[g]
      result = annotateContinuations(body, flags, bodyAfter, wantOwn, mayRewrite, calls)
    else:
      result = annotateContinuations(body, flags, after, wantOwn, mayRewrite, calls)
  of nkGroup:
    result =
      annotateContinuations(node.groupBody, flags, after, wantOwn, mayRewrite, calls)
  of nkSubexpCall:
    # The called body returns here.  ``\g<0>`` runs the whole pattern, whose
    # end is unknown already.  The call itself states nothing.
    if calls.collect:
      let g = callTarget(node, calls.bodies, calls.namedCaptures)
      if g >= 0 and g < calls.after.len:
        calls.widen(g, after)
  of nkFlagGroup:
    let inner = (flags + node.flagsOn) - node.flagsOff
    if node.flagBody != nil and
        (node.flagsOn * {rfIgnoreCase, rfIgnoreCaseAscii}).card == 0:
      # A switch that folds nothing leaves the accept sets as they are
      # ([flagBodyInto]); only the leaf, read under other flags, stays outside.
      let body = annotateContinuations(
        node.flagBody, inner, dropLeaf(after), wantOwn, mayRewrite, calls
      )
      if wantOwn:
        result = PassOwn
        result.step = result.req.flagBodyInto(body)
    else:
      # An inline ``(?i)`` widens every leaf below it.  The walk descends under
      # the flags the body runs under, so a leaf there states no set
      # ([leafAccept]) and a call there joins an unknown end into the group
      # it runs.  A set written for folding off would leak: [CallAfters]
      # carries the join out of the scope, to a repeat the walk does rewrite
      # (``(?<n>B*){0}c(?i:\g<n>b)``).  Nothing below is rewritten either, and
      # a leaf claimed under it is dropped at match time, where the arm checks
      # ``ctx.flags``.
      for child in node.childNodes:
        discard annotateContinuations(child, inner, UnknownReq, false, false, calls)
  of nkAtomicGroup:
    # Atomic ends its body's continuation, which is not ``after``; its first
    # character is its body's.
    result = annotateContinuations(
      node.atomicBody, flags, UnknownReq, wantOwn, mayRewrite, calls
    )
  of nkLookaround:
    # A look-around body ends its own continuation too.
    let ahead = node.lookKind == lkAhead
    let body = annotateContinuations(
      node.lookBody, flags, UnknownReq, wantOwn and ahead, mayRewrite, calls
    )
    if wantOwn:
      result = PassOwn
      if ahead:
        result.step = result.req.lookAheadInto(body)
  else:
    # An absent expression ends its own continuation as well.  A leaf, an
    # anchor and every other kind [addReq] answers without a walk.
    for child in node.childNodes:
      discard annotateContinuations(child, flags, UnknownReq, false, mayRewrite, calls)
    if wantOwn:
      result = ownReq(node, flags)

const MaxCallJoinRewalks = 16
  ## Walks of each called group's body [annotateRepeats] spends working out
  ## [CallAfters] before it gives every called group an unknown end.  Each
  ## walk follows a join that widened, and a join only widens.

proc annotateRepeats(
    ast: Node,
    flags: RegexFlags,
    bodies: seq[Node],
    namedCaptures: seq[(string, int)],
    called: seq[bool],
): seq[FollowSet] =
  ## [annotateContinuations] over the whole pattern, after working out what
  ## follows each called group: from nothing, one collecting walk over the
  ## pattern, then one over each called body whose join widened after it was
  ## walked, until none did.
  ##
  ## The end of the pattern is unknown, not "nothing": a give-back can reach
  ## it through zero-width nodes alone, and then holds whatever character it
  ## gave back (``[0-9]*\b`` on ``5e``, where ``\b`` refuses the full run).
  ##
  ## ``called`` is by slot, slot 0 the whole pattern, whose end is unknown
  ## already: a pattern whose calls all run it has no join to work out.
  ##
  ## Returns the [FollowSet]s the repeats name, for ``Regex.followSets``.
  var calls: CallAfters
  if called.len > 1 and true in called.toOpenArray(1, called.high):
    calls = CallAfters(
      after: newSeq[ContinuationReq](bodies.len),
      collect: true,
      body: newSeq[Node](bodies.len),
      bodyFlags: newSeq[RegexFlags](bodies.len),
      queued: newSeq[bool](bodies.len),
      bodies: bodies,
      namedCaptures: namedCaptures,
    )
    for a in calls.after.mitems:
      a = NothingReq
    discard annotateContinuations(ast, flags, UnknownReq, false, true, calls)
    var budget = MaxCallJoinRewalks * bodies.len
    while calls.stale.len > 0:
      let g = calls.stale.pop()
      calls.queued[g] = false
      dec budget
      if budget < 0:
        for a in calls.after.mitems:
          a = UnknownReq
        break
      # ``bodyFlags`` holds a body's own flags, folding included when it is
      # written inside ``(?i)``; ``mayRewrite`` is moot while collecting.
      var bodyAfter = calls.after[g]
      discard annotateContinuations(
        calls.body[g], calls.bodyFlags[g], bodyAfter, false, true, calls
      )
    calls.collect = false
  discard annotateContinuations(ast, flags, UnknownReq, false, true, calls)
  result = move calls.followSets

const PositionAnchors = {
  akLineBegin, akLineEnd, akStringBegin, akStringEnd, akStringEndOrNewline,
  akWordBoundary, akNotWordBoundary, akGraphemeBoundary, akNotGraphemeBoundary,
  akWordBegin, akWordEnd,
}
  ## Anchors [leadSimpleRepeat] steps over: each holds or not by the position
  ## alone.  ``\G`` reads the search start and ``\K`` moves the reported one.

func flagGroupRunSafe(node: Node): bool =
  ## Whether [leadSimpleRepeat] may read through flag group ``node``: a
  ## grapheme mode changes what one character is, and ``(?L)`` fails every
  ## start on purpose.
  node.graphemeMode == gmNone and rfFindLongest notin node.flagsOn

proc runEndShared(body: Node, flags: RegexFlags): bool =
  ## Whether a run of leaf ``body`` under ``flags`` ends in one place from
  ## every start inside it.  A literal with a multi-character fold does not:
  ## ``(?i)ß++\d`` eats "ss" in pairs.  A class does not when it holds a
  ## fold source but not the first character of its expansion
  ## ([classExpansionHeadless]): ``[ßx]`` eats "ss" in pairs.
  case body.kind
  of nkLiteral, nkEscapedLiteral:
    singleWayLeaf(body, flags)
  of nkCharClass:
    not classExpansionHeadless(body, flags)
  else:
    true

type LeadTail = object
  ## One level of what follows a node [leadSimpleRepeat] descends to: the
  ## children of ``node``, a concat, after ``idx``, read under ``flags``.  A
  ## nil ``node`` is a boundary past which nothing is stated: the pattern's
  ## end, or a look-ahead's.
  node {.cursor.}: Node
  idx: int
  flags: RegexFlags

proc leadTailReq(tails: seq[LeadTail]): ContinuationReq =
  ## What follows the node the innermost [LeadTail] was pushed for, folded
  ## outermost first: each level's continuation is the one around it.
  result = UnknownReq
  for t in tails:
    if t.node == nil:
      result = UnknownReq
      continue
    for i in countdown(t.node.children.high, t.idx + 1):
      result = before(ownReq(t.node.children[i], t.flags), result)

proc oneCharLeaf(node: Node, flags: RegexFlags): bool =
  ## Whether ``node`` takes exactly one character, one way: a literal or a
  ## class with no multi-character fold.  The caller has ruled folding out.
  node.kind in {nkLiteral, nkEscapedLiteral, nkCharClass} and singleWayLeaf(node, flags)

proc leadSimpleRepeat(
    node: Node,
    flags: RegexFlags,
    tails: var seq[LeadTail],
    inRepeat: bool,
    ahead: int,
    lead: var int,
    runFlags: var RegexFlags,
): Node =
  ## Unbounded greedy or possessive repeat over a leaf whose run ends in one
  ## place from every start inside it ([runEndShared]), which every match
  ## must start inside, or nil. The run must be unbounded: a bounded one
  ## reaches further from the next start. Zero-width wrappers are peeled, as
  ## is a repeat with ``min >= 1``, greedy/lazy, and non-inverted bounds,
  ## whose body must match at the start -- ``(?:\w+\s+){3,}`` leads with
  ## ``\w+``.
  ## Possessive qualifies too, and more simply: it has one end, the run's,
  ## from every start inside it. Fixed-width prefix leaves are allowed only
  ## as a subset of the repeat body, so skipped starts share the same run end
  ## -- or one leaf of any one character, where it is the only character
  ## before the run at every level: the starts skipped are then all inside
  ## the run, past the character it took.  ``ahead`` counts the characters
  ## the levels around ``node`` take ahead of it; ``lead`` is set to the
  ## count ``node`` takes ahead of the run it answers, and ``runFlags`` to
  ## the flags the run's leaf is read under.
  ## Leading anchors that test the position alone ([PositionAnchors]) are
  ## stepped over, and a flag group is read through with its flags added.
  ##
  ## An alternation qualifies where one branch leads with such a repeat and
  ## no other branch, with what follows the alternation (``tails``), can
  ## begin with a character the repeat's body takes: every skipped start
  ## holds one, so those branches fail there, and the repeat's branch fails
  ## as it does past any refuted run.  Only where the alternation stands at
  ## the start, and not below a repeat (``inRepeat``), where a later
  ## iteration may reach the branch at another position.
  if node == nil:
    return nil
  case node.kind
  of nkConcat:
    # Zero-width heads are stepped over.  An anchor that tests the position
    # alone only drops starts, so a start inside the run that it lets through
    # is refuted as before: ``^\s*the`` over a long run of blank lines tried
    # every line start across the whole run.  An isolated ``(?imx)`` is no
    # head here: the parser wraps what follows it, and the nkFlagGroup case
    # below reads its flags.
    var first = 0
    while first < node.children.len:
      let child = node.children[first]
      if child.kind != nkAnchor or child.anchor notin PositionAnchors:
        break
      inc first
    if first >= node.children.len:
      return nil
    tails.add LeadTail(node: node, idx: first, flags: flags)
    let head = leadSimpleRepeat(
      node.children[first], flags, tails, inRepeat, ahead, lead, runFlags
    )
    tails.setLen(tails.len - 1)
    if head != nil:
      return head
    # Case folding widens ASCII leaves.
    if foldsCase(flags):
      return nil
    var prefix: set[uint8]
    var prefixLen = 0
    var wide = false # the one leaf is not an exact ASCII set
    for i in first .. node.children.high:
      let child = node.children[i]
      var leaf: set[uint8]
      if not wide and exactAsciiLeaf(child, leaf):
        prefix = prefix + leaf
        inc prefixLen
        continue
      if prefixLen == 0 and oneCharLeaf(child, flags):
        wide = true
        inc prefixLen
        continue
      if prefixLen == 0:
        # The head, refused above.
        return nil
      var inner = 0
      tails.add LeadTail(node: node, idx: i, flags: flags)
      let q = leadSimpleRepeat(
        child, flags, tails, inRepeat, ahead + prefixLen, inner, runFlags
      )
      tails.setLen(tails.len - 1)
      if q == nil:
        return nil
      lead = prefixLen + inner
      var body: set[uint8]
      if not wide and exactAsciiLeaf(q.quantBody, body) and prefix <= body:
        return q
      # One character before the run, at every level: the skipped starts
      # are all inside the run whatever that character was.
      if ahead == 0 and prefixLen == 1 and inner == 0:
        return q
      return nil
    nil
  of nkAlternation:
    # Only at the start: past a character ``x(?:\w+a|b)`` from the run's
    # last start reaches the other branches at the run's end.
    if inRepeat or ahead > 0 or foldsCase(flags):
      return nil
    var q: Node = nil
    var qi = -1
    for i in 0 ..< node.alternatives.len:
      q = leadSimpleRepeat(
        node.alternatives[i], flags, tails, inRepeat, ahead, lead, runFlags
      )
      if q != nil:
        qi = i
        break
    if q == nil:
      return nil
    # Read the body under the flags the run was found under: inside
    # ``(?i:[a-z]+)`` it takes ``K`` too, which a sibling branch may begin with.
    var body: AcceptSet
    if not leafAccept(q.quantBody, runFlags, body):
      return nil
    let tail = leadTailReq(tails)
    for i in 0 ..< node.alternatives.len:
      if i == qi:
        continue
      let r = before(ownReq(node.alternatives[i], flags), tail)
      if not r.acceptKnown or not disjointAccept(r.accept, body):
        return nil
    q
  of nkCapture:
    leadSimpleRepeat(node.captureBody, flags, tails, inRepeat, ahead, lead, runFlags)
  of nkNamedCapture:
    leadSimpleRepeat(
      node.namedCaptureBody, flags, tails, inRepeat, ahead, lead, runFlags
    )
  of nkGroup:
    leadSimpleRepeat(node.groupBody, flags, tails, inRepeat, ahead, lead, runFlags)
  of nkFlagGroup:
    # ``(?i)\s+todo``: the parser wraps the pattern after an isolated flag
    # group in one with a body.  Its flags reach the leaves, so ``(?i)`` turns
    # the leading-leaf form off here just as the compile option does.  The
    # nil test covers a group built bodiless, such as a lone ``(?y{g})``.
    if node.flagBody == nil or not flagGroupRunSafe(node):
      return nil
    leadSimpleRepeat(
      node.flagBody,
      flags + node.flagsOn - node.flagsOff,
      tails,
      inRepeat,
      ahead,
      lead,
      runFlags,
    )
  of nkQuantifier:
    let body = node.quantBody
    if body == nil:
      return nil
    if node.quantKind in {qkGreedy, qkPossessive} and node.quantMax < 0:
      case body.kind
      of nkLiteral, nkEscapedLiteral, nkCharClass:
        # A body with a multi-character fold can eat ``ß`` as "ss", two
        # characters at a time, so the run's end depends on where it started:
        # ``(?i)ß+\d`` from 1 on "zsss1" ends at 3, from 2 at 4.  Greedy or
        # possessive alike: a start inside the run need not share its end.
        if not runEndShared(body, flags):
          return nil
        lead = 0
        runFlags = flags
        return node
      of nkCharType:
        # ``\R`` and ``\X`` have variable-width runs.
        if body.charType notin {ctNewlineSeq, ctGraphemeCluster}:
          lead = 0
          runFlags = flags
          return node
        return nil
      else:
        discard
    # Mandatory repeat looks through to the body's run. Possessive is left
    # out here -- an atomic body's end is not the outer repeat's.
    if node.quantMin >= 1 and node.quantKind in {qkGreedy, qkLazy}:
      tails.add LeadTail(node: nil)
      result = leadSimpleRepeat(body, flags, tails, true, ahead, lead, runFlags)
      tails.setLen(tails.len - 1)
      return
    nil
  else:
    nil

proc leadRunOf(ast: Node, flags: RegexFlags): Node =
  ## [leadSimpleRepeat] of the pattern.  A positive look-ahead that is all
  ## the pattern consumes -- after position anchors, with nothing after it
  ## -- is read through: a start it refutes is refuted by its body, which
  ## nothing follows that could read the start.  Anywhere else what follows
  ## it begins at the start, which a skipped start moves.
  var tails: seq[LeadTail]
  var look {.cursor.} = ast
  if look != nil and look.kind == nkConcat and look.children.len > 0:
    var allAnchors = true
    for i in 0 ..< look.children.high:
      let c = look.children[i]
      if c.kind != nkAnchor or c.anchor notin PositionAnchors:
        allAnchors = false
        break
    if allAnchors:
      look = look.children[^1]
  if look != nil and look.kind == nkLookaround and look.lookKind == lkAhead:
    tails.add LeadTail(node: nil)
    var lead = 0
    var runFlags: RegexFlags
    let q = leadSimpleRepeat(look.lookBody, flags, tails, false, 0, lead, runFlags)
    if q != nil:
      return q
    tails.setLen(0)
  var lead = 0
  var runFlags: RegexFlags
  leadSimpleRepeat(ast, flags, tails, false, 0, lead, runFlags)

proc holdsSearchBegin(node: Node): bool =
  ## Whether ``\G`` appears anywhere in ``node``.
  if node == nil:
    return false
  if node.kind == nkAnchor and node.anchor == akSearchBegin:
    return true
  for child in node.childNodes:
    if holdsSearchBegin(child):
      return true
  false

proc leadRunSkipSafe(node: Node): bool =
  ## Whether starts inside the leading run may be skipped. Holds only while
  ## the continuation verdict depends on position alone, not on captures,
  ## recursion state, or per-attempt side effects.
  if node == nil:
    return true
  case node.kind
  of nkBackreference, nkNamedBackref, nkConditional, nkSubexpCall, nkAbsent,
      nkCalloutMax, nkCalloutCount, nkCalloutCmp:
    return false
  of nkAnchor:
    if node.anchor == akSearchBegin:
      return false
  else:
    discard
  for child in node.childNodes:
    if not leadRunSkipSafe(child):
      return false
  true

proc hasTopLevelFindLongest(node: Node): bool =
  ## True when a scoped ``(?L:...)`` spans the whole pattern. The parser
  ## restores ``p.flags`` on scoped-group exit, so ``p.currentFlags`` only
  ## carries the isolated ``(?L)`` spelling; walk the finished AST instead.
  ## Transparent wrappers (``(?:...)`` and ordinary ``(?flags:...)``) are
  ## unwrapped. Anything else means the ``L`` group, if any, does not span
  ## the pattern -- such patterns are rejected elsewhere, so answer false.
  var n = node
  while n != nil:
    case n.kind
    of nkGroup:
      n = n.groupBody
    of nkConcat:
      if n.children.len == 1:
        n = n.children[0]
      else:
        return false
    of nkFlagGroup:
      if rfFindLongest in n.flagsOn:
        return true
      if n.flagBody == nil:
        return false
      n = n.flagBody
    else:
      return false
  false

type SmartCaseScan = object ## What [scanSmartCase] has seen so far.
  literal: bool
  upper: bool

proc noteLiteral(s: var SmartCaseScan, r: Rune) {.inline.} =
  s.literal = true
  if isUppercaseChar(r):
    s.upper = true

proc scanSmartCaseAtoms(atoms: seq[CcAtom], s: var SmartCaseScan) =
  ## A class's literals and both ends of its ranges, nested classes and
  ## both sides of an intersection included, as rg's ``AstAnalysis`` reads a
  ## bracket class.  Named classes and properties name no literal, nor does
  ## a ``\M`` (``meta``).
  for a in atoms:
    case a.kind
    of ccLiteral:
      if not a.meta:
        s.noteLiteral(a.rune)
    of ccRange:
      if not a.fromMeta:
        s.noteLiteral(a.rangeFrom)
      if not a.toMeta:
        s.noteLiteral(a.rangeTo)
    of ccNestedClass:
      scanSmartCaseAtoms(a.nestedAtoms, s)
    of ccIntersection:
      scanSmartCaseAtoms(a.interLeft, s)
      scanSmartCaseAtoms(a.interRight, s)
    of ccPosix, ccNegPosix, ccCharType, ccUnicodeProp, ccNegUnicodeProp:
      discard

proc scanSmartCase(node: Node, s: var SmartCaseScan) =
  ## The literals of ``node``, a tree as the parser returns it with its
  ## bare-name conditions resolved, for ``rfSmartCase``.  A character written
  ## as a code (``\x41``) is a literal, as it is to rg; a class escape, a
  ## property outside brackets (a ``nkCharClass`` of a property alone), a
  ## group name, a callout or the ``\M`` of ``\M-x`` (``escapedMeta``) is
  ## not.
  ## A byte sequence such as ``\xC3\xA9`` is the one character it encodes.
  if node == nil or s.upper:
    return
  case node.kind
  of nkLiteral:
    s.noteLiteral(node.rune)
  of nkEscapedLiteral:
    if not node.escapedMeta:
      s.noteLiteral(node.escapedRune)
  of nkString:
    for i in 0 ..< node.runes.len:
      s.noteLiteral(node.runes[i])
  of nkCharClass:
    scanSmartCaseAtoms(node.atoms, s)
  else:
    for c in node.childNodes:
      scanSmartCase(c, s)

proc scanLiterals(p: var Parser, ast: Node): SmartCaseScan =
  ## The literals of ``ast``, which ``p`` parsed.  Bare-name conditions are
  ## resolved here, so a ``(?(Name)...)`` naming a group reads no literal,
  ## and ``p.sawGroupRead`` records one that became a reference, as [re]'s
  ## own pass would.
  if p.sawBareNameCondition and p.namedCaptures.len > 0:
    if resolveBareNameConditions(ast, p.namedCaptures):
      p.sawGroupRead = true
  scanSmartCase(ast, result)

proc smartCaseFolds(p: var Parser, ast: Node): bool =
  ## Whether ``rfSmartCase`` turns folding on for ``ast``, which ``p`` parsed
  ## without ``rfIgnoreCase``: it holds a literal, and no uppercase one.
  ## When it folds, [re] throws the tree away and parses again, since the
  ## parser reads the flag (the shape of an absent operator's expression);
  ## when it does not, [re] compiles this tree.
  let s = scanLiterals(p, ast)
  s.literal and not s.upper

proc readPattern(pattern: string, flags: var RegexFlags, p: var Parser): Node =
  ## The tree [re] compiles for ``pattern``, read by ``p``: the flag checks,
  ## the UTF-8 check, the parse, ``rfSmartCase``'s second parse with
  ## ``rfIgnoreCase`` (added to ``flags``) when it folds, and the check that
  ## the parse read the whole pattern.  [hasUpperLiteral] reads a pattern
  ## through here too, so the two cannot drift apart.
  # Nim 2.0.2 leaves a ref ``result`` uninitialized when the proc raises
  # before assigning it, and the caller then destroys that garbage pointer.
  result = nil
  if rfCrlf in flags and rfLineMode notin flags:
    raise newException(RegexError, "rfCrlf requires rfLineMode")
  validateUtf8(pattern)
  p = initParser(pattern, flags)
  result = p.parseRegex()
  if rfSmartCase in flags and rfIgnoreCase notin flags and smartCaseFolds(p, result):
    flags.incl rfIgnoreCase
    p = initParser(pattern, flags)
    result = p.parseRegex()
  if not p.atEnd:
    raise newException(RegexError, "unexpected character at position " & $p.position)

proc hasUpperLiteral*(pattern: string, flags: RegexFlags = {}): bool =
  ## Whether ``pattern``, read as ``re(pattern, flags)`` reads it, writes out
  ## an uppercase character.  Literals and uppercase are counted as
  ## ``rfSmartCase`` counts them, which is ripgrep's rule: a character
  ## written as an escape (``\x41``, ``[\x41]``) counts, and only letters
  ## with the Unicode Uppercase property do, so a titlecase letter such as
  ## ``ǅ`` does not.  This is the half of the rule a front end with a rule
  ## of its own needs: one that folds a pattern with no uppercase letter
  ## even when it has no literal at all, where ``rfSmartCase`` keeps the
  ## case of one with no literal.  Raises ``RegexError`` when ``pattern``
  ## does not parse; one it answers for may still be one [re] rejects in a
  ## later check (an unknown group reference, for one).
  var flags = flags - {rfSmartCase}
  var p: Parser
  let ast = readPattern(pattern, flags, p)
  scanLiterals(p, ast).upper

proc re*(pattern: string, flags: RegexFlags = {}): Regex =
  ## Compile a reusable pattern. With ``rfCaptureGroup``, ordinary groups keep
  ## their numbers even when named groups exist, and numbered references stay
  ## available. This corresponds to Oniguruma's ``ONIG_OPTION_CAPTURE_GROUP``;
  ## without it, named groups retain Oniguruma's default capture behavior.
  var flags = flags
  var p: Parser
  var ast = readPattern(pattern, flags, p)
  p.validateLeadingOnlyPosition(ast)
  # Before anything else reads the tree, and before unnamed captures are
  # demoted into groups.  See [flattenLiteralGroups].  Skipped when the pattern
  # has no ``(?:...)`` at all.
  if p.sawPlainGroup:
    flattenLiteralGroups(ast)
  # A flag group spanning the whole pattern, ``(?i)RESULT`` or ``(?i:...)``,
  # is the pattern compiled under its flags: lift them, so the matcher starts
  # under them and every pass that keys on ``Regex.flags`` (the leaf gates,
  # the in-place answers) sees the body, not a group it would run in the
  # machine.  Plain groups and one-child sequences around it are looked
  # through, as [hasTopLevelFindLongest] does.  Not under a call, which may
  # run the whole pattern (``\g<0>``) from inside a group that turned a flag
  # back, nor past a grapheme mode, which is no flag.  ``rfExtended`` is
  # left as given: it only steers the parse, which is done, and
  # ``re(r.pattern, r.flags)`` has to parse the pattern the same way again.
  if not p.sawCall:
    var n = ast
    while n != nil:
      case n.kind
      of nkGroup:
        n = n.groupBody
      of nkConcat:
        if n.children.len != 1:
          break
        n = n.children[0]
      of nkFlagGroup:
        if n.flagBody == nil or n.graphemeMode != gmNone:
          break
        flags = (flags + (n.flagsOn - {rfExtended})) - (n.flagsOff - {rfExtended})
        n = n.flagBody
        ast = n
      else:
        break
  var namedCaptures = p.namedCaptures
  var captureCount = p.captureCount
  # Bare-name conditions, now that every group name is known.  One that
  # becomes a reference reads its group.
  if p.sawBareNameCondition and namedCaptures.len > 0:
    if resolveBareNameConditions(ast, namedCaptures):
      p.sawGroupRead = true
  # A bare name with no branch has to have been a reference (``(?(n))``).
  for (name, at) in p.branchlessNames:
    if not namedCaptures.hasGroupName(name):
      raise newException(RegexError, "invalid if-else syntax at position " & $at)
  # When named captures exist, demote unnamed captures to non-capturing groups
  # (Oniguruma default behavior: unnamed groups don't capture when named groups present)
  if namedCaptures.len > 0 and rfCaptureGroup notin flags:
    validateNoNumberedRefs(ast)
    var indexMap: Table[int, int]
    var newIdx = 0
    for i in 0 ..< namedCaptures.len:
      indexMap[namedCaptures[i][1]] = newIdx
      namedCaptures[i] = (namedCaptures[i][0], newIdx)
      inc newIdx
    captureCount = namedCaptures.len
    ast = demoteUnnamedCaptures(ast, indexMap)
  var bodies: seq[Node]
  var groupFlags: seq[RegexFlags]
  collectGroupBodies(ast, bodies, groupFlags, flags)
  # Validate that every numeric / named reference points to an existing group.
  validateNumericRefs(ast, captureCount, namedCaptures)
  # After the reference checks, which Oniguruma makes first too.
  var called: seq[bool]
  if p.sawCall:
    called = checkNeverEndingRecursion(ast, bodies, namedCaptures, p.sawGroupRead)
  # What a look-behind body may hold, and absent operators reached through
  # calls.  After the reference checks, as Oniguruma reports those while
  # parsing and this one while tuning: ``(?<!(a))\5`` is a bad reference there.
  var calledAbsent = newSeq[int8](bodies.len)
  validateLookbehinds(ast, bodies, namedCaptures, false, false, calledAbsent)
  # Merge consecutive literals into nkString nodes
  behindDepth = 0
  ast = mergeLiterals(ast)
  # Must run before any analysis that reads a quantifier's bounds or kind.
  normaliseInvertedRanges(ast)
  # Collapse a repeat over a repeat and write out an exact repeat of a
  # literal, as Oniguruma does while parsing and in ``tune_quant``.  Must run
  # before the look-behind reduction, which only sees a leading repeat over a
  # simple atom and so needs both shapes settled first.
  let folds = foldsAnywhere(ast, flags)
  tuneRepeats(ast, expand = not folds)
  # Pin a look-behind body's leading repeats to their lower bound, and drop or
  # divide the look-behinds Oniguruma does.  Runs before every pass that reads
  # bounds; a reduced body may become fixed-length.
  tuneLookBehinds(ast, namedCaptures, flags, p.sawGroupRead or p.sawCall)
  # On the tree's final shape, as what wraps a call is a flag group, which
  # the passes below record as a write.
  if p.sawCall and p.sawGraphemeMode:
    var modes: seq[GraphemeMode]
    collectGroupModes(ast, modes, gmNone)
    settleCallModes(ast, modes, namedCaptures, gmNone)
  # On the final tree, as a node rebuilt after it would read ``false``
  # (generalRunEnd checks the marks in a debug build).  Only a folding string
  # or literal reads them.
  if folds:
    markFoldedRuns(ast, false)
  # Must run on the final AST: ``mergeLiterals`` rebuilds nodes and would drop
  # the annotation.  Nodes default to ``quantBodyPure == false``, so a rewrite
  # added after this line stays safe (it just always snapshots).
  # And the repeats Oniguruma writes out as copies with no empty check: on the
  # tuned tree, and before ``annotateRepeats`` makes repeats possessive that
  # Oniguruma leaves greedy.  Not with a call (see [copiesOf]); only where a
  # repeat is of more than one leaf, which always consumes.
  var copies = initWalk(p.sawCompoundRepeat and not p.sawCall, flags)
  discard markQuantBodyPure(ast, copies)
  # Same rule: a node this pass never reaches keeps the flag save.
  discard markGroupBodyKeepsFlags(ast)
  # Same rule: a rebuilt capture would drop the mark.  Only a pattern holding
  # a call has a group a call can run.
  if called.len > 0:
    markCalledGroups(ast, called)
  # Same rule, and before ``annotateLookaroundBounds``: ``lengthBounds``
  # reads the flag.  A node this pass never reaches just scans.  Skipped when
  # the pattern has no ``(?~...)`` at all.
  if p.sawAbsent:
    markAbsents(ast)
  # ``p.currentFlags`` only carries the isolated ``(?L)`` spelling: scoped
  # groups restore ``p.flags`` on exit. A scoped ``(?L:...)`` that spans the
  # whole pattern is the same global option.  The loop above already lifted
  # it into ``flags`` unless the pattern holds a call or the group sits under
  # a grapheme mode; this walk catches those two, as it looks past both.
  let scopedLongest = hasTopLevelFindLongest(ast)
  let finalFlags =
    flags + (p.currentFlags * {rfFindLongest}) +
    (if scopedLongest: {rfFindLongest} else: {})
  # Re-collect group bodies after AST transformation, before the passes below
  # read them; none of those replaces a node.
  bodies = @[]
  groupFlags = @[]
  collectGroupBodies(ast, bodies, groupFlags, flags)
  # Same rule: must see the final AST.  Annotate under ``finalFlags``, the
  # flags the matcher starts from (``resetForRegex`` seeds ``ctx.flags`` from
  # ``regex.flags``), since an annotation is used only while the two agree.
  # Folding off, because both tracks are written for it.  After
  # ``markCalledGroups``, which names the groups whose end is a join.
  let noFold = not foldsCase(finalFlags)
  var followSets: seq[FollowSet]
  if noFold:
    followSets = annotateRepeats(ast, finalFlags, bodies, namedCaptures, called)
  annotateLookaroundBounds(ast, finalFlags)
  var firstCharCache: FirstCharCache = nil
  var levelBackrefs = false
  var masked = false ## Whether some alternation took an [AltMask].
  var isolated = false ## Whether a flag group with no body sits anywhere.
  annotateTree(
    ast,
    finalFlags + {rfIgnoreCase},
    finalFlags,
    firstCharCache,
    levelBackrefs,
    masked,
    isolated,
    # Folding off throughout, and no ``(?i)`` that could switch it on under a
    # trie the matcher already entered.
    not foldsCase(finalFlags) and altTriesUsable(ast),
  )
  if masked and isolated:
    clearSecondRows(ast)
  let leadRepeat = leadRepeatLeaf(ast, finalFlags)
  # ``leadRepeat`` includes the leaf test, so it replaces ``leadLeaf``.
  let leadLeaf =
    if leadRepeat != nil:
      nil
    else:
      leadFirstLeaf(ast, finalFlags)
  # The hint without the look-aheads first: whether it holds says whether
  # the byte the scan looks for is one the match consumes
  # ([requiredLiteral]).
  let consumedFirst = extractFirstChar(ast, finalFlags)
  var firstChar =
    if p.sawAhead:
      extractSearchFirstChar(ast, finalFlags)
    else:
      consumedFirst
  # The look-aheads only narrow a byte hint ([meetFirstChar]), so the scan's
  # bytes are then some of these.
  let firstConsumed = consumedFirst.kind in {fcByte, fcByteSet}
  var regionPath: seq[int32]
  var regionFolded = false
  var requiredByte = requiredByteRegion(
    ast, finalFlags, extractRequiredByte(ast, finalFlags), regionPath, regionFolded
  )
  let literalScan = hasLiteralPrefix(ast, finalFlags, pattern)
  let semiEnd = semiEndAnchored(ast)
  # [anchorDMax] parts from [maxByteLen] only over an absent operator.
  let semiEndDMax =
    if p.sawAbsent:
      anchorDMax(ast, finalFlags)
    else:
      maxByteLen(ast, finalFlags)
  # ``\z`` counts as anchored only where the jump can land: unbounded, the
  # scan would start where it does anyway, and ``semiEndAnchored`` turns off
  # the region and the look-behind skip ([searchScan]).  ``\Z`` keeps main's
  # rule; ``(?<=q)\w+\z`` searched without the skip took twice main's time.
  let endBuf = not semiEnd and semiEndDMax >= 0 and endBufAnchored(ast)
  let semiEndJump = semiEnd or endBuf
  # The string every match begins with, and without what an alternation's
  # branches share, which line mode does not read (``leadLit`` below).
  let leadStr = leadLiteral(ast, finalFlags, firstChar, true)
  let soloStr =
    if p.sawAlt and leadStr.kind == rlString and rfLineMode notin finalFlags:
      leadLiteral(ast, finalFlags, firstChar, false)
    else:
      leadStr
  var prefixBranched = false
  var prefix = matchPrefix(ast, finalFlags, firstChar, prefixBranched)
  # [matchPrefix] takes no ``fcByte`` hint, so ``prefix`` is nil here.
  if firstChar.kind == fcByte and
      (firstChar.byte in CommonLeads or firstChar.byte >= 0xC2'u8) and
      leadStr.kind != rlString:
    # One byte every match begins with, then a set: ``(?i):todo``.  Looked
    # for by ``memchr``, a common byte leaves an attempt at each, where the
    # buckets test the set after it too.  A string past the byte is left to
    # ``memchr`` and the pair scan ([leadLiteral], [lineLiteral]); most
    # grammar patterns begin with one, and are not walked again here.
    #
    # A lead byte past ASCII too: ``ByteWeight`` reads every such byte as
    # rare, but a script's lead byte leads most characters of its text.
    # ``Шерлок Холмс|Джон Уотсон|…`` (rebar's sherlock-ru) begins with
    # ``\xD0``, half the bytes of Russian text: 22 ms over its 1.5 MB by
    # ``memchr``, 1.5 by the buckets.
    let asSet = FirstCharInfo(kind: fcByteSet, bytes: {firstChar.byte})
    var branched = false
    let s = matchPrefix(ast, finalFlags, asSet, branched)
    if s != nil and s.shuffle != 0 and s.sets[1].card > 1:
      # A text may lack a lead byte past ASCII as wholly as another is made
      # of it, which no weight tells apart: ``memchr`` looks for it before
      # the buckets ([findBuckets]).
      if firstChar.byte >= 0xC2'u8:
        s.leadSkip = true
        s.lead = firstChar.byte
      firstChar = asSet
      prefix = s
      prefixBranched = branched
  orderPair(firstChar, finalFlags)
  var lineLit =
    if rfLineMode in finalFlags:
      lineLiteral(ast, finalFlags)
    else:
      RequiredLiteral()
  let lineTail =
    if rfLineMode in finalFlags:
      lineTailSet(ast, finalFlags)
    else:
      {}
  let prefixLines = prefix != nil and prefixPicksLines(prefix, lineLit, finalFlags)
  # The run is weighed against the prefix's own rate, its continuation bytes
  # counted.  Weighed with every byte after a lead byte instead, as runs were
  # tuned, ``(?i)license`` kept its ``cen`` run (65 ms over the GREP corpus,
  # 75 without it), but ``(?i)kick``, ``(?i)string``, ``(?i)filter`` and
  # ``(?i)select`` kept runs that took 102, 176, 235 and 113 ms where the
  # prefix takes 49, 129, 77 and 59.
  var lineRun = lineRun(ast, finalFlags, lineLit, prefix, prefixLines, prefixBranched)
  let leadScan = leadSetScan(firstChar, prefix)
  if regionFolded and prefix != nil and leadScan.runs > 0 and requiredByte.regionOk and
      scanRate(prefix) < weightShare({requiredByte.byte}):
    # Three conditions.  The region read a leaf under a fold flag: the prefix
    # scan reads a block at a time, where the region stops at every
    # occurrence of its byte, which in source text is often common
    # punctuation ``ByteWeight`` cannot tell from a rare byte.  Over the GREP
    # corpus ``(?i)import `` took 499 ms by its space and 65 by the prefix,
    # ``(?i)foo\(`` 114 and 55 (notes/GREP_WORKLOAD.md §3.24).  The byte
    # still rules out a subject.  A region that reads no folding leaf is never
    # dropped: so dropped, ``[tT][oO][dD][oO]:`` took 51 ms over the corpus
    # against 93, but over ``todo `` repeated and one ``todo:`` at the end
    # 12.5 ms against 0.015.  A fold only after the byte (``[tT][oO][dD][oO]:(?i:z)``) is not read.
    #
    # The scan reads the prefix: [searchScan] reads it only with
    # ``leadScan.runs``; without, as for ``[jq]ux(?i:[a-z])*=`` (a rare pair,
    # no buckets), the pair scan runs and the region keeps its skip.
    #
    # The prefix is rarer than the byte: otherwise the region and its chain
    # stay, as for ``[ab](?i:\s+)x?=``.  Dropped by the first two alone,
    # ``[ab]\s+x?=`` (prefix 0.0072, ``=`` 0.0019) took 110 ms over the corpus
    # against 143, but over lines each with an ``=`` and many ``a``/``b``
    # words 16 ms against 0.22.
    requiredByte.regionOk = false
    requiredByte.prefix = {}
  let leadAnchors = leadAnchorSet(ast, finalFlags)
  # What [lineTailLed] weighs the lines' ends against, whatever string is
  # taken below: by the string ``(?:the|thy).*\)$`` left the tail-led walk,
  # 20x slower over lines that hold ``th`` and ``)`` but do not end in ``)``.
  let tailRival = lineLit
  var lineByte = -1'i16
  if lineLit.kind == rlString and leadStr.str.len > lineLit.str.len and
      picksBetter(leadStr.str, lineLit.str):
    # [reqWalk] states one byte set for an alternation, not what its branches
    # share: ``self\.a|self\.b`` picks its lines by ``self.``, not by ``.``.
    # Not over a set, which [lineRun] has weighed its run against, nor over a
    # rare byte: ``(?:int|inf)\w*@`` keeps ``@``.
    #
    # A line still needs what the string takes the place of: a text may be
    # full of the string and lack the byte (``(?:the|thy).*\)`` over prose).
    # It lies past the string, which the match begins with.
    # One byte, unless the string holds it ([picksBetter]).
    if lineLit.str notin leadStr.str:
      lineByte = int16(uint8(lineLit.str[0]))
    lineLit = leadStr
  # The scan's, under ``rfLineMode`` too, where the scan inside each line
  # looks for it.  The hints below still get none in line mode, so their gates
  # weigh a whole-subject prefilter against the first byte's rate there, as
  # before this string reached line mode, and line mode's choices stay the
  # ones measured.  Given it, ``ab\s+(?i:todo)`` would weigh its fold string
  # against ``ab``'s rate and might refuse it; untried.
  # Where ``literalScan`` is false only the scan's second form
  # ([Regex.altScan]) and a candidate scan step past a hit inside a
  # character, and ``rfCrlf`` line mode has neither: it walks characters by
  # the first byte instead.
  let scanLead =
    if literalScan or rfCrlf notin finalFlags:
      leadStr
    else:
      RequiredLiteral()
  # Nor do they see what an alternation's branches share: ``in`` of
  # ``(?:in|int)\s+(?i:todo)`` weighs as rare by its bytes and stands in every
  # line, and would refuse the ``todo`` that rules the subject out.
  let leadLit =
    if rfLineMode in finalFlags or scanLead.kind != rlString:
      RequiredLiteral()
    else:
      soloStr
  var setRefused = false
  var requiredLit = requiredLiteral(
    ast, finalFlags, firstChar, firstConsumed, requiredByte, leadAnchors, semiEndJump,
    prefix, leadLit, setRefused,
  )
  # Only where [requiredLiteral] found a set and refused it as no rarer than
  # the first-byte scan's: every byte of a run is required, so a pattern with
  # a run has such a set, and the walk (+15.6% of the grammar patterns'
  # compile instructions run on every pattern without one) costs the rest
  # nothing.  Only over an alternation, whose branches' strings no string or
  # set states: elsewhere the string is taken.  Line mode has its own run
  # ([lineRun]).
  let reqRun =
    if setRefused and p.sawAlt and rfLineMode notin finalFlags and
        pattern.len <= RequiredRunMaxPattern:
      let share = startRate(firstChar, prefix, leadLit)
      if share >= RequiredRunMinShare:
        requiredRun(ast, finalFlags, share)
      else:
        nil
    else:
      nil
  if reqRun != nil:
    requiredLit = RequiredLiteral(kind: rlRun)
  var foldPrefix: set[uint8]
  var regionFold = foldRegion(
    ast, finalFlags, requiredByte, requiredLit, firstChar, prefix, leadLit, literalScan,
    foldPrefix,
  )
  if regionFold.kind == rlFoldString:
    # No byte to start from, or one the match may consume before the string:
    # the region starts from the string, and has no chain.
    requiredByte.regionOk = true
    requiredByte.prefix = foldPrefix
  var skipPrefix: set[uint8]
  var regionScan = leadSkipRegion(
    ast, finalFlags, requiredByte, regionFold, firstChar, prefix, leadLit, p.sawAhead,
    p.sawCall, firstCharCache, skipPrefix,
  )
  var setRegion = false
  when BlockScan:
    # Without the block scan no prefix scan or line run is taken either
    # ([matchPrefix], [lineRun]); the rates below were weighed on it.
    if regionScan == nil and requiredLit.kind == rlSet and not requiredByte.valid and
        regionFold.kind == rlNone:
      # Tested here: the call alone cost every pattern 40 instructions.
      regionScan = setRegionScan(
        ast, finalFlags, requiredLit, firstChar, prefix, leadLit, p.sawCall, skipPrefix
      )
      setRegion = regionScan != nil
  if regionScan != nil:
    # Nor a string: from what the leading repeats are followed by, or from
    # the required set ([setRegionScan]).  An empty ``rlSet``, a marker
    # only: read the scan, never ``set``.
    regionFold = RequiredLiteral(kind: rlSet)
    requiredByte.regionOk = true
    requiredByte.prefix = skipPrefix
    if setRegion and rfLineMode in finalFlags and lineRun == nil and not prefixLines and
        regionScan.len == 2 and lineLit.kind == rlSet and
        setWeight(lineLit.set) > PrefixMinWeight and
        prefixRate(regionScan) < weightShare(lineLit.set):
      # A required set's pair ([setRegionScan]) is in every matching line
      # too.  Weighed as no rarer than the set alone, not [PrefixGain]
      # times: the weights take its bytes apart, where a digit next to a
      # letter is rarer than a digit, which data files hold runs of.  Of the
      # GREP corpus's lines, ``[0-9]`` is in three in four, ``[a-z][0-9]``
      # in one in thirty (notes/GREP_WORKLOAD.md §3.30).  Not over a set
      # rare enough by itself ([PrefixMinWeight]), as [lineRun] refuses.
      lineRun = regionScan
  when not defined(release):
    # The tree is final here: the matcher reads these marks as they stand.
    if folds:
      doAssert foldMarksHold(ast, false),
        "a literal or string built after markFoldedRuns"
    # The search takes the region by ``regionFold`` and [findRegionFold] picks
    # its scan by ``regionScan``.
    doAssert (regionFold.kind == rlSet) == (regionScan != nil)
  # Oniguruma's loop for a string past the match start ([onigDistExact]),
  # where the scan's other forms step characters it would not: off where
  # ``literalScan`` takes the string at the start, under the modes and
  # anchors that fix the starts themselves, and over a pattern longer than
  # [DistExactMaxPattern].  Off too over a look-behind: the loop tries starts
  # inside the bytes a stray lead declares, where reni's look-behind reads
  # the bytes before the start and Oniguruma's steps back to the lead, so
  # ``(?<=.)[ab]xy`` on ``"\xE2\x82bxy"`` found 2..5 where Oniguruma, and the
  # character walk, find nothing.
  let distExact =
    if literalScan or semiEndJump or firstChar.kind == fcAnchorStart or
        finalFlags * {rfLineMode, rfFindLongest} != {} or
        pattern.len > DistExactMaxPattern or p.sawBehind:
      DistExact()
    else:
      var d = onigDistExact(ast, finalFlags)
      if d.bytes.len >= 2:
        (d.at, d.at2) = rareBytes(d.bytes)
      d.handoff = d.active and not holdsSearchBegin(ast)
      d
  let regionChain = regionChainOf(
    ast,
    finalFlags,
    requiredByte,
    regionPath,
    firstChar.kind != fcAnchorStart and not semiEndJump and not literalScan and
      regionFold.kind == rlNone,
  )
  # Read at run time, as the scan's width is: the tail scan costs twice as
  # much a byte without AVX2.  ``rfCrlf`` keeps the lead-led walk: a line
  # there may end in ``\r`` before its ``\n``, which the scan does not read.
  let lineTailScan =
    if lineTail != {} and rfCrlf notin finalFlags:
      let width =
        if shuffleWidth() == 32:
          32
        elif BlockScan:
          16
        else:
          0
      let tailBytes = lineTail - {uint8('\n')}
      if tailBytes != {} and
          lineTailLed(
            tailBytes,
            tailRival,
            requiredByte,
            firstChar,
            prefixLines,
            lineRun != nil,
            width,
          ):
        let sc = initByteSetScan(tailBytes)
        if sc.runs > 0:
          var r = new ByteSetScan
          r[] = sc
          r
        else:
          nil
      else:
        nil
    else:
      nil
  result = initRegex(
    pattern = pattern,
    ast = ast,
    flags = finalFlags,
    captureCount = captureCount,
    namedCaptures = namedCaptures,
    groupBodies = bodies,
    groupFlags = groupFlags,
    firstCharInfo = firstChar,
    literalScan = literalScan,
    requiredByte = requiredByte,
    requiredLit = requiredLit,
    lineLit = lineLit,
    semiEndAnchored = semiEndJump,
    semiEndBuf = endBuf,
    semiEndDMax = semiEndDMax,
    levelBackrefs = levelBackrefs,
    wholeCalled = called.len > 0 and called[0],
    leadRun =
      if rfFindLongest in finalFlags:
        # findLongest fails every start on purpose, so no skip applies.
        nil
      else:
        let q = leadRunOf(ast, finalFlags)
        if q != nil and leadRunSkipSafe(ast): q else: nil,
    leadLeaf = leadLeaf,
    leadAnchors = leadAnchors,
    leadRepeat = leadRepeat,
    leadBehind = leadBehindLiteral(ast, finalFlags),
    leadScan = leadScan,
    prefixScan = prefix,
    prefixLines = prefixLines,
    lineTail = lineTail,
    lineRun = lineRun,
    requiredRun = reqRun,
    leadLit = scanLead,
    # Under the conditions [searchScan] turns its region off on, no chain.
    regionChain = regionChain,
    regionFold = regionFold,
    regionScan = regionScan,
    leadIsLine =
      rfLineMode in finalFlags and scanLead.kind == rlString and lineRun == nil and
      not prefixLines and lineLit.kind == rlString and lineLit.str == scanLead.str,
    altScan =
      regionFold.kind != rlNone or scanLead.kind == rlString and not literalScan or
      distExact.active,
    distExact = distExact,
    lineEnd = lineEndFloor(ast, finalFlags, semiEndDMax),
    leadChain =
      if firstChar.kind == fcAnchorStart:
        nil
      else:
        leadChainOf(ast, finalFlags, regionChain, literalScan),
    lineTailScan = lineTailScan,
    lineByte = lineByte,
  )
  # After the constructor, which numbers the tree the table indexes.  Derived
  # under ``result.flags`` rather than ``finalFlags`` because the runtime
  # validity check is against the flags the ``Regex`` carries.
  result.setLeafGates(buildLeafGates(result.nodes, result.flags))
  result.setFollowSets(followSets)
  result.setSoleScan(soleScanOf(result))
  # Only a positive look-behind narrows the byte before, and only a candidate
  # scan that does not answer its start at once (``nextCandidateIntoCtx``) asks
  # for it.
  # With a ``leadBehind`` too, which compares a literal's first byte alone and
  # may stand down.  Under ``rfFindLongest`` too: every match needs it.
  if p.sawPosBehind and rfLineMode notin result.flags and result.candidateScan and
      akSearchBegin notin result.leadAnchors:
    result.setLeadPrev(leadPrevOf(result.ast, result.flags, result.firstCharInfo))
  # Same numbering; from ``result.flags`` for the same reason, since the
  # matcher's flags start there and move through the flag groups.
  result.setClassFolds(buildClassFolds(result.ast, result.nodes, result.flags))
  # Same numbering, same flags: an element names its leaf by ``NodeId``.
  buildSeqRuns(result.nodes, result.flags)
  # The flags every attempt starts from, as for the gates.
  markConcatAnswer(result.ast, result.flags)
  if result.leadChain != nil:
    result.leadChain.wholeSteps =
      chainWholeSteps(result.ast, result.flags, result.leadChain)
    # The search's region passes refused starts faster where it has one.
    # A literal scan steps one byte past a refusal whatever the chain
    # returns, so a far read there is thrown away and redone.
    result.leadChain.scanRuns =
      chainRunsOnly(result.leadChain[]) and
      not (result.requiredByte.valid and result.requiredByte.regionOk) and
      result.regionFold.kind == rlNone and not result.literalScan
    if result.leadChain.elems[0].min >= MinRunProbe and not result.literalScan:
      result.leadChain.minRun = minRunOf(result)
      result.leadChain.detour = true
      let sole = result.soleScan
      # Where it takes characters past ASCII, only from a minimum that counts
      # them: below it the read decides nothing at one, and is lost.
      if sole != nil and sole.qmin >= SoleRunProbe[sole.gap.runs > 0] and
          (result.leadChain.minRun.high == {} or sole.qmin >= MinRunCount) and
          result.leadChain.minRun.goOn and result.leadChain.minRun.accept == sole.accept:
        # It runs no attempt, and reads each byte a bounded number of times
        # whatever the minimum (back in a stride, then forward to count
        # characters or to find the run's end), so it looks for the whole
        # minimum, past ``LeadChainCounted`` too.
        new(sole.minRun)
        sole.minRun[] = result.leadChain.minRun[]
        sole.minRun.n = sole.qmin
  if scanLead.kind == rlString and not literalScan and requiredByte.valid and
      requiredByte.regionOk and regionFold.kind == rlNone and not distExact.active and
      char(requiredByte.byte) in scanLead.str:
    # Every hit of the lead string holds the byte, so its region rules out no
    # start the string does not, and cost each hit of ``(?:\bint|inf)\w*n``
    # two more ``memchr`` calls.  After the lead chain, whose choices were measured
    # with the region on.  ``dist_scan`` looks for another string and keeps it.
    result.dropByteRegion()
  # Same numbering: a repeat's frame names its body by ``NodeId``.  Oniguruma
  # skips it too when nothing reads a group.
  if p.sawGroupRead and captureCount > 0:
    result.markGroupReads(namedCaptures, captureCount)
  # Same numbering: the frame names the repeat by its body.
  # Left empty when ``checkedCopies`` drops every copy, as it does for most
  # bodies that can match empty: an empty table answers 0 at once.
  if copies.any:
    var byBody = newSeq[int8](result.nodes.len)
    var kept = false
    for node in result.nodes:
      if node != nil and node.kind == nkQuantifier and node.quantCopies > 0 and
          node.quantBody != nil:
        let n = checkedCopies(node, node.quantCopies)
        if n > 0:
          byBody[node.quantBody.id.int] = int8(n)
          kept = true
    if kept:
      result.setRepeatCopies(move byBody)
