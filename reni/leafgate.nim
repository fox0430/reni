## What a repeat entry needs to know about its body, as a function of the node
## and the flags alone.  ``compiler`` derives it once per pattern into
## ``Regex.leafGates``; ``engine`` reads that table, and falls back to these
## procedures where a scoped ``(?i:...)`` has moved the flags out from under
## it.  Its own module because neither of those two can import the other.

import std/unicode
import types, unicode_utils, byte_scan

proc classFoldsApply*(node: Node, flags: RegexFlags): bool {.inline.} =
  ## Whether multi-char folds can apply to a class: a positive bracket class
  ## under [foldsMultiChar].
  foldsMultiChar(flags) and node.bracketClass and not node.negated

proc singleWayLeaf*(node: Node, flags: RegexFlags): bool =
  ## Whether ``node`` matches at most one way. Single-way bodies allow greedy
  ## repeats as a forward scan (one int per rep); they also leave nothing
  ## behind but ``pos`` (no captures, ``\K``, or flags).
  case node.kind
  of nkCharType:
    true
  of nkString:
    # An empty string would repeat zero-width, which the general path handles
    # with a subloop of its own; every other string consumes what it matched.
    node.runes.len > 0
  of nkLiteral, nkEscapedLiteral:
    # The second way a literal can match is the multi-character fold, which
    # only exists under [foldsMultiChar], only for a character that has
    # one, and only outside a look-behind.
    let r = if node.kind == nkLiteral: node.rune else: node.escapedRune
    not foldsMultiChar(flags) or not hasMultiCharFold(r) or leafBehind(node)
  of nkCharClass:
    not classFoldsApply(node, flags)
  else:
    false

proc leafRunAccepts*(node: Node, flags: RegexFlags, accept: var set[uint8]): bool =
  ## The ASCII bytes ``node`` accepts under ``flags``, or false when no byte
  ## set decides it.  Grapheme mode changes none of them: it changes ``\X``,
  ## which no byte set decides anyway.  Gives what ``classAdvance`` and
  ## ``charTypeAdvance`` give on their ASCII fast paths, without the call.
  ## Nothing at or above 0x80 is ever admitted, so the run loop can test
  ## membership alone.
  case node.kind
  of nkCharClass:
    # ``classBitmapAnswers``'s gate, minus the ``b < 0x80`` half the loop holds.
    if not node.asciiSetOk or rfIgnoreCase in flags:
      return false
    accept =
      if node.negated:
        AllAsciiBytes - node.asciiSet
      else:
        node.asciiSet
    true
  of nkCharType:
    # ``\X`` runs as a cluster and ``\R`` can take two bytes, so neither is
    # one byte per repetition. Every other type reads the same below U+0080
    # whatever the ASCII-restriction flags say -- see ``buildAsciiCharTypeSets``.
    case node.charType
    of ctGraphemeCluster, ctNewlineSeq:
      false
    of ctDot:
      # The byte set ``charTypeAdvance``'s fast path reads ``rfMultiLine``
      # for, fixed for the repeat.
      accept =
        if rfMultiLine in flags:
          AllAsciiBytes
        else:
          AsciiCharTypeSets[ctDot]
      true
    else:
      accept = AsciiCharTypeSets[node.charType]
      true
  else:
    # A literal is single-way too, but a run of them is ``literalAdvance``'s
    # business.
    false

proc gateWorthy(node: Node): bool {.inline.} =
  ## Whether the derivations above can answer anything but false for ``node``.
  ## Every other kind -- a group, an alternation, the repeat entry itself --
  ## keeps the all-false slot the table starts with.
  node.kind in {nkCharType, nkString, nkLiteral, nkEscapedLiteral, nkCharClass}

proc buildLeafGates*(nodes: seq[Node], flags: RegexFlags): seq[LeafGate] =
  ## One ``LeafGate`` per slot of ``nodes``, derived under ``flags``.  Slot 0
  ## is reserved and stays all-false, as does every slot [gateWorthy] turns
  ## down; all-false only ever costs a reader speed.
  result = newSeq[LeafGate](nodes.len)
  for i in 1 ..< nodes.len:
    let node {.cursor.} = nodes[i]
    if not gateWorthy(node):
      continue
    # In place: a ``LeafGate`` holds a ``ref``, so moving one in from a local
    # costs a destroy check and a reset each.
    result[i].singleWay = singleWayLeaf(node, flags)
    result[i].runnable = leafRunAccepts(node, flags, result[i].accept)

proc soleScanOf*(r: Regex): SoleScan =
  ## ``r``'s [SoleScan], or nil: the pattern is a greedy repeat, taken at
  ## least once, of a leaf whose [LeafGate] is single-way and runnable, as
  ## the engine's ``matchNode`` answers it with ``soleRunAnswer``.  Such a
  ## repeat reads one character a repetition (the runnable kinds are classes
  ## and types other than ``\X`` and ``\R``), so a run is the same run from
  ## any start inside it.  Not under ``(?L)``, whose scan fails every start
  ## on purpose, nor under line mode or ``altScan``, which ``scanNext``
  ## routes elsewhere first.  A leaf that takes no ASCII byte
  ## (``\p{Han}``) is read through its [WideMemo].  Read after the gates are
  ## built.
  let ast {.cursor.} = r.ast
  if ast == nil or ast.kind != nkQuantifier or ast.quantKind != qkGreedy or
      ast.quantMin < 1:
    return nil
  if r.flags * {rfFindLongest, rfLineMode} != {} or r.altScan or r.wholeCalled:
    return nil
  let id = ast.quantBody.id.int
  if id <= 0 or id >= r.leafGates.len:
    return nil
  if not r.leafGates[id].singleWay or not r.leafGates[id].runnable:
    return nil
  result = SoleScan(
    accept: r.leafGates[id].accept,
    qmin: ast.quantMin,
    qmax: ast.quantMax,
    leaf: id,
    gapSet: r.leafGates[id].accept + {0x80'u8 .. 0xFF'u8},
  )
  # The search's own choice for its lead set, whose heavy sets (``\w``) are
  # met within a few bytes, where a call costs more than the bytes.
  if r.leadScan.runs > 0:
    result.gap = initByteSetScan(result.gapSet)

proc foldSourceMask(node: Node, flags: RegexFlags): uint32 =
  ## Bit ``i`` set for each source ``MultiCharFolds[i]`` class ``node``
  ## holds, by the membership test ``classWays`` asks of the atoms where no
  ## [ClassFold] stands, or 0 where [classFoldsApply] rules them all out.
  if not classFoldsApply(node, flags):
    return
  for i, f in MultiCharFolds:
    let src = Rune(f.source)
    for atom in node.atoms:
      if matchCcAtomWithFold(src, atom, flags):
        result = result or (1'u32 shl i)
        break

proc classExpansionHeadless*(node: Node, flags: RegexFlags): bool =
  ## Whether class ``node`` holds a source ``MultiCharFolds[i]`` (by
  ## [foldSourceMask]) but not, as one character, the first character of its
  ## expansion.  Only such a class has a run whose end depends on where it
  ## started.  Otherwise its plain one-char run covers every character a
  ## fold way could start at: possessive tries the one-char way first and
  ## never needs an expansion, and greedy reaches every position inside the
  ## plain run from the run's first start, so a later start's expansions are
  ## a subset of the first one's.  ``[ßx]`` eats "ss" only in pairs;
  ## ``[a-zß]`` and ``[\w]`` hold ``s``.
  let mask = foldSourceMask(node, flags)
  if mask == 0:
    return false
  for i, f in MultiCharFolds:
    if (mask and (1'u32 shl i)) == 0:
      continue
    var held = false
    for atom in node.atoms:
      if matchCcAtomWithFold(Rune(f.expansion[0]), atom, flags):
        held = true
        break
    if not held:
      return true
  false

proc classHoldsFoldSource*(node: Node, flags: RegexFlags): bool =
  ## Whether class ``node`` holds a character with a multi-character fold
  ## under ``flags``: any of [AllMultiCharFoldSources], not only those the
  ## matcher expands.  Oniguruma's parser makes such a class an alternation
  ## of the class and each fold's string.  Asks the atoms, so it answers on
  ## the parser's node, before the compiler sets ``asciiSet``.
  if not classFoldsApply(node, flags):
    return false
  for (first, last) in AllMultiCharFoldSources:
    for cp in first .. last:
      for atom in node.atoms:
        if matchCcAtomWithFold(Rune(cp), atom, flags):
          return true
  false

proc classFoldExhaustive(node: Node, flags: RegexFlags): ClassFold =
  ## [ClassFold] of class ``node`` under ``flags``.  Each answer runs the
  ## matcher's own test: ``classHasByte``'s atom walk for every byte below
  ## 0x80, and [foldSourceMask] for the sources.  [classFoldOf] answers from
  ## it where its shortcut does not reach, and the tests hold the shortcut to
  ## it.
  result = ClassFold(flags: flags, derived: true)
  for b in 0'u8 .. 0x7F'u8:
    let r = Rune(int32(b))
    for atom in node.atoms:
      if (
        if node.bracketClass:
          matchCcAtomWithFold(r, atom, flags)
        else:
          matchCcAtom(r, atom, flags)
      ):
        result.ascii.incl b
        break
  result.folds = foldSourceMask(node, flags)

type FoldSourceRunes = object
  runes: array[4, int32] ## The source first, then what shares its fold.
  len: int

proc foldSourceRunesOf(): array[MultiCharFolds.len, FoldSourceRunes] =
  ## Each source in ``MultiCharFolds`` with the code points sharing its
  ## simple case fold.
  for i, f in MultiCharFolds:
    result[i].runes[0] = f.source
    result[i].len = 1
    for v in caseFoldVariants(Rune(f.source)):
      doAssert int32(v) >= 0x80, "a fold source shares its fold with ASCII"
      if int32(v) != f.source:
        result[i].runes[result[i].len] = int32(v)
        inc result[i].len

const FoldSourceRunesTable = foldSourceRunesOf()

proc decodeLeads(cp: int32): set[uint8] =
  ## Every byte leading a sequence [decodeAt] reads as the non-ASCII ``cp``:
  ## it masks the lead's payload bits and checks neither the continuation
  ## bytes nor overlong forms.
  for b in 0'i32 .. 255'i32:
    let n = encLen(uint8(b))
    if n > 1 and cp shr (6 * (n - 1)) == (b and (0x7F'i32 shr n)):
      result.incl uint8(b)

static:
  # [extractFirstChar] lets a ``(?i)`` string start where one subject
  # character matches its first two at once, at the bytes
  # [foldPairSourceLeads] names, and its ``s`` / ``k`` hint adds the
  # [readLeadBytes] of ``ſ`` / ``K`` (the fold classes the check below holds
  # to those two).  For every spelling of an expansion's first two that the
  # matcher compares equal to it (a shared simple case fold), every byte that
  # leads a subject character read as the expansion's source must be named,
  # or the scan would pass the match over.  A non-ASCII first character takes
  # a ``(?i)`` hint only where its fold class matches it alone
  # ([foldsPlainly]): the lead bytes of every spelling, overlong forms
  # included ([foldClassLeads]), checked below.
  for cp in [0x017F'i32, 0x212A'i32]:
    doAssert readLeadBytes(cp) == decodeLeads(cp), "a lenient form is no hint"
  # ``foldClassLeads`` and the prefix of a ``(?i)`` character past ASCII
  # read [readLeadBytes] for any code point: the two agree on each side of
  # every length's and every overlong form's bound.
  for cp in [
    0x80'i32, 0x7FF, 0x800, 0xFFF, 0x1000, 0xFFFF, 0x10000, 0x3FFFF, 0x40000, 0x10FFFF
  ]:
    doAssert readLeadBytes(cp) == decodeLeads(cp), "a lead byte is no hint"
  for i, f in MultiCharFolds:
    var need: set[uint8]
    for k in 0 ..< FoldSourceRunesTable[i].len:
      let leads = decodeLeads(FoldSourceRunesTable[i].runes[k])
      doAssert readLeadBytes(FoldSourceRunesTable[i].runes[k]) == leads,
        "a lenient form of a fold source is no hint"
      need = need + leads
    for v0 in caseFoldVariants(Rune(f.expansion[0])):
      if int32(v0) >= 0x80:
        continue
      for v1 in caseFoldVariants(Rune(f.expansion[1])):
        doAssert need <= foldPairSourceLeads(v0, v1),
          "a fold source's lead byte is no hint"

static:
  # [classFoldOf]'s ASCII half rests on this: the simple fold class of an
  # ASCII byte is its case pair, plus K (U+212A) for k and ſ (U+017F) for s.
  for b in 0'i32 .. 0x7F'i32:
    var want = @[b]
    if b >= ord('a') and b <= ord('z'):
      want.add b - 32
    elif b >= ord('A') and b <= ord('Z'):
      want.add b + 32
    if b == ord('k') or b == ord('K'):
      want.add 0x212A
    elif b == ord('s') or b == ord('S'):
      want.add 0x017F
    var got: seq[int32]
    for v in caseFoldVariants(Rune(b)):
      got.add int32(v)
    for w in want:
      doAssert w in got, "the fold class of byte " & $b & " moved"
    doAssert got.len == want.len, "the fold class of byte " & $b & " moved"

proc foldsByClosure(node: Node): bool =
  ## Whether ``node`` accepts a character under ``(?i)`` exactly when some
  ## character of its fold class is a plain member, with ``asciiSet`` exact
  ## for the plain members below U+0080.  Every atom kind but two folds that
  ## way inside ``[...]``: a literal and a range fold themselves, and
  ## ``matchCcAtomWithFold`` tries every variant on the rest, none of which
  ## reads ``rfIgnoreCase``.  A nested class and an intersection fold their
  ## parts one by one, under a negation of their own.
  if not node.bracketClass or not node.asciiSetOk:
    return false
  for atom in node.atoms:
    if atom.kind in {ccNestedClass, ccIntersection}:
      return false
  true

proc plainMember(node: Node, r: Rune, flags: RegexFlags): bool =
  ## Whether an atom of ``node`` accepts ``r`` under ``flags``, which hold
  ## no case folding.
  for atom in node.atoms:
    if matchCcAtom(r, atom, flags):
      return true
  false

proc classFoldOf(node: Node, flags: RegexFlags): ClassFold =
  ## [classFoldExhaustive]'s answer, read off ``asciiSet`` where
  ## [foldsByClosure] holds instead of asking every atom about every byte.
  ## That walk re-folds each byte for each atom and doubled ``re()`` on
  ## ``(?i)[a-z]``; this asks the atoms about two dozen characters, and
  ## only for a class that reaches above U+007F.
  if not foldsByClosure(node):
    return classFoldExhaustive(node, flags)
  result = ClassFold(flags: flags, derived: true, ascii: node.asciiSet)
  for c in uint8('a') .. uint8('z'):
    if c in node.asciiSet or (c - 32) in node.asciiSet:
      result.ascii.incl c
      result.ascii.incl c - 32
  # Everything left to ask about is above U+007F.
  if not atomsReachNonAscii(node.atoms):
    return
  let plain = flags - {rfIgnoreCase, rfIgnoreCaseAscii}
  # ``(?I)`` folds nothing above U+007F: no byte reaches K or ſ, and no fold
  # source expands ([classFoldsApply]).
  if rfIgnoreCaseAscii in flags:
    return
  if plainMember(node, Rune(0x212A), plain):
    result.ascii.incl uint8('k')
    result.ascii.incl uint8('K')
  if plainMember(node, Rune(0x017F), plain):
    result.ascii.incl uint8('s')
    result.ascii.incl uint8('S')
  if not classFoldsApply(node, flags):
    return
  for i, src in FoldSourceRunesTable:
    for k in 0 ..< src.len:
      if plainMember(node, Rune(src.runes[k]), plain):
        result.folds = result.folds or (1'u32 shl i)
        break

proc deriveClassFolds(node: Node, flags: RegexFlags, folds: var seq[ClassFold]) =
  ## Fill ``folds`` for every class under ``node`` read under ``(?i)``,
  ## tracking flags as ``annotateLookaroundBounds`` does.
  if node == nil:
    return
  case node.kind
  of nkCharClass:
    if rfIgnoreCase in flags:
      folds[node.id.int] = classFoldOf(node, flags)
  of nkConcat:
    var current = flags
    for child in node.children.view:
      # A bare flag group applies to the rest of the concat.
      if child.kind == nkFlagGroup and child.flagBody == nil:
        current = current + child.flagsOn - child.flagsOff
        continue
      deriveClassFolds(child, current, folds)
  of nkFlagGroup:
    if node.flagBody != nil:
      deriveClassFolds(node.flagBody, flags + node.flagsOn - node.flagsOff, folds)
  else:
    for child in node.childNodes:
      deriveClassFolds(child, flags, folds)

proc buildClassFolds*(ast: Node, nodes: seq[Node], flags: RegexFlags): seq[ClassFold] =
  ## One [ClassFold] slot per slot of ``nodes``, filled for each class read
  ## under ``(?i)``; empty when there is none, so a pattern without one
  ## carries no table.
  # Only ``flags`` and a flag group's ``flagsOn`` put ``(?i)`` in force, so
  # one pass over the flat table turns a pattern without it away before the
  # walk.  The walk and the table it fills cost about 1% of compiling the
  # grammar corpus, where nineteen patterns in twenty hold no ``(?i)`` class.
  var foldOn = rfIgnoreCase in flags
  var anyClass = false
  for i in 1 ..< nodes.len:
    let node {.cursor.} = nodes[i]
    case node.kind
    of nkCharClass:
      anyClass = true
    of nkFlagGroup:
      if rfIgnoreCase in node.flagsOn:
        foldOn = true
    else:
      discard
    if foldOn and anyClass:
      break
  if not (foldOn and anyClass):
    return
  result = newSeq[ClassFold](nodes.len)
  deriveClassFolds(ast, flags, result)
  for f in result:
    if f.derived:
      return
  result.setLen(0)

const MaxSeqRunElems* = 8
  ## Ceiling so the matcher copies elements onto its frame.  Eight covers
  ## every shape the corpus holds (the widest is two).

proc seqRunPassThrough*(node: Node): Node =
  ## Groups the matcher steps straight into.  A capture is not one: it writes
  ## a span per iteration.  Only one around the whole body is let through,
  ## by [seqRunBody].
  result = node
  while result != nil and result.kind == nkGroup and result.groupBodyKeepsFlags:
    result = result.groupBody

proc seqRunCapture*(node: Node): Node =
  ## The capture that holds repeat ``node``'s whole body, as in ``(A+B+){3}``,
  ## or nil.  It writes the last iteration's span, which the matcher reads
  ## off the run's positions.  Not a group a call can run (a call level opens
  ## with it) nor one that switches flags; the matcher refuses the rest
  ## (``Regex.opensUnset``, close records) where it reads the shape.
  let g {.cursor.} = seqRunPassThrough(node.quantBody)
  if g == nil:
    return nil
  case g.kind
  of nkCapture:
    if g.captureBodyKeepsFlags and not g.captureCalled:
      return g
  of nkNamedCapture:
    if g.namedCaptureBodyKeepsFlags and not g.namedCaptureCalled:
      return g
  else:
    discard
  nil

proc seqRunBody(node: Node): Node =
  ## Repeat ``node``'s body past the groups and the one capture
  ## ([seqRunCapture]) a sequence of runs steps through.
  let c {.cursor.} = seqRunCapture(node)
  if c == nil:
    seqRunPassThrough(node.quantBody)
  elif c.kind == nkCapture:
    seqRunPassThrough(c.captureBody)
  else:
    seqRunPassThrough(c.namedCaptureBody)

proc seqRunShape*(
    node: Node, elems: var array[MaxSeqRunElems, SeqRunElem], cap: var int32
): int =
  ## Elements of ``node``'s body as a sequence of leaf runs, or 0 where it
  ## is not one in shape.  Structure only; what each leaf accepts is
  ## ``Node.quantSeqOk``'s business.  ``cap`` is the group (1-based) of the
  ## [seqRunCapture] around the body, or 0.
  let c {.cursor.} = seqRunCapture(node)
  cap =
    if c == nil:
      0'i32
    elif c.kind == nkCapture:
      int32(c.captureIndex + 1)
    else:
      int32(c.namedCaptureIndex + 1)
  let body {.cursor.} = seqRunBody(node)
  if body == nil or body.kind != nkConcat:
    return 0
  let k = body.children.len
  if k < 2 or k > MaxSeqRunElems:
    return 0
  for j in 0 ..< k:
    let child {.cursor.} = seqRunPassThrough(body.children[j])
    if child == nil:
      return 0
    var leaf {.cursor.} = child
    var emin = 1
    var emax = 1
    var poss = false
    if child.kind == nkQuantifier:
      # Lazy hands repetitions back in the other order; the walk does not.
      if child.quantKind notin {qkGreedy, qkPossessive}:
        return 0
      poss = child.quantKind == qkPossessive
      emin = child.quantMin
      emax = child.quantMax
      leaf = seqRunPassThrough(child.quantBody)
      if leaf == nil:
        return 0
    elems[j] = SeqRunElem(
      elem: child.id, leaf: leaf.id, emin: int32(emin), emax: int32(emax), eposs: poss
    )
  k

proc buildSeqRuns*(nodes: seq[Node], flags: RegexFlags) =
  ## Raise ``Node.quantSeqOk`` on every greedy repeat whose body is a
  ## sequence of leaf runs under ``flags``.  Needs the numbered tree:
  ## [seqRunShape] names nodes by [NodeId].  At least two elements (one
  ## is the leaf-run scan already), and one must consume so an iteration
  ## moves.
  var elems: array[MaxSeqRunElems, SeqRunElem]
  var cap: int32
  for i in 1 ..< nodes.len:
    let node {.cursor.} = nodes[i]
    if node.kind != nkQuantifier or node.quantKind != qkGreedy:
      continue
    let k = seqRunShape(node, elems, cap)
    if k == 0:
      continue
    var ok = true
    var consumes = false
    for j in 0 ..< k:
      let leaf {.cursor.} = nodes[elems[j].leaf.int]
      var accept: set[uint8]
      if elems[j].emin < 0 or not singleWayLeaf(leaf, flags) or
          not leafRunAccepts(leaf, flags, accept):
        ok = false
        break
      if elems[j].emin >= 1:
        consumes = true
    node.quantSeqOk = ok and consumes

const ConcatAnswerAnchors = {
  akLineBegin, akLineEnd, akStringBegin, akStringEnd, akStringEndOrNewline,
  akWordBoundary, akNotWordBoundary, akWordBegin, akWordEnd,
}
  ## The anchors ``concatAnswer`` admits: tests of the position alone, which
  ## write nothing (not ``\K``) and read no grapheme mode.

proc concatItem(child: Node, cap: var int, wraps: var int): Node =
  ## The item [concatAnswer] runs for ``child`` of a sequence: ``child`` past
  ## the groups the matcher steps straight into (``groupBodyKeepsFlags``)
  ## and at most one capture, or nil where a wrapper is not one of those.
  ## ``cap`` is the capture's slot (1-based), or -1; ``wraps`` counts the
  ## wrappers, one step each, as the machine charges on entering them.  A
  ## capture a call can run is refused: a call level opens with it.
  cap = -1
  wraps = 0
  result = child
  while result != nil:
    case result.kind
    of nkGroup:
      if not result.groupBodyKeepsFlags:
        return nil
      result = result.groupBody
    of nkCapture:
      if cap >= 0 or not result.captureBodyKeepsFlags or result.captureCalled:
        return nil
      cap = result.captureIndex + 1
      result = result.captureBody
    of nkNamedCapture:
      if cap >= 0 or not result.namedCaptureBodyKeepsFlags or result.namedCaptureCalled:
        return nil
      cap = result.namedCaptureIndex + 1
      result = result.namedCaptureBody
    else:
      return
    inc wraps

proc markConcatAnswer*(ast: Node, flags: RegexFlags) =
  ## Raise ``Node.concatAnswer`` on ``ast`` when it is a sequence every item
  ## of which the matcher answers in place, under ``flags``: an anchor of
  ## ``ConcatAnswerAnchors``, a look-ahead whose body is one leaf, a
  ## single-way leaf, or a greedy, possessive or lazy repeat of one.  At most
  ## one repeat leaves a choice: a greedy one, or a lazy one the machine
  ## would scan ([lazyScanAdvance]: a next leaf, no fold).  After it come
  ## only the items whose failure it can answer by handing a repetition
  ## back or taking one more: single-way leaves, anchors, possessive
  ## repeats, and a greedy repeat that ends the pattern (``.*=.*``), whose
  ## longest run nothing after it can refuse.  Not ``\B`` or
  ## ``\<``, which fail at the end of every run of word characters and give
  ## back what the machine would not (``\w+\B`` 1.8x main).
  ##
  ## A leaf or a repeat may sit inside groups and one capture
  ## ([concatItem]), which ``concatAnswer`` writes the span of; anchors and
  ## look-aheads may not.  No item can refer back or call, so nothing reads
  ## a capture before the match ends (``Regex.opensUnset``, close records).
  if ast == nil or ast.kind != nkConcat or ast.children.len < 2:
    return
  const Leaves = {nkString, nkLiteral, nkEscapedLiteral, nkCharClass, nkCharType}
  let folds = foldsCase(flags)
  var afterChoice = false
  var wrapped = false
  let last {.cursor.} = ast.children[^1]
  for outer in ast.children.view:
    var cap, wraps: int
    let child {.cursor.} = concatItem(outer, cap, wraps)
    if child == nil or wraps > 0 and child.kind notin Leaves + {nkQuantifier}:
      return
    wrapped = wrapped or wraps > 0
    case child.kind
    of nkAnchor:
      if child.anchor notin ConcatAnswerAnchors or
          afterChoice and child.anchor in {akNotWordBoundary, akWordBegin}:
        return
    of nkLookaround:
      if afterChoice or child.lookKind notin {lkAhead, lkNegAhead} or
          child.lookBody == nil or child.lookBody.kind notin Leaves:
        return
    of Leaves:
      if not singleWayLeaf(child, flags):
        return
    of nkQuantifier:
      let body {.cursor.} = child.quantBody
      if body == nil or body.kind notin Leaves or not singleWayLeaf(body, flags):
        return
      if afterChoice:
        # Its longest run is its only answer: a possessive one's always, a
        # greedy one's when it ends the pattern, since nothing after it can
        # refuse that run.  The choice before it answers its failure.
        if child.quantKind == qkPossessive or
            child.quantKind == qkGreedy and outer == last:
          continue
        return
      case child.quantKind
      of qkGreedy:
        afterChoice = true
      of qkLazy:
        let next {.cursor.} = child.quantNextLeaf
        if folds or next == nil or not singleWayLeaf(next, flags):
          return
        afterChoice = true
      of qkPossessive:
        discard
    else:
      return
  ast.concatAnswer = true
  ast.concatWrapped = wrapped
