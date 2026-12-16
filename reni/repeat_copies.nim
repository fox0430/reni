## Which iterations of a repeat Oniguruma runs with no empty check.
##
## Oniguruma writes a small repeat out as copies of its body rather than as a
## loop (``compile_quantifier_node``, 6.9.10): an infinite repeat's ``lower``
## required iterations when ``tlen * lower <= 10`` (so ``lower == 1`` copies
## only a body of at most 10; a longer one jumps into the checked loop), and
## every iteration of a bounded greedy one when ``(tlen + 1) * upper <= 10``,
## ``tlen`` being the body's compiled length in operations
## (``compile_length_tree``) and 10 ``QUANTIFIER_EXPAND_LIMIT_SIZE``.  A copy
## carries no ``OP_EMPTY_CHECK``, so an iteration that matched empty there does
## not stop the repeat: ``(?:^.*){2}`` on ``ab`` runs its second ``^.*`` after
## the first gave everything back, and matches ``0..2``.  A longer body loops
## under ``OP_REPEAT`` with the check on every iteration, as reni's matcher
## checks every one.
##
## [copiesOf] works out an upper bound of ``tlen`` on reni's tree, which
## ``tuneRepeats`` and ``tuneLookBehinds`` have brought to the shape Oniguruma
## compiles, and the iterations a repeat's copies cover where the bound
## settles the form.  Where it does not -- a ``(?i)`` string that may expand
## a multi-character fold, an absent operator, a look-behind of variable
## length, anything this module does not size -- the bound is [Unsized] and
## the repeat keeps the check on every iteration, as before.  So the answer
## only ever moves to Oniguruma's.  The compiler asks on the walk
## ``markQuantBodyPure`` makes anyway.
##
## Not for a pattern holding a call: a called capture compiles to three more
## operations than one only written, which this module does not count.
##
## Its own module, compile-time code only, out of ``compiler``'s and
## ``engine``'s translation units.

import std/[strutils, unicode]
import types
from unicode_utils import caseFoldVariants

const
  ExpandLimit = 10 ## Oniguruma's ``QUANTIFIER_EXPAND_LIMIT_SIZE``.
  Unsized = ExpandLimit + 1
    ## A length past the limit, or one this module does not bound: either
    ## way no form decision rests on it.  Absorbing: everything holding such
    ## a node is at least as long, but for ``X{0}``, which compiles to nothing.

const FoldFlags = {rfIgnoreCase, rfIgnoreCaseAscii, rfSimpleCaseFold}

type Walk* = object ## What a repeat's body is sized under.  [initWalk] makes one.
  on*: bool ## Some repeat may be copied: the pattern has one over more than a leaf.
  flags: RegexFlags
    ## The folding flags in effect where the walk stands: the caller steps
    ## through each flag group's scope with [enterFlags] / [leaveFlags], as
    ## the sizing does below it.
  any*: bool ## Some repeat got a count.

proc initWalk*(on: bool, flags: RegexFlags): Walk =
  ## ``flags``: the pattern's own, which hold outside every flag group.
  Walk(on: on, flags: flags * FoldFlags)

proc folding(w: Walk): bool {.inline.} =
  ## A string or literal here is compiled under ``(?i)``, with or without
  ## ``(?I)`` narrowing it: ``(?I)`` alone folds nothing.
  foldsCase(w.flags)

proc oneForOne(w: Walk): bool {.inline.} =
  ## ``(?i)`` here folds one character for one (``rfSimpleCaseFold``), as
  ## Oniguruma's does without ``INTERNAL_ONIGENC_CASE_FOLD_MULTI_CHAR``: no
  ## letter pair expands, and ``unravel_case_fold_string`` makes a character
  ## past ASCII a class of its case variants or leaves it in a string, one
  ## operation at most either way.
  foldsAboveAscii(w.flags) and not foldsMultiChar(w.flags)

proc enterFlags*(w: var Walk, node: Node): RegexFlags {.inline.} =
  ## Step into flag group ``node``'s scope; returns what [leaveFlags] restores.
  result = w.flags
  w.flags = (w.flags + node.flagsOn - node.flagsOff) * FoldFlags

proc leaveFlags*(w: var Walk, saved: RegexFlags) {.inline.} =
  w.flags = saved

proc add(a, b: int): int {.inline.} =
  min(a + b, Unsized)

proc bare(node: Node): Node =
  ## ``node`` without the ``(?:...)`` and one-child concatenations around it,
  ## none of which Oniguruma's tree has.
  result = node
  while result != nil:
    if result.kind == nkGroup:
      result = result.groupBody
    elif result.kind == nkConcat and result.children.len == 1:
      result = result.children[0]
    else:
      break

proc surelyConsumes*(node: Node): bool =
  ## Whether every match of ``node`` consumes a character: Oniguruma's
  ## ``node_min_byte_len`` is then above 0, so a repeat over it has no empty
  ## check to compile.  False where unsure, which costs the bound the check's
  ## two operations.
  if node == nil:
    return false
  case node.kind
  of nkLiteral, nkEscapedLiteral, nkCharClass, nkCharType:
    true
  of nkString:
    node.runes.len > 0
  of nkConcat:
    for i in 0 ..< node.children.len:
      if surelyConsumes(node.children[i]):
        return true
    false
  of nkAlternation:
    if node.alternatives.len == 0:
      return false
    for i in 0 ..< node.alternatives.len:
      if not surelyConsumes(node.alternatives[i]):
        return false
    true
  of nkQuantifier:
    node.quantMin >= 1 and surelyConsumes(node.quantBody)
  of nkCapture:
    surelyConsumes(node.captureBody)
  of nkNamedCapture:
    surelyConsumes(node.namedCaptureBody)
  of nkGroup:
    surelyConsumes(node.groupBody)
  of nkFlagGroup:
    surelyConsumes(node.flagBody)
  of nkAtomicGroup:
    surelyConsumes(node.atomicBody)
  else:
    false

proc freelyNullable(node: Node): bool =
  ## Whether ``node`` can match empty wherever it is tried, whatever the
  ## subject: an empty way through it that reads no character, no position
  ## and nothing a commit could cut.  False where unsure.  An atomic group or
  ## possessive repeat may commit to a non-empty way, so neither counts.
  if node == nil:
    return true
  case node.kind
  of nkString:
    node.runes.len == 0
  of nkConcat:
    for i in 0 ..< node.children.len:
      if not freelyNullable(node.children[i]):
        return false
    true
  of nkAlternation:
    for i in 0 ..< node.alternatives.len:
      if freelyNullable(node.alternatives[i]):
        return true
    false
  of nkQuantifier:
    node.quantKind != qkPossessive and
      (node.quantMin == 0 or freelyNullable(node.quantBody))
  of nkGroup:
    freelyNullable(node.groupBody)
  else:
    false

proc hasCaseVariant(r: Rune): bool =
  ## Whether another character shares ``r``'s simple case fold by a C
  ## mapping of CaseFolding.txt: Oniguruma's ``unravel_case_fold_string``
  ## leaves ``r`` in its string otherwise.  Without multi-character folds it
  ## drops the S mappings too, and those pair fold sources only (``ß`` and
  ## ``ẞ``, ``ᾳ`` and ``ᾼ``): a fold source ([foldSource]) has
  ## no variant there.
  if foldSource(r):
    return false
  var n = 0
  for _ in caseFoldVariants(r):
    inc n
  n > 1

proc foldSplits(runes: openArray[Rune], oneForOne: bool): bool =
  ## Whether Oniguruma's ``unravel_case_fold_string`` turns this folded
  ## string into a list: it gives every ASCII letter a class of its own, so a
  ## string of two characters or more holding one is no longer a string
  ## (``(?i)bc``, ``(?i)b1``); ``(?i)12`` stays one.  Folded one for one
  ## ([oneForOne]) so does a character past ASCII with a case variant
  ## (``(?i)é1``; not ``(?i)日1``).
  if runes.len < 2:
    return false
  for r in runes:
    if r.int32 >= 0x80:
      if oneForOne and hasCaseVariant(r):
        return true
    elif char(r.int32) in {'a' .. 'z', 'A' .. 'Z'}:
      return true
  false

proc strictReal(node: Node, folding: bool, oneForOne = false): bool =
  ## Oniguruma's ``is_strict_real_node``: a string, a class or a character
  ## type.  ``\R`` and ``\X`` are trees there, and so is a folded string
  ## its case fold splits ([foldSplits]).  ``folding``: whether ``node`` is
  ## compiled under ``(?i)`` ([folding]); ``oneForOne``: [oneForOne].
  let node = bare(node)
  if node == nil:
    return false
  case node.kind
  of nkLiteral, nkEscapedLiteral, nkCharClass:
    true
  of nkString:
    node.runes.len > 0 and not (folding and foldSplits(node.runes, oneForOne))
  of nkCharType:
    node.charType notin {ctNewlineSeq, ctGraphemeCluster}
  else:
    false

proc mayHeadLiteral(node: Node): bool =
  ## Whether Oniguruma's ``get_tree_head_literal(node, 0)`` may find a node:
  ## false only where it surely finds none.  A conditional is no head: 6.9.10
  ## leaves ``BAG_IF_ELSE`` to ``default`` (``x*(?(y)a|)`` is 10 operations,
  ## no ``(?>x*)``).
  if node == nil:
    return false
  case node.kind
  of nkAlternation, nkBackreference, nkNamedBackref, nkSubexpCall, nkAnchor, nkAbsent,
      nkConditional, nkCalloutMax, nkCalloutCount, nkCalloutCmp:
    false
  of nkCharType:
    node.charType notin {ctDot, ctAnyChar}
  of nkQuantifier:
    node.quantMin > 0 and mayHeadLiteral(node.quantBody)
  of nkLookaround:
    node.lookKind == lkAhead and not node.lookFail and mayHeadLiteral(node.lookBody)
  of nkConcat:
    node.children.len > 0 and mayHeadLiteral(node.children[0])
  of nkCapture:
    mayHeadLiteral(node.captureBody)
  of nkNamedCapture:
    mayHeadLiteral(node.namedCaptureBody)
  of nkGroup:
    mayHeadLiteral(node.groupBody)
  of nkAtomicGroup:
    mayHeadLiteral(node.atomicBody)
  else:
    true

proc mayPossessify(node: Node): bool =
  ## Whether Oniguruma's ``tune_next`` may wrap ``node``, followed by
  ## something with a head literal, in ``(?>...)`` (``a*b`` → ``(?>a*)b``):
  ## a greedy infinite repeat, at most once required, of a string, class or
  ## type, alone or as a capture's body.  The wrap costs one operation over
  ## the plain repeat.  ``is_exclusive`` is not modelled, so this says yes
  ## where Oniguruma may say no; so does reading every string as unfolded.
  var n = bare(node)
  while n != nil and n.kind in {nkCapture, nkNamedCapture}:
    n = bare(if n.kind == nkCapture: n.captureBody else: n.namedCaptureBody)
  n != nil and n.kind == nkQuantifier and n.quantKind == qkGreedy and n.quantMax < 0 and
    n.quantMin <= 1 and strictReal(n.quantBody, folding = false)

proc stringOps(runes: openArray[Rune], w: Walk): int =
  ## ``compile_length_string_node`` is one operation per run of characters
  ## of one byte length; bounded here by one per character.  Folded, every
  ## ASCII letter is an operation of its own (``(?i)ab`` is two, ``(?i)12``
  ## one), and a letter pair a multi-character fold spells (``ss``, ``st``,
  ## ``ff``, ``fi``, ``fl``) expands into alternatives: unsized, as is any
  ## character past ASCII.  Folded one for one ([oneForOne]), a pair expands
  ## into nothing: a character with a case variant (``k``, ``é``) is a class
  ## of its own, and the others stay in the string, one operation per run of
  ## one byte length (``(?i)日本`` is one, ``(?i)1日`` two).
  if runes.len == 0:
    return 0
  if w.oneForOne:
    var ops = 0
    var runWidth = 0 # The open run's byte length; 0: none open.
    for r in runes:
      if hasCaseVariant(r):
        inc ops
        runWidth = 0
      elif r.size != runWidth:
        inc ops
        runWidth = r.size
    return min(ops, Unsized)
  if w.folding:
    var ops = 0
    var inRun = false
    var prev = '\0'
    for r in runes:
      if r.int32 >= 0x80:
        return Unsized
      let c = char(r.int32)
      let lower =
        if c in {'A' .. 'Z'}:
          char(c.uint8 + 32)
        else:
          c
      if prev != '\0':
        case prev
        of 's':
          if lower in {'s', 't'}:
            return Unsized
        of 'f':
          if lower in {'f', 'i', 'l'}:
            return Unsized
        else:
          discard
      prev = lower
      if lower in {'a' .. 'z'}:
        inc ops
        inRun = false
      elif not inRun:
        inc ops
        inRun = true
    return min(ops, Unsized)
  # Not the runs themselves: Oniguruma's parser leaves a string apart where
  # reni's tree has merged it (``(?:a\n)b`` is two strings there), and does
  # not write out a repeat of every string reni writes out
  # (``(?:a\n){5}``).  Every run, merged or not, holds a character.
  min(runes.len, Unsized)

proc charSpan(node: Node, lo, hi: var int): bool =
  ## Characters every match of ``node`` consumes, as ``lo .. hi``, for a
  ## look-behind's fixed-length test (``char_min_len == char_max_len``).
  ## False where unsure.
  lo = 0
  hi = 0
  if node == nil:
    return true
  case node.kind
  of nkLiteral, nkEscapedLiteral, nkCharClass:
    lo = 1
    hi = 1
    true
  of nkString:
    lo = node.runes.len
    hi = lo
    true
  of nkCharType:
    if node.charType in {ctNewlineSeq, ctGraphemeCluster}:
      return false
    lo = 1
    hi = 1
    true
  of nkAnchor:
    true
  of nkLookaround:
    true
  of nkConcat:
    for i in 0 ..< node.children.len:
      var a, b: int
      if not charSpan(node.children[i], a, b):
        return false
      lo += a
      hi += b
    true
  of nkAlternation:
    for i in 0 ..< node.alternatives.len:
      var a, b: int
      if not charSpan(node.alternatives[i], a, b):
        return false
      if i == 0:
        lo = a
        hi = b
      else:
        lo = min(lo, a)
        hi = max(hi, b)
    true
  of nkQuantifier:
    if node.quantMax < 0:
      return false
    var a, b: int
    if not charSpan(node.quantBody, a, b):
      return false
    lo = a * node.quantMin
    hi = b * node.quantMax
    true
  of nkCapture:
    charSpan(node.captureBody, lo, hi)
  of nkNamedCapture:
    charSpan(node.namedCaptureBody, lo, hi)
  of nkGroup:
    charSpan(node.groupBody, lo, hi)
  of nkFlagGroup:
    charSpan(node.flagBody, lo, hi)
  of nkAtomicGroup:
    charSpan(node.atomicBody, lo, hi)
  else:
    false

proc ops(node: Node, w: var Walk): int {.gcsafe.}
proc flagOps(node: Node, w: var Walk): int {.gcsafe.}
proc lookOps(node: Node, w: var Walk): int {.gcsafe.}
proc classOps(node: Node, w: Walk): int {.gcsafe.}
proc condOps(node: Node, w: var Walk): int {.gcsafe.}

proc loopOps(q: Node, tlen: int, mayBeEmpty: bool): int =
  ## ``compile_length_quantifier_node`` for a body of ``tlen`` operations.
  let lower = q.quantMin
  let upper = q.quantMax
  let greedy = q.quantKind != qkLazy
  if tlen == 0:
    return 0
  let modTlen = tlen + (if mayBeEmpty: 2 else: 0)
  if upper < 0:
    if lower <= 1 or tlen * lower <= ExpandLimit:
      let copies =
        if lower == 1 and tlen > ExpandLimit:
          1
        else:
          tlen * lower
      return copies + 2 + modTlen
    return 2 + modTlen
  if upper == 0:
    return 0
  if greedy and (upper == 1 or (tlen + 1) * upper <= ExpandLimit):
    return tlen * lower + (1 + tlen) * (upper - lower)
  if not greedy and upper == 1 and lower == 0:
    return 2 + tlen
  2 + modTlen

proc quantOps(q: Node, w: var Walk): int =
  ## An upper bound of the repeat's length.  The length is not monotone in
  ## ``tlen`` (past the limit the loop is shorter than the copies), so the
  ## bound is the largest over every ``tlen`` up to the body's.
  let t = ops(q.quantBody, w)
  if q.quantMax == 0:
    return 0
  if t >= Unsized:
    return Unsized
  let body = bare(q.quantBody)
  let anychar =
    body != nil and body.kind == nkCharType and body.charType in {ctDot, ctAnyChar}
  if anychar and q.quantKind != qkLazy and q.quantMax < 0:
    # ``is_anychar_infinite_greedy``: ``OP_ANYCHAR_STAR`` after the copies.
    if q.quantMin <= ExpandLimit:
      result = 1 + q.quantMin
    else:
      result = 3
    if q.quantKind == qkPossessive:
      # ``(?>.*)``: a strict real repeat, ``lower * tlen + push, body, pop,
      # jump``.
      result = q.quantMin + 4
    return min(result, Unsized)
  let mayBeEmpty = not surelyConsumes(body)
  result = 0
  for tlen in 1 .. t:
    result = max(result, loopOps(q, tlen, mayBeEmpty))
  if q.quantKind == qkPossessive:
    # ``X*+`` is ``(?>X*)``: over a string, class or type the strict real
    # form, ``lower * tlen + push, body, pop, jump``; else mark and cut.
    if q.quantMax < 0 and q.quantMin <= 1 and strictReal(body, w.folding, w.oneForOne):
      result = q.quantMin * t + 3 + t
    else:
      result += 2
  result = min(result, Unsized)

type SeqState = object ## A sequence walked as Oniguruma's one list holds it.
  total: int
  pending: bool ## The last node may be possessified, if a head literal follows.
  prev: char ## The last folded ASCII letter, for a pair spread over nodes.

proc literalOps(c: Node, st: var SeqState, w: var Walk): bool =
  ## A folded fold pair across neighbouring literals (``s(?:s)``) expands as
  ## one inside a string does.  False where one does; never [oneForOne].
  if w.oneForOne:
    return true
  template feed(r: Rune) =
    let ch =
      if r.int32 < 0x80:
        toLowerAscii(char(r.int32))
      else:
        '\0'
    if (st.prev == 's' and ch in {'s', 't'}) or
        (st.prev == 'f' and ch in {'f', 'i', 'l'}):
      return false
    st.prev = ch

  case c.kind
  of nkLiteral:
    feed(c.rune)
  of nkEscapedLiteral:
    feed(c.escapedRune)
  else:
    for i in 0 ..< c.runes.len:
      feed(c.runes[i])
  true

proc seqOps(node: Node, st: var SeqState, w: var Walk): bool =
  ## Add ``node``'s children to ``st``, splicing every ``(?:...)`` sequence
  ## in: Oniguruma's parser leaves no list inside a list, so what follows
  ## such a group follows its last node (``(?:st+)k+`` possessifies ``t+``).
  ## False once the total is unsized.
  for i in 0 ..< node.children.len:
    var c {.cursor.} = node.children[i]
    while c != nil and c.kind == nkGroup:
      c = c.groupBody
    if c == nil:
      continue # ``(?:)``: nothing in Oniguruma's tree
    if c.kind == nkConcat:
      if not seqOps(c, st, w):
        return false
      continue
    if st.pending and mayHeadLiteral(c):
      st.total = add(st.total, 1) # ``a*b`` is ``(?>a*)b``
    if w.folding and c.kind in {nkLiteral, nkEscapedLiteral, nkString}:
      if not literalOps(c, st, w):
        return false
    else:
      st.prev = '\0'
    st.total = add(st.total, ops(c, w))
    st.pending = mayPossessify(c)
    if st.total >= Unsized:
      return false
  true

proc concatOps(node: Node, w: var Walk): int =
  var st = SeqState()
  if seqOps(node, st, w): st.total else: Unsized

proc flagOps(node: Node, w: var Walk): int =
  ## A flag switch compiles to nothing.  The parser wraps what an isolated
  ## ``(?i)`` reaches in a group with a body, as ``markQuantBodyPure``'s walk
  ## also assumes, so a body is all a scope covers.
  if node.flagBody == nil:
    return 0
  let saved = w.enterFlags(node)
  result = ops(node.flagBody, w)
  w.leaveFlags(saved)

proc ops(node: Node, w: var Walk): int =
  ## An upper bound of Oniguruma's ``compile_length_tree`` for ``node``,
  ## capped at [Unsized].
  if node == nil:
    return 0
  case node.kind
  of nkLiteral:
    stringOps([node.rune], w)
  of nkEscapedLiteral:
    stringOps([node.escapedRune], w)
  of nkString:
    stringOps(node.runes, w)
  of nkCharClass:
    classOps(node, w)
  of nkCharType:
    case node.charType
    of ctNewlineSeq, ctGraphemeCluster: 7
    else: 1
  of nkAnchor:
    # ``\K`` too: the second operation it costs closes the whole pattern.
    1
  of nkBackreference, nkNamedBackref, nkCalloutMax, nkCalloutCount:
    1
  of nkConcat:
    concatOps(node, w)
  of nkAlternation:
    var total = 2 * (node.alternatives.len - 1)
    for i in 0 ..< node.alternatives.len:
      total = add(total, ops(node.alternatives[i], w))
    min(total, Unsized)
  of nkCapture:
    add(ops(node.captureBody, w), 2)
  of nkNamedCapture:
    add(ops(node.namedCaptureBody, w), 2)
  of nkGroup:
    ops(node.groupBody, w)
  of nkFlagGroup:
    flagOps(node, w)
  of nkAtomicGroup:
    let body = bare(node.atomicBody)
    if body != nil and body.kind == nkQuantifier and body.quantKind == qkGreedy and
        body.quantMax < 0 and body.quantMin <= 1 and
        strictReal(body.quantBody, w.folding, w.oneForOne):
      let t = ops(body.quantBody, w)
      if t >= Unsized:
        return Unsized
      min(body.quantMin * t + 3 + t, Unsized)
    else:
      add(ops(node.atomicBody, w), 2)
  of nkQuantifier:
    quantOps(node, w)
  of nkLookaround:
    lookOps(node, w)
  of nkConditional:
    condOps(node, w)
  of nkSubexpCall, nkAbsent, nkCalloutCmp:
    Unsized

proc classOps(node: Node, w: Walk): int =
  ## One operation; but folded, a class that may hold a character with a
  ## multi-character fold (``[\w]`` holds ``ß``) is an alternation of it and
  ## the expansions.  A negated class takes none, nor one folded one for one
  ## ([oneForOne]).
  if not w.folding or node.negated or w.oneForOne:
    return 1
  for atom in node.atoms:
    case atom.kind
    of ccLiteral:
      if atom.rune.int32 >= 0x80:
        return Unsized
    of ccRange:
      if atom.rangeTo.int32 >= 0x80:
        return Unsized
    else:
      return Unsized
  1

proc lookOps(node: Node, w: var Walk): int =
  ## ``compile_length_anchor_node``.  A look-behind of variable length takes
  ## twelve operations and more, and a divided one is an alternation of
  ## look-behinds: both unsized.
  if node.lookFail:
    return 1 # ``(*FAIL)``
  let t = ops(node.lookBody, w)
  case node.lookKind
  of lkAhead:
    add(t, 2)
  of lkNegAhead:
    add(t, 5)
  of lkBehind, lkNegBehind:
    var lo, hi: int
    if node.lookDivided or not charSpan(node.lookBody, lo, hi) or lo != hi:
      Unsized
    elif node.lookKind == lkBehind:
      add(t, 3)
    else:
      add(t, 6)

proc condOps(node: Node, w: var Walk): int =
  ## ``BAG_IF_ELSE``: the condition, push, mark, cut, the branches, jump,
  ## cut.  A reference condition is one check.
  case node.condKind
  of ckBackref, ckNamedRef:
    add(add(ops(node.condYes, w), ops(node.condNo, w)), 6)
  of ckRegexCond:
    add(add(add(ops(node.condBody, w), ops(node.condYes, w)), ops(node.condNo, w)), 5)
  of ckAlwaysFalse, ckAlwaysTrue:
    Unsized

proc copiesOf*(q: Node, w: var Walk): int =
  ## The leading iterations of ``q`` Oniguruma compiles as copies, or 0 where
  ## it loops over them all or the bound does not settle it.
  if q.quantMax == 0 or surelyConsumes(q.quantBody):
    return 0
  var probe = w
  let t = ops(q.quantBody, probe)
  if t >= Unsized or t == 0:
    return 0
  let lower = q.quantMin
  let upper = q.quantMax
  if upper < 0:
    # ``lower == 1`` copies only because ``t <= ExpandLimit`` here: a
    # longer body returned above, as Oniguruma jumps into its checked loop.
    if lower == 1 or (lower >= 2 and t * lower <= ExpandLimit):
      return lower
    return 0
  # A bounded possessive is an inverted range, ``(?>X{lo,hi})`` in Oniguruma
  # (``normaliseInvertedRanges``): its greedy repeat writes the copies.
  if q.quantKind in {qkGreedy, qkPossessive} and upper >= 2 and
      (t + 1) * upper <= ExpandLimit:
    return upper
  0

proc holdsCountingCallout(node: Node): bool =
  ## Whether ``node`` holds a ``(*COUNT)`` or ``(*MAX)``: each run of one
  ## bumps a counter that ``quantBodyPure`` does not count as state.
  if node == nil:
    return false
  if node.kind in {nkCalloutCount, nkCalloutMax}:
    return true
  for child in node.childNodes:
    if holdsCountingCallout(child):
      return true
  false

proc checkedCopies*(q: Node, copies: int): int =
  ## Of ``copies`` leading iterations [copiesOf] gives ``q``, those whose
  ## empty match has to go on to the next iteration for Oniguruma's answer;
  ## past them reni stops the repeat as on any other empty iteration.
  ##
  ## Stopping counts the iterations still owed as empty ones at the same
  ## position.  For a body that writes no state (``quantBodyPure``), an empty
  ## iteration leaves everything as the iteration before it found it, so:
  ##
  ## - Past the lower bound, what could follow is a subset of what followed
  ##   the iteration before, which the body's non-empty ways already tried.
  ## - Below it, going on adds only "empty here, non-empty later" ways.  When
  ##   the body can match empty anywhere ([freelyNullable]), each is the same
  ##   match as "non-empty first, empty at the end", which the body's
  ##   non-empty ways reach.  Otherwise (``(?:^.*){2}`` on ``ab``) the
  ##   required ones go on.
  ##
  ## Going on where it changes nothing let nested ``(?:X{0,2})+`` branch on
  ## every empty iteration, exponential in the subject length (issue #149's
  ## step-limit rows).  A body that writes state (``^(?:\1a|())+$``) keeps
  ## every copy: its empty iteration changes what the next one reads.  So
  ## does one holding a counting callout: each empty iteration still counts
  ## (``(?:(*COUNT[X]{X})a?){0,2}`` counts 2 on an empty subject).
  if copies <= 0 or not q.quantBodyPure or holdsCountingCallout(q.quantBody):
    return copies
  if freelyNullable(q.quantBody):
    return 0
  max(0, min(copies, q.quantMin - 1))
