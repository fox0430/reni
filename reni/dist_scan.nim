## The search of a pattern whose exact string or byte map, as Oniguruma's
## optimizer picks it, sits a bounded, nonzero distance past the match start
## (``Regex.distExact``, [onigDistExact]): Oniguruma's own loop over start
## positions, regexec.c ``onig_search`` with ``forward_search``.
##
## On well-formed input it tries every character head a match can start on,
## as the scan in ``engine`` does, so the two agree.  On malformed input they
## part, and this one follows Oniguruma: the starts tried for a hit run from
## ``dmax`` bytes before it, adjusted to a character head by the
## continuation bits around it, so an ASCII byte inside the bytes a stray
## lead declares is a start; and the step of ``dmin`` characters to the
## first place the string may sit can jump past a hit a character walk
## would try.
##
## Of those starts it tries only the ones the scan in ``engine`` would
## consider -- by the first byte, ``\G`` or ``^`` -- and jumps the
## stretches between them where the loop is known to try the same starts
## after the jump as before it.  Without that, a pattern whose string is
## common and whose first byte is rare tried every start near every hit:
## ``[QZ].the`` over 10 MB of English took 40 ms where the engine's scan
## takes 0.14.
##
## Where hits come close together the loop hands the rest of the search to
## the engine's scan, and keeps its answer where the bytes up to it hold
## their character chains ([takeOver]).
##
## Its own module, out of ``engine``'s translation unit, as ``fold_scan``
## is.  Such a pattern has ``altScan``, and the callers in ``api`` pick this
## search over ``fold_scan``'s by ``distExact``.

import std/[bitops, importutils]
import types, byte_scan, line_mode, fold_scan
import engine {.all.}

privateAccess(MatchContext)

proc chainsHold(s: string, first, last: int): bool =
  ## Whether every byte in ``[first, last)`` sits where the character chain
  ## from ``first`` puts it: each lead byte below ``0xF5`` followed by the
  ## continuation bytes its length declares ([encLen]), no other byte a
  ## continuation byte, no byte ``0xF5`` and up, and no sequence cut short
  ## at ``last``.  Where it holds, this loop and the engine's scan step and
  ## adjust onto the same heads, overlong forms and surrogates included.
  ## Eight bytes at a time: the continuation bytes the leads in a word
  ## declare, carried into the next, against the ones it holds.
  const Hi = 0x8080808080808080'u64
  var carry = 0'u64 # Continuations the previous word's leads declare here.
  var i = first
  when cpuEndian == littleEndian:
    while i + 8 <= last:
      var w: uint64
      copyMem(addr w, unsafeAddr s[i], 8)
      i += 8
      if (w and Hi) == 0 and carry == 0:
        continue
      # Bit 7 of each byte, read with the bits below it shifted up into its
      # place: ``lead`` is ``0xC0`` and up, ``l34`` ``0xE0``, ``l4``
      # ``0xF0``; ``bad`` is ``0xF8`` and up, or ``0xF5`` .. ``0xF7``.
      let w1 = w shl 1
      let hi = w and Hi
      let lead = hi and w1
      let cont = hi and not w1
      let l34 = lead and (w shl 2)
      let l4 = l34 and (w shl 3)
      let bad = l4 and ((w shl 4) or ((w shl 5) and ((w shl 6) or (w shl 7))))
      let expected = carry or (lead shl 8) or (l34 shl 16) or (l4 shl 24)
      if ((expected xor cont) or bad) != 0:
        return false
      carry = (lead shr 56) or (l34 shr 48) or (l4 shr 40)
  var need = countSetBits(carry)
  while i < last:
    let b = s[i].uint8
    inc i
    if (b and 0xC0'u8) == 0x80'u8:
      if need == 0:
        return false
      dec need
    elif need != 0 or b >= 0xF5'u8:
      return false
    else:
      need = encLen(b) - 1
  need == 0

proc rightAdjustCharHead(s: string, start, p: int): int {.inline.} =
  ## ``onigenc_get_right_adjust_char_head`` for UTF-8: back over
  ## continuation bytes to a head no further left than ``start``, then past
  ## that character when it began before ``p``.
  var q = p
  while q > start and (s[q].uint8 and 0xC0'u8) == 0x80'u8:
    dec q
  if q < p:
    q += encLen(s[q].uint8)
  q

type DistCand = object
  ## Which starts can begin a match, as the search's other forms read it off
  ## the pattern: a position outside them fails at once, so the loop below
  ## skips its attempt and jumps the stretches that hold none ([candFrom]).
  fc: FirstCharInfo
  blocks: bool ## Whether ``fc.bytes`` is looked for a block at a time.
  onlyAt: int ## Under a leading ``\G``, the search start; -1 otherwise.
  hitA, hitB: int
    ## Under ``fc.pairOk`` without ``blocks``: the next of each member at or
    ## after where it was last looked for from, ``int.high`` for none.
  any: bool ## Whether anything above narrows the starts.

proc initDistCand(regex: Regex, start: int): DistCand =
  result.fc = regex.firstCharInfo
  result.blocks = result.fc.kind == fcByteSet and regex.leadScan.runs > 0
  result.onlyAt = if akSearchBegin in regex.leadAnchors: start else: -1
  result.hitA = -1
  result.hitB = -1
  result.any =
    result.fc.kind in {fcByte, fcByteSet, fcLineStart} or result.onlyAt >= 0

proc candAt(c: DistCand, s: string, p: int): bool {.inline.} =
  ## Whether a match may start at ``p``.  Each test reads the byte a match
  ## starts with, or the one before it, at any offset: a start inside the
  ## bytes a stray lead declares is decoded from there.
  if c.onlyAt >= 0 and p != c.onlyAt:
    return false
  case c.fc.kind
  of fcByte:
    p < s.len and s[p].uint8 == c.fc.byte
  of fcByteSet:
    p < s.len and s[p].uint8 in c.fc.bytes
  of fcLineStart:
    p == 0 or s[p - 1] == '\n'
  else:
    true

proc candFrom(c: var DistCand, s: string, regex: Regex, p: int): int =
  ## The first position at or after ``p`` [candAt] allows, or -1.
  var q = p
  while q <= s.len:
    if c.onlyAt >= 0:
      if q > c.onlyAt:
        return -1
      q = c.onlyAt
    else:
      case c.fc.kind
      of fcByte:
        q = indexOfByte(s, q, c.fc.byte)
      of fcByteSet:
        if c.blocks:
          q = indexOfAnyByte(s, q, c.fc.bytes, regex.leadScan)
        elif c.fc.pairOk:
          # One memchr cursor per member, as the engine's scan keeps them:
          # ``q`` never moves back.
          if c.hitA < q:
            let h = indexOfByte(s, q, c.fc.pair[0])
            c.hitA = if h < 0: int.high else: h
          if c.hitB < q:
            let h = indexOfByte(s, q, c.fc.pair[1])
            c.hitB = if h < 0: int.high else: h
          q = min(c.hitA, c.hitB)
          if q == int.high:
            q = -1
        else:
          while q < s.len and s[q].uint8 notin c.fc.bytes:
            inc q
          if q >= s.len:
            q = -1
      of fcLineStart:
        if q > 0:
          let nl = indexOfByte(s, q - 1, uint8('\n'))
          q =
            if nl < 0:
              -1
            else:
              nl + 1
      else:
        discard
      if q < 0:
        return -1
    if candAt(c, s, q):
      return q
    inc q
  -1

proc chainMeets(s: string, y: int): bool =
  ## Whether every ``encLen`` chain from before ``y`` lands on ``y``: none
  ## steps over it.  A step is at most four bytes, so a chain from before
  ## ``y - 4`` lands in ``[y - 4, y)`` first.  ``y`` itself starts a
  ## character, so a chain landing there does not step on as a stray byte.
  if y < s.len and (s[y].uint8 and 0xC0'u8) == 0x80'u8:
    return false
  for x0 in max(0, y - 4) ..< y:
    var x = x0
    while x < y:
      x += encLen(s[x].uint8)
    if x != y:
      return false
  true

const
  HandoffRounds = 16
    ## Rounds of the loop -- a hit and its window, or a jump -- it weighs
    ## its progress over before it may hand the search to the engine's scan.
  HandoffGap = 16
    ## Bytes a round must advance on average, over the last
    ## [HandoffRounds], for the loop to keep the search.  Over 10 MB with a
    ## hit every 5 bytes (``[ab]xyz$`` on ``bxyz ``) a round costs 52 ns
    ## where the engine's scan takes 37 ns for the same bytes; every 30
    ## bytes of Japanese, 20 ns against 50.
  TakeOverChunk = 4096
    ## Bytes the hand-over checks the chains over before its first scan
    ## ([takeOver]); each later stretch doubles.  A search that hands over
    ## and finds a match soon after reads this far past it at most, about a
    ## microsecond: as long as the rounds before the hand-over took.

proc takeOver(
    ctx: MatchContext,
    subject: string,
    regex: Regex,
    m: var Match,
    s: int,
    stepLimit, maxRecursionDepth: int,
    sameSubject: bool,
    options: MatchOptions,
): int =
  ## The engine's scan from ``s``, where every start before ``s`` is
  ## refuted: -1 when its answer, written to ``m``, is this loop's too, or
  ## else the place to run this loop on from.
  ##
  ## On well-formed input the two try the same starts.  A match stands when
  ## the chains hold ([chainsHold]) from ``s`` to ``dmax`` bytes past its
  ## start -- as far as a window that holds it reaches -- with the string
  ## and the three bytes a window's start is adjusted back over as a
  ## margin.  So the chains are checked first, over a stretch of
  ## [TakeOverChunk] bytes and the margin, and the scan tries no start
  ## whose margin the check has not covered (``searchFoldInto``'s
  ## ``lastStart``).  Where the stretch holds and the scan finds nothing,
  ## the next stretch, twice as long, goes the same way; where it holds a
  ## malformed byte, the loop runs on from the last start the scan tried,
  ## at a character head: no start before it matches, and the loop from
  ## there tries the same starts as from ``s``.  Scanned up to the next
  ## match instead and checked after, a search for ``[ab]xy`` with a stray
  ## byte every 61 read to the end of the subject and threw that away, once
  ## a search: a loop of them took quadratic time.  ``\G`` would hold at
  ## ``s`` in the engine's scan, so a pattern that holds one is never
  ## handed over (``DistExact.handoff``).
  ##
  ## Each stretch's scan sets ``steps`` to 0 and counts its budget from its
  ## start, as a search of its own.  The stretches' steps are summed against
  ## one budget counted from ``s``, the limit and ``SearchStepsPerByte`` for
  ## each byte scanned: past it, the loop runs on from the last start
  ## tried, so the take-over spends at most that budget and one stretch's.
  ## With a budget a stretch, a subject of ``n`` bytes took up to
  ## ``log2(n / TakeOverChunk)`` limits more.  Where the loop runs on, the
  ## caller drops the scans' steps and goes on with its own: the scans tried
  ## starts the loop never tries, and charging them to a budget counted
  ## from the loop's start raised on a search that finds nothing.
  ##
  ## A limit a scan raises ends the take-over, not the search: the scan
  ## tries every character head, the loop only the starts in a hit's window,
  ## so a body that runs out of steps between the hits would raise only
  ## after hits came close enough together to hand the search over.  The
  ## loop runs on from that stretch's start and raises where a start it
  ## tries does.
  # The scan's second form ([searchFoldInto]): the first takes no
  # ``regionFold`` or lead string walk, and ``altScan`` may hold either.
  let reach =
    regex.distExact.dmax + (if regex.distExact.isMap: 1 else: regex.distExact.bytes.len) +
    3
  var first = s
  var chunk = TakeOverChunk
  # The stretches' steps so far, against one budget from ``s``.
  var spent = 0
  while true:
    var checkEnd =
      if subject.len - first <= chunk + reach:
        subject.len
      else:
        first + chunk + reach
    # Not inside a character: a sequence cut short there reads as malformed.
    # Three continuation bytes at most: past them the run is malformed
    # anyway, and walking it whole cost every search before a long one.
    var cont = 0
    while cont < 3 and checkEnd < subject.len and
        (subject[checkEnd].uint8 and 0xC0'u8) == 0x80'u8:
      inc checkEnd
      inc cont
    let holds = chainsHold(subject, first, checkEnd)
    let malformedAt =
      if holds:
        checkEnd
      else:
        nextMalformed(subject, first, checkEnd)
    # A match from ``p`` stands where ``p + reach <= malformedAt``; up to the
    # subject's end, any does.
    let lastStart =
      if holds and checkEnd == subject.len:
        int.high
      else:
        malformedAt - reach
    if lastStart < first:
      return first
    try:
      searchFoldInto(
        ctx, subject, regex, m, first, stepLimit, maxRecursionDepth, sameSubject,
        options, lastStart,
      )
    except RegexLimitError:
      return first
    if m.found or lastStart == int.high:
      return -1
    var next = lastStart
    while next > first and (subject[next].uint8 and 0xC0'u8) == 0x80'u8:
      dec next
    if not holds:
      return next
    spent += ctx.steps
    if stepLimit > 0 and stepLimit <= int.high div 4 and
        spent > stepLimit + SearchStepsPerByte * (lastStart - s):
      return next
    first = next
    chunk *= 2

proc searchDistInto*(
    ctx: MatchContext,
    subject: string,
    regex: Regex,
    m: var Match,
    start: int = 0,
    stepLimit: int = DefaultStepLimit,
    maxRecursionDepth: int = DefaultMaxRecursionDepth,
    sameSubject: bool = false,
    options: MatchOptions = {},
) =
  ## ``searchImplInto`` for a pattern with a ``distExact``.  No
  ## ``rfLineMode``, ``rfFindLongest``, ``\A``, ``\Z`` or ``\z`` anchoring:
  ## the compiler sets none there.
  ##
  ## Where hits come close together, the loop hands the rest of the search
  ## to the engine's scan ([takeOver]), which keeps the prefilters this
  ## loop lacks: ``[ab]xyz$`` over a common ``xyz`` took 1.4x the engine's
  ## time.  Not the required-byte region: that scan's form reads only
  ## ``regionFold``, which ``(?i)`` leaves unset for most such patterns.  So
  ## the loop reads the region itself, as the engine's scan does, and hands
  ## over only once it stands down: ``\w+[.,]!xyz`` over hits that follow a
  ## ``-`` tried every start in their windows without it.  Where hits are
  ## rare the loop is the faster: the grammars' patterns with a
  ## ``distExact`` take 0.45x the engine's instructions.
  when not defined(release):
    assert regex.distExact.active
    assert rfLineMode notin regex.flags and rfFindLongest notin regex.flags
  defer:
    releaseBorrowed(ctx)
  writeNotFound(m)
  ctx.steps = 0
  if callLimitRefuses(regex, maxRecursionDepth):
    noteScratchUsage(ctx)
    return
  let rbValid = regex.requiredByte.valid
  if rbValid and indexOfByte(subject, start, regex.requiredByte.byte) < 0:
    noteScratchUsage(ctx)
    return
  if regex.requiredLit.kind != rlNone and requiredLitAbsent(ctx, subject, regex, start):
    noteScratchUsage(ctx)
    return
  let isMap = regex.distExact.isMap
  let distMap = regex.distExact.map
  # A cursor: a copy cost every call an allocation.
  let exact {.cursor.} = regex.distExact.bytes
  let at = regex.distExact.at
  let at2 = regex.distExact.at2
  let dmin = regex.distExact.dmin
  let dmax = regex.distExact.dmax
  # ``threshold_len``: no match fits in less.
  if subject.len - start < dmin + (if isMap: 1 else: exact.len):
    noteScratchUsage(ctx)
    return
  ctx.matchOptions = options
  resetForRegex(
    ctx, subject, unsafeAddr regex, stepLimit, maxRecursionDepth, sameSubject
  )
  ctx.budgetOrigin = start
  ctx.searchStart = start
  ctx.graphemeMode = gmNone
  var cand = initDistCand(regex, start)
  # The next start [candAt] allows at or after ``s``, once looked for.
  var nextCand = -1
  # The first hit at or after ``hitFrom`` is ``hitAt`` (-1: none): a string
  # looked for again from a later place before it is the same hit.
  var hitFrom = int.high
  var hitAt = -1

  template exactHitAt(q: int): bool =
    if isMap:
      q < subject.len and subject[q].uint8 in distMap
    else:
      q + exact.len <= subject.len and
        equalMem(unsafeAddr subject[q], unsafeAddr exact[0], exact.len)

  template landsOn(y: int): bool =
    ## Whether the loop may move ``s`` forward to ``y`` when no start before
    ## ``y`` holds a match: from ``y`` it tries the starts the loop from
    ## ``s`` would try from ``y`` on.  Every chain from ``s`` lands on ``y``
    ## ([chainMeets]).  The loop from ``s`` comes to a hit at or past
    ## ``y + dmin`` from a position no later than ``y`` on that chain, so it
    ## finds the first hit at or past ``y + dmin``, and its window steps onto
    ## ``y`` unless it starts past it; from ``y`` the step of ``dmin`` lands
    ## on the first chain position at or past ``y + dmin``, and finds the
    ## same hit unless one stands off the chain before it, tested here.
    var lands = chainMeets(subject, y)
    if lands:
      var py = y
      while py < y + dmin and py < subject.len:
        py += encLen(subject[py].uint8)
      for q in y + dmin ..< py:
        if exactHitAt(q):
          lands = false
          break
    lands

  # The required-byte region ([RequiredByteInfo.regionOk]), as the engine's
  # scan bounds its starts by it: a start before the walk back from the next
  # occurrence of the byte holds no match.  The hand-over's scan form reads
  # only ``regionFold``, so the loop keeps the search while the region is
  # on, and hands it over only once it stands down.
  var useRegion = rbValid and regex.requiredByte.regionOk
  let rbByte = regex.requiredByte.byte
  var regionEnd = -1
  var regionTried = 0
  var regionSkipped = 0
  # Starts before it hold no match: where the region's stop is off the
  # window's chain, the loop steps to it trying nothing.
  var refuseBelow = 0
  var handoff = regex.distExact.handoff
  # Rounds since ``roundsFrom``, a window of [HandoffRounds] each: a rate
  # over the whole search would keep a dense stretch past a long sparse one
  # in this loop.
  var rounds = 0
  var roundsFrom = start
  var s = start
  while true:
    if handoff and not useRegion:
      inc rounds
      if rounds == HandoffRounds and s - roundsFrom >= HandoffRounds * HandoffGap:
        rounds = 0
        roundsFrom = s
      elif rounds == HandoffRounds:
        # Once per search: past the malformed byte that ended a take-over,
        # the loop keeps the rest.
        handoff = false
        let stepsBefore = ctx.steps
        let resume = takeOver(
          ctx, subject, regex, m, s, stepLimit, maxRecursionDepth, sameSubject, options
        )
        if resume < 0:
          return
        writeNotFound(m)
        # The loop's steps go on counting against the budget from ``start``;
        # the scan's are dropped ([takeOver]).
        ctx.matchOptions = options
        resetForRegex(
          ctx, subject, unsafeAddr regex, stepLimit, maxRecursionDepth, sameSubject
        )
        ctx.budgetOrigin = start
        ctx.searchStart = start
        ctx.graphemeMode = gmNone
        ctx.steps = stepsBefore
        nextCand = -1
        s = resume
    if cand.any and nextCand < s:
      nextCand = candFrom(cand, subject, regex, s)
      if nextCand < 0:
        break
    if nextCand > s and landsOn(nextCand):
      # Jump to the next allowed start: the starts the window passes before
      # it hold no match.
      s = nextCand
    # ``forward_search`` from ``s``: the next hit at least ``dmin`` past it,
    # ``dmin`` stepped as characters.
    var p = s
    if dmin != 0:
      if subject.len - p <= dmin:
        break
      let q = p + dmin
      while p < q:
        p += encLen(subject[p].uint8)
    var hit = -1
    while p < subject.len:
      if isMap:
        # ``map_search``: a character walk.
        hit = p
        while hit < subject.len and subject[hit].uint8 notin distMap:
          hit += encLen(subject[hit].uint8)
        if hit >= subject.len:
          hit = -1
      elif hitFrom <= p and (hitAt < 0 or p <= hitAt):
        hit = hitAt
      else:
        hit =
          if exact.len == 1:
            indexOfByte(subject, p, exact[0].uint8)
          else:
            findNeedle(
              cast[ptr UncheckedArray[char]](unsafeAddr subject[0]),
              p,
              subject.len,
              exact,
              at,
              at2,
            )
        hitFrom = p
        hitAt = hit
      if hit < 0 or hit - s >= dmin:
        break
      p = hit + encLen(subject[hit].uint8)
      hit = -1
    if hit < 0:
      break
    var low =
      if hit < dmax:
        0
      else:
        hit - dmax
    if low > s:
      low = rightAdjustCharHead(subject, s, low)
    let high =
      if hit < dmin:
        0
      else:
        hit - dmin
    if s < low:
      s = low
    while s <= high:
      if useRegion and s > regionEnd:
        var q = indexOfByte(subject, s, rbByte)
        var l = q
        if q >= 0 and regex.regionChain != nil:
          # Past the occurrences the chain rules out, as the engine's scan.
          l =
            chainRegion(scanData(subject), s, subject.len, q, regex.regionChain, rbByte)
          if l == s:
            l = q
        if q < 0:
          return
        if l == q:
          while l > s and subject[l - 1].uint8 in regex.requiredByte.prefix:
            dec l
          # ``l`` holds where no character crosses it; whether the loop's
          # chain lands on it is tested below.
          if l > s and not regionStopHolds(subject, l, regex.requiredByte.prefix):
            l = s
        inc regionTried
        regionSkipped += l - s
        regionEnd = q
        if regionTried >= RegionTrial and regionSkipped < regionTried * RegionPayoff:
          useRegion = false
        if l > high:
          # No start in this window holds; a hit before ``l + dmin`` opens
          # a window wholly before ``l``.  Off the chain (malformed input),
          # step past the window as the loop would, trying nothing.
          if landsOn(l):
            s = l
          else:
            refuseBelow = l
            while s <= high:
              s += encLen(subject[s].uint8)
          break
        if chainMeets(subject, l):
          # The window's chain lands on ``l``.
          s = l
        else:
          refuseBelow = l
      # A start [candAt] refuses fails at once: no attempt, and no lead run
      # to jump.
      if s >= refuseBelow and (not cand.any or candAt(cand, subject, s)):
        var matched = false
        runAttempt(ctx, s, start):
          matched = matchNode(ctx, regex.ast)
        if matched:
          ctx.capturesDirty = true
          ctx.captures[0] = span(s, ctx.pos)
          if ctx.keepStart != s:
            ctx.captures[0].a = min(ctx.keepStart, ctx.pos)
          writeFoundCopy(m, ctx.captures, ctx.groupSlots, s)
          return
        # ``msa.skip_search``: a failed attempt refuted the leading run.
        if ctx.leadRunEnd > s + 1:
          s = ctx.leadRunEnd
          continue
      s += encLen(subject[s].uint8)
    if s >= subject.len:
      break
