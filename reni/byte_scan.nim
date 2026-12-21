## Looking for the first (or last) byte of a set: the scan's lead set
## (``fcByteSet`` past two members, or a class's narrowed lead bytes, which
## may be one: ``[😀]`` leads with {F0}), a required byte set (``rlSet``) and
## line mode's set literal.  A byte at a time, a set costs a load and a bit
## test per byte; here, where the set is a few runs of consecutive bytes,
## sixteen bytes are tested at once with SSE2, which every x86-64 has.
##
## [findPrefix] tests the first bytes of a match together, for a pattern such
## as ``foo|bar`` whose first byte alone is everywhere.
##
## The block loops are their own module's, out of ``engine``'s translation
## unit: what is added there moves gcc's inlining in ``runMachine`` even where
## ``runMachine`` never calls it (notes/GREP_WORKLOAD.md §3.8).  The probe and
## the byte loop of [findAnyByte] and [rfindAnyByte] are inlined where they
## are called, ``engine`` too: called instead, they cost the bench's matcher
## 0.13% more instructions (``\p{Han}+`` 1.9%) and the grammars 0.04%.

import std/bitops

func cMemchr(
  p: pointer, c: cint, n: csize_t
): pointer {.importc: "memchr", header: "<string.h>".}

when defined(linux):
  func cMemmem(
    h: pointer, hn: csize_t, n: pointer, nn: csize_t
  ): pointer {.
    importc: "memmem",
    header: """#ifndef _GNU_SOURCE
#define _GNU_SOURCE
#endif
#include <string.h>"""
  .}
elif defined(bsd) or (defined(macosx) and not defined(ios)):
  func cMemmem(
    h: pointer, hn: csize_t, n: pointer, nn: csize_t
  ): pointer {.importc: "memmem", header: "<string.h>".}
  # The C libraries ``strutils.find`` takes ``memmem`` from; elsewhere
  # (Windows among them) [findNeedle] reads by a skip table instead.

const MaxScanRuns* = 8
  ## Runs of consecutive bytes a set may have and still be tested a block at
  ## a time.  Each run costs one compare per block (three under a wider run),
  ## so a set of more runs reads faster a byte at a time.

const ScalarProbe {.intdefine: "reniScalarProbe".} = 4
  ## Bytes [findAnyByte] and [rfindAnyByte] test one at a time before the
  ## block loop.

const PrefixProbe {.intdefine: "reniPrefixProbe".} = 2
  ## Starts [findPrefix] tests one at a time before the block loop: where
  ## matches sit close together, the next begins a byte or so on.

const EitherWindow {.intdefine: "reniEitherWindow".} = 256
  ## Bytes [findEither] looks for both of its bytes in before it reads as far
  ## again.

static:
  # A window of 0 never grows, and the scan would not end.
  doAssert EitherWindow > 0

const LeadWindow {.intdefine: "reniLeadWindow".} = 4096
  ## Starts the bucket scan of a ``leadSkip`` [PrefixScan] reads from each
  ## ``lead`` byte ``memchr`` finds before it looks for the next by
  ## ``memchr`` again.  Over text the byte leads most of, each window costs
  ## one ``memchr`` call that returns at once.

const PrefixMemchrAfter {.intdefine: "reniPrefixMemchrAfter".} = 256
  ## Starts [findPrefix] passes over, none with its first byte in its set,
  ## before it looks for a pair by ``memchr``, which reads text that lacks
  ## both bytes several times as fast.

type ByteSetScan* = object
  ## A byte set laid out for the block test: ``runs`` runs, of which the first
  ## ``singles`` are one byte wide.  ``runs`` is 0 when the set is read a byte
  ## at a time, the set itself being the caller's.  Each byte is stored
  ## sixteen times over, the block's width, so a scan loads it rather than
  ## spreading it on every call: a set with a common byte is looked for over
  ## a few bytes at a time, and the spreading cost more than the reading.
  singles*: uint8
  runs*: uint8
  lo*: array[MaxScanRuns, array[16, uint8]] ## Each run's first byte.
  width*: array[MaxScanRuns, array[16, uint8]] ## Each run's last byte less its first.

const
  PairGaveUp* = -2
    ## [findPair]'s answer where its candidates failed too often for the
    ## scan to stay linear; the caller reads on from ``next`` another way.
  PairCredit = 2
    ## What [findPair] may spend at failed candidates for each start it
    ## reads, on top of [PairCandidates] of them, in bytes compared.
  PairFailCost {.intdefine: "reniPairFailCost".} = 16
    ## What a failed candidate costs [findPair] on top of its needle's
    ## length: the compare's call and the branches around it.  Charged the
    ## length alone, a short needle that fails at every other start (``ab_``
    ## over ``b_b_…``) never ran out and read 5 times slower than ``memmem``.
  PairCandidates = 4
    ## Candidates [findPair] may fail before any credit: what the ``memchr``
    ## loop it replaces compared on every call, so a caller that calls it
    ## once per line does not compare more per call than before.

const MaxPrefixLen* = 4 ## Positions a [PrefixScan] tests at once.

const MaxSetPrefixLen* = 3
  ## Positions a [PrefixScan] without buckets tests: [findPrefix]'s set
  ## scan reads two or three.  Only the bucket scan reads a fourth.

const FourBit* = 1'u8
  ## [PrefixScan.shuffle]'s bit for four positions, which no [shuffleWidth]
  ## holds.

type PrefixScan* = ref object
  ## The byte sets of ``len`` bytes one after another, each laid out for the
  ## block test; ``sets`` spells them for the ends of the data.  They are the
  ## first every match consumes (``Regex.prefixScan``), or lie anywhere in its
  ## line and tell of no start (``Regex.lineRun``).  A position is a candidate
  ## where every byte is in its set.
  ##
  ## ``early``: and where the bytes up to one past ASCII are, whatever
  ## follows in ``sets``.  Of a character that may be wider than a byte, what
  ## comes after its first byte is not known there, nor where the next one
  ## begins; a bucket may know it (``shuffle``).
  len*: int
  early*: bool
  sets*: array[MaxPrefixLen, set[uint8]]
  scans*: array[MaxPrefixLen, ByteSetScan]
  shuffle*: uint8
    ## [ShuffleWidth] of the bucket tables below, 0 where the scan reads
    ## ``scans`` instead, plus [FourBit] where ``len`` is 4.  Under ``early`` a bucket holds every byte at the
    ## positions after one past ASCII, or, where its byte past ASCII leads
    ## only the folds of one ASCII letter, their continuation bytes there:
    ## ``(?i)kind``'s ``\xE2`` bucket holds ``[\x04D\x84\xC4][*j\xAA\xEA]``
    ## after it, the rest of ``K`` (``follow`` in the compiler).
  nibLo*, nibHi*: array[MaxPrefixLen, array[16, uint8]]
    ## Up to eight buckets, a bit each: an alternation's branches, and a way's
    ## bytes past ASCII a bucket each where buckets are to spare.  Under
    ## ``Regex.prefixScan`` a bucket holds the starts a branch's match may
    ## have; under ``Regex.lineRun`` it holds a branch's run, which lies
    ## anywhere in a matching line, so a hit there is no start.  Position
    ## ``k`` is in bucket ``b`` where its byte's low nibble has bit ``b`` in
    ## ``nibLo[k]`` and its high nibble in ``nibHi[k]``; a position is a
    ## candidate where some bucket holds at every one from it.  Laid out by
    ## [addBucket].
  rate*: float ## Under ``shuffle``, the share of positions it is expected to leave.
  leadSkip*: bool
    ## Under ``shuffle``, whether every start begins with the byte ``lead``,
    ## which [findBuckets] looks for by ``memchr`` before it reads buckets:
    ## a lead byte past ASCII that the text lacks is read past at
    ## ``memchr``'s speed, one that leads most of the text by the buckets.
  lead*: uint8 ## Under ``leadSkip``, that byte.

func nibbleMasks*(bs: set[uint8]): tuple[lo, hi: uint16] =
  ## The low nibbles of the bytes of ``bs``, a bit each, and their high ones.
  when cpuEndian == littleEndian:
    # Row ``h`` holds the bytes of high nibble ``h``, bit ``l`` the low one.
    let rows = cast[array[16, uint16]](bs)
    for h in 0 ..< 16:
      result.lo = result.lo or rows[h]
      if rows[h] != 0:
        result.hi = result.hi or (1'u16 shl h)
  else:
    for x in bs:
      result.lo = result.lo or (1'u16 shl (x and 15))
      result.hi = result.hi or (1'u16 shl (x shr 4))

func addBucket*(ps: PrefixScan, b: int, sets: openArray[set[uint8]]) =
  ## Bucket ``b`` of ``ps`` takes the starts whose bytes are in ``sets``, one
  ## per position.  It takes more: a byte whose nibbles each come from some
  ## byte of the set.
  for k in 0 ..< min(sets.len, MaxPrefixLen):
    let (lo, hi) = nibbleMasks(sets[k])
    for n in 0 ..< 16:
      if (lo and (1'u16 shl n)) != 0:
        ps.nibLo[k][n] = ps.nibLo[k][n] or uint8(1 shl b)
      if (hi and (1'u16 shl n)) != 0:
        ps.nibHi[k][n] = ps.nibHi[k][n] or uint8(1 shl b)

func initByteSetScan*(bs: set[uint8]): ByteSetScan =
  ## ``bs`` laid out for [findAnyByte] and [rfindAnyByte].  An empty set, a
  ## full one and one of more than [MaxScanRuns] runs are read a byte at a
  ## time: a full one answers at its first byte, but an empty one reads the
  ## whole range, so a caller that may hold one tests it first.  Runs are
  ## found a word at a time, since every compile with a set literal lays one
  ## out.
  var words: array[4, uint64]
  template spell() =
    for b in bs:
      words[b shr 6] = words[b shr 6] or (1'u64 shl (b and 63))

  when nimvm:
    spell()
  else:
    # A set's storage is its bit order only on a little-endian target.
    when cpuEndian == littleEndian:
      words = cast[array[4, uint64]](bs)
    else:
      spell()
  var los, widths: array[MaxScanRuns, uint8]
  var n, ns = 0
  var i = 0
  while i < 256:
    # The next member, at or after ``i``.
    let y = words[i shr 6] shr (i and 63)
    if y == 0:
      i = (i or 63) + 1
      continue
    i += countTrailingZeroBits(y)
    let first = i
    # The first non-member after it; zeros shifted in read as members.
    while i < 256:
      let x = (not words[i shr 6]) shr (i and 63)
      if x == 0:
        i = (i or 63) + 1
      else:
        i += countTrailingZeroBits(x)
        break
    if n == MaxScanRuns or (first == 0 and i == 256):
      return
    los[n] = uint8(first)
    widths[n] = uint8(i - 1 - first)
    if first == i - 1:
      inc ns
    inc n
  result.singles = uint8(ns)
  result.runs = uint8(n)
  # One-byte runs first, each byte spread over a block.
  var k = 0
  for pass in 0 .. 1:
    for r in 0 ..< n:
      if (widths[r] == 0) == (pass == 0):
        for j in 0 ..< 16:
          result.lo[k][j] = los[r]
          result.width[k][j] = widths[r]
        inc k

const BlockScan* =
  defined(amd64) and (defined(c) or defined(cpp)) and not defined(tcc) and
  not defined(reniNoBlockScan)
  ## ``-d:reniNoBlockScan`` reads a byte at a time, as other targets do.  CI
  ## runs ``tests/test_byte_scan.nim`` under it, so that path is built on
  ## x86-64 too.

when BlockScan:
  type M128i {.importc: "__m128i", header: "<emmintrin.h>", bycopy.} = object

  {.push header: "<emmintrin.h>", nodecl.}
  func mmLoadu(p: ptr M128i): M128i {.importc: "_mm_loadu_si128".}
  func mmCmpEq(a, b: M128i): M128i {.importc: "_mm_cmpeq_epi8".}
  func mmSub(a, b: M128i): M128i {.importc: "_mm_sub_epi8".}
  func mmMinU(a, b: M128i): M128i {.importc: "_mm_min_epu8".}
  func mmAnd(a, b: M128i): M128i {.importc: "_mm_and_si128".}
  func mmOr(a, b: M128i): M128i {.importc: "_mm_or_si128".}
  func mmMoveMask(a: M128i): int32 {.importc: "_mm_movemask_epi8".}
  func mmSet1(b: int8): M128i {.importc: "_mm_set1_epi8".}
  {.pop.}

  type Bytes = ptr UncheckedArray[char]

  # Off for the block loops: a run index stays below ``runs``, which
  # [initByteSetScan] keeps within [MaxScanRuns], and the positions within
  # ``[start, size)``.  On, the loops test the index and every sum per run.
  {.push checks: off.}

  template lanes(a: array[16, uint8]): M128i =
    mmLoadu(cast[ptr M128i](unsafeAddr a))

  template inSet(v: M128i, sc: ByteSetScan, ns, n: int): M128i =
    ## Each byte of ``v`` that is in ``sc``, ``n`` runs of which ``ns`` one
    ## byte wide.  A byte ``v`` lies in run ``[lo, lo + w]`` exactly when
    ## ``v - lo``, wrapping, is at most ``w``: unsigned, so the minimum
    ## against ``w`` gives ``v - lo`` back.  Run 0 starts the union, so the
    ## block needs no zero to start from.
    var acc =
      if ns > 0:
        mmCmpEq(v, lanes(sc.lo[0]))
      else:
        let t = mmSub(v, lanes(sc.lo[0]))
        mmCmpEq(mmMinU(t, lanes(sc.width[0])), t)
    for k in 1 ..< ns:
      acc = mmOr(acc, mmCmpEq(v, lanes(sc.lo[k])))
    for k in max(ns, 1) ..< n:
      let t = mmSub(v, lanes(sc.lo[k]))
      acc = mmOr(acc, mmCmpEq(mmMinU(t, lanes(sc.width[k])), t))
    acc

  template blockMasks(data: Bytes, sc: ByteSetScan) {.dirty.} =
    ## Defines ``maskAt(q)``: bit ``i`` set where ``data[q + i]`` is in the
    ## set, for ``i`` in 0..15.
    let ns = int(sc.singles)
    let n = int(sc.runs)
    template maskAt(q: int): uint32 =
      let v = mmLoadu(cast[ptr M128i](addr data[q]))
      cast[uint32](mmMoveMask(inSet(v, sc, ns, n)))

  template pastAscii(sc: ByteSetScan, ns, n: int): bool =
    ## Whether every byte of ``sc`` is past ASCII, so a block of ASCII (most
    ## of a source file) is ruled out by its sign bits alone.  The one-byte
    ## runs come first and the rest after, each in order, so the first of
    ## each is its least.  An ASCII set answers at ``lo[0]``: the bench
    ## items that read ``[0-9]`` this way took 0.28-0.48% more instructions
    ## when both firsts were read first.  Over one file in ten of the GREP
    ## corpus, ``[α-ω]+`` took 236M instructions with its lead bytes read by
    ## the runs alone, 221M of them here, and 58M with the sign bits first
    ## (notes/GREP_WORKLOAD.md §3.18).
    sc.lo[0][0] >= 0x80'u8 and (ns == 0 or ns == n or sc.lo[ns][0] >= 0x80'u8)

  proc findBlocks(data: Bytes, start, size: int, sc: ByteSetScan): int {.noinline.} =
    ## [findAnyByte] over ``[start, size)``, at least sixteen bytes long.
    blockMasks(data, sc)
    var i = start
    if pastAscii(sc, ns, n):
      while i + 32 <= size:
        let a = mmLoadu(cast[ptr M128i](addr data[i]))
        let b = mmLoadu(cast[ptr M128i](addr data[i + 16]))
        if mmMoveMask(mmOr(a, b)) != 0:
          let m =
            cast[uint32](mmMoveMask(inSet(a, sc, ns, n))) or
            (cast[uint32](mmMoveMask(inSet(b, sc, ns, n))) shl 16)
          if m != 0:
            return i + countTrailingZeroBits(m)
        i += 32
    while i + 32 <= size:
      let m = maskAt(i) or (maskAt(i + 16) shl 16)
      if m != 0:
        return i + countTrailingZeroBits(m)
      i += 32
    if i + 16 <= size:
      let m = maskAt(i)
      if m != 0:
        return i + countTrailingZeroBits(m)
      i += 16
    if i < size:
      # The last sixteen bytes, of which those below ``i`` are read already.
      let q = size - 16
      let m = maskAt(q) and not ((1'u32 shl (i - q)) - 1)
      if m != 0:
        return q + countTrailingZeroBits(m)
    -1

  proc rfindBlocks(data: Bytes, start, size: int, sc: ByteSetScan): int {.noinline.} =
    ## [rfindAnyByte] over ``[start, size)``, at least sixteen bytes long.
    blockMasks(data, sc)
    var e = size # Bytes at and past ``e`` are read.
    if pastAscii(sc, ns, n):
      while e - 32 >= start:
        let a = mmLoadu(cast[ptr M128i](addr data[e - 32]))
        let b = mmLoadu(cast[ptr M128i](addr data[e - 16]))
        if mmMoveMask(mmOr(a, b)) != 0:
          let m =
            cast[uint32](mmMoveMask(inSet(a, sc, ns, n))) or
            (cast[uint32](mmMoveMask(inSet(b, sc, ns, n))) shl 16)
          if m != 0:
            return e - 32 + 31 - countLeadingZeroBits(m)
        e -= 32
    while e - 32 >= start:
      let m = maskAt(e - 32) or (maskAt(e - 16) shl 16)
      if m != 0:
        return e - 32 + 31 - countLeadingZeroBits(m)
      e -= 32
    if e - 16 >= start:
      let m = maskAt(e - 16)
      if m != 0:
        return e - 16 + 31 - countLeadingZeroBits(m)
      e -= 16
    if e > start:
      # The first sixteen bytes, of which those at and past ``e`` are read.
      let m = maskAt(start) and ((1'u32 shl (e - start)) - 1)
      if m != 0:
        return start + 31 - countLeadingZeroBits(m)
    -1

  proc findPrefixBlocks(
      data: Bytes,
      start, starts: int,
      ps: PrefixScan,
      plen: static int,
      early: static bool,
  ): int {.noinline.} =
    ## [findPrefix] over the starts ``[start, starts)``, at least sixteen of
    ## them, each with ``plen`` bytes to read.
    template runsOf(k: int): untyped =
      (int(ps.scans[k].singles), int(ps.scans[k].runs))

    let (ns0, n0) = runsOf(0)
    let (ns1, n1) = runsOf(1)
    let (ns2, n2) = runsOf(2)
    template firstAt(q: int): uint32 =
      ## The starts whose first byte is in its set.
      let v0 = mmLoadu(cast[ptr M128i](addr data[q]))
      cast[uint32](mmMoveMask(inSet(v0, ps.scans[0], ns0, n0)))

    template restAt(q: int): uint32 =
      ## The starts whose bytes after the first are in theirs.
      let v1 = mmLoadu(cast[ptr M128i](addr data[q + 1]))
      # Only the sign bits are read: a compare's are its answer, and a byte's
      # own say whether it is past ASCII.
      var m = inSet(v1, ps.scans[1], ns1, n1)
      when plen > 2:
        let v2 = mmLoadu(cast[ptr M128i](addr data[q + 2]))
        var m2 = inSet(v2, ps.scans[2], ns2, n2)
        when early:
          m2 = mmOr(m2, v1)
        m = mmAnd(m, m2)
      when early:
        m = mmOr(m, mmLoadu(cast[ptr M128i](addr data[q])))
      cast[uint32](mmMoveMask(m))

    # A pair's bytes, or a lone one, each in a run of its own.
    let byMemchr = ns0 == n0 and n0 <= 2
    var i = start
    # The first sixteen by themselves, where dense candidates are met.
    block:
      let m = firstAt(i) and restAt(i)
      if m != 0:
        return i + countTrailingZeroBits(m)
      i += 16
    var skipped = 0 # Starts read since the last with a first byte in its set.
    while i + 32 <= starts:
      let h = firstAt(i) or (firstAt(i + 16) shl 16)
      if h == 0:
        i += 32
        skipped += 32
        if byMemchr and skipped >= PrefixMemchrAfter:
          # As far again as was skipped, which bounds what is read twice: the
          # second byte is looked for up to the first's hit, and nothing is
          # kept for the next call.
          var last = i + min(skipped, starts - i)
          for k in 0 ..< n0:
            let q = cMemchr(addr data[i], cint(ps.scans[0].lo[k][0]), csize_t(last - i))
            if q != nil:
              last = cast[int](q) - cast[int](data)
          skipped += last - i
          i = last
      else:
        skipped = 0
        # Half by half: a match in the first needs no more.  Which half ``h``
        # names is not tested, being hard to predict.
        var m = h and restAt(i)
        if m != 0:
          return i + countTrailingZeroBits(m)
        m = (h shr 16) and restAt(i + 16)
        if m != 0:
          return i + 16 + countTrailingZeroBits(m)
        i += 32
    if i + 16 <= starts:
      let m = firstAt(i) and restAt(i)
      if m != 0:
        return i + countTrailingZeroBits(m)
      i += 16
    if i < starts:
      # The last sixteen starts, of which those below ``i`` are read already.
      let q = starts - 16
      let m = firstAt(q) and restAt(q) and not ((1'u32 shl (i - q)) - 1)
      if m != 0:
        return q + countTrailingZeroBits(m)
    -1

  proc findPairBlocks(
      data: Bytes,
      start, starts: int,
      needle: Bytes,
      n, i1, i2: int,
      budget: var int,
      next: var int,
  ): int {.noinline.} =
    ## [findPair] over the starts ``[start, starts)``, at least sixteen of
    ## them, sixteen at a time with SSE2.
    let v1 = mmSet1(cast[int8](needle[i1]))
    let v2 = mmSet1(cast[int8](needle[i2]))
    template maskAt(q: int): uint32 =
      let a = mmLoadu(cast[ptr M128i](addr data[q + i1]))
      let b = mmLoadu(cast[ptr M128i](addr data[q + i2]))
      cast[uint32](mmMoveMask(mmAnd(mmCmpEq(a, v1), mmCmpEq(b, v2))))

    template confirm(q: int, mask: uint32) =
      var m = mask
      while m != 0:
        let c = q + countTrailingZeroBits(m)
        if equalMem(addr data[c], needle, n):
          return c
        budget -= n + PairFailCost
        if budget < 0:
          next = c + 1
          return PairGaveUp
        m = m and (m - 1)

    # Each block earns its credit before its candidates spend it.
    var i = start
    while i + 32 <= starts:
      budget += 32 * PairCredit
      let m = maskAt(i) or (maskAt(i + 16) shl 16)
      if m != 0:
        confirm(i, m)
      i += 32
    if i + 16 <= starts:
      budget += 16 * PairCredit
      let m = maskAt(i)
      if m != 0:
        confirm(i, m)
      i += 16
    if i < starts:
      # The last sixteen starts, of which those below ``i`` are read already
      # and the rest earn their credit here.
      budget += (starts - i) * PairCredit
      let q = starts - 16
      let m = maskAt(q) and not ((1'u32 shl (i - q)) - 1)
      if m != 0:
        confirm(q, m)
    -1

  proc rfindByteBlocks(data: Bytes, start, size: int, c: char): int {.noinline.} =
    ## [rfindByte] over ``[start, size)``, at least sixteen bytes long.
    let want = mmSet1(cast[int8](c))
    template maskAt(q: int): uint32 =
      cast[uint32](mmMoveMask(mmCmpEq(mmLoadu(cast[ptr M128i](addr data[q])), want)))

    var e = size # Bytes at and past ``e`` are read.
    while e - 32 >= start:
      let m = maskAt(e - 32) or (maskAt(e - 16) shl 16)
      if m != 0:
        return e - 32 + 31 - countLeadingZeroBits(m)
      e -= 32
    if e - 16 >= start:
      let m = maskAt(e - 16)
      if m != 0:
        return e - 16 + 31 - countLeadingZeroBits(m)
      e -= 16
    if e > start:
      # The first sixteen bytes, of which those at and past ``e`` are read.
      let m = maskAt(start) and ((1'u32 shl (e - start)) - 1)
      if m != 0:
        return start + 31 - countLeadingZeroBits(m)
    -1

  proc newlineOrHighBlocks(data: Bytes, start, size: int): int {.noinline.} =
    ## [findNewlineOrHigh] over ``[start, size)``, at least sixteen bytes long.
    ## A byte past ASCII has its sign bit set, and so does a ``\n`` once
    ## ORed with its compare, so one move mask reads both.
    let nl = mmSet1(int8('\n'))
    template maskAt(q: int): uint32 =
      let v = mmLoadu(cast[ptr M128i](addr data[q]))
      cast[uint32](mmMoveMask(mmOr(v, mmCmpEq(v, nl))))

    var i = start
    while i + 32 <= size:
      let m = maskAt(i) or (maskAt(i + 16) shl 16)
      if m != 0:
        return i + countTrailingZeroBits(m)
      i += 32
    if i + 16 <= size:
      let m = maskAt(i)
      if m != 0:
        return i + countTrailingZeroBits(m)
      i += 16
    if i < size:
      let q = size - 16
      let m = maskAt(q) and not ((1'u32 shl (i - q)) - 1)
      if m != 0:
        return q + countTrailingZeroBits(m)
    -1

  proc lineTailBlocks(
      data: Bytes, start, size: int, sc: ByteSetScan
  ): int {.noinline.} =
    ## [findLineTail] over ``[start, size)``, at least sixteen bytes long,
    ## ``start`` at least 1.  A block without a ``\n`` is passed over before
    ## the set is tested on the bytes before it.
    let nl = mmSet1(int8('\n'))
    let ns = int(sc.singles)
    let n = int(sc.runs)
    template maskAt(q: int): uint32 =
      let a = mmLoadu(cast[ptr M128i](addr data[q]))
      var m = cast[uint32](mmMoveMask(mmCmpEq(a, nl)))
      if m != 0:
        let b = mmLoadu(cast[ptr M128i](addr data[q - 1]))
        m = m and cast[uint32](mmMoveMask(inSet(b, sc, ns, n)))
      m

    var i = start
    while i + 16 <= size:
      let m = maskAt(i)
      if m != 0:
        return i + countTrailingZeroBits(m)
      i += 16
    if i < size:
      let q = size - 16
      let m = maskAt(q) and not ((1'u32 shl (i - q)) - 1)
      if m != 0:
        return q + countTrailingZeroBits(m)
    -1

  {.pop.}

const ShuffleScan* =
  BlockScan and (defined(gcc) or defined(clang)) and not defined(reniNoShuffleScan)
  ## The bucket scan of [PrefixScan] (``shuffle``), which needs ``pshufb``:
  ## SSSE3, or AVX2 for 32 starts at a time.  Neither is in every x86-64, so
  ## [shuffleWidth] asks the CPU, and the loops are built for their target
  ## alone.  ``-d:reniNoShuffleScan`` leaves it out, as on other compilers.

when ShuffleScan:
  {.
    emit: """/*INCLUDESECTION*/
#include <immintrin.h>
#include <string.h>
"""
  .}
  {.
    emit:
      "/*INCLUDESECTION*/\n#define RENI_PAIR_CREDIT " & $PairCredit &
      "\n#define RENI_PAIR_FAIL_COST " & $PairFailCost & "\n#define RENI_PAIR_GAVE_UP " &
      $PairGaveUp & "\n"
  .}
  {.
    emit: """
/* The bucket scan over the starts [i, starts), of which those within a
   block are read: the first start of the first block with a candidate, or
   -1 with *next at the first start not read.  lo and hi are [4][16], of
   which plen (2 or 3) are read. */
#define RENI_SHUF_BODY(W, VEC, LOADU, SET1, AND, SHUF, SRLI, CMPEQ, ZERO, MOVEMASK, BCAST) \
  VEC m0f = SET1(0x0f), z = ZERO(); \
  VEC l0 = BCAST(lo), h0 = BCAST(hi), l1 = BCAST(lo + 16), h1 = BCAST(hi + 16); \
  VEC l2 = BCAST(lo + 32), h2 = BCAST(hi + 32); \
  for (; i + W <= starts; i += W) { \
    VEC v = LOADU((const VEC*)(d + i)); \
    VEC acc = AND(SHUF(l0, AND(v, m0f)), SHUF(h0, AND(SRLI(v, 4), m0f))); \
    v = LOADU((const VEC*)(d + i + 1)); \
    acc = AND(acc, AND(SHUF(l1, AND(v, m0f)), SHUF(h1, AND(SRLI(v, 4), m0f)))); \
    if (plen > 2) { \
      v = LOADU((const VEC*)(d + i + 2)); \
      acc = AND(acc, AND(SHUF(l2, AND(v, m0f)), SHUF(h2, AND(SRLI(v, 4), m0f)))); \
    } \
    unsigned m = ~(unsigned)MOVEMASK(CMPEQ(acc, z)); \
    if (W == 16) m &= 0xffffu; \
    if (m != 0) return i + __builtin_ctz(m); \
  } \
  *next = i; \
  return -1;

/* The same over four positions, out of line: in the loop of three its
   tables took more registers than there are, and every call of that loop
   then set up a frame for the spills (``(?i)RESULT`` 0.7% more
   instructions). */
#define RENI_SHUF4_BODY(W, VEC, LOADU, SET1, AND, SHUF, SRLI, CMPEQ, ZERO, MOVEMASK, BCAST) \
  VEC m0f = SET1(0x0f), z = ZERO(); \
  VEC l0 = BCAST(lo), h0 = BCAST(hi), l1 = BCAST(lo + 16), h1 = BCAST(hi + 16); \
  VEC l2 = BCAST(lo + 32), h2 = BCAST(hi + 32); \
  VEC l3 = BCAST(lo + 48), h3 = BCAST(hi + 48); \
  for (; i + W <= starts; i += W) { \
    VEC v = LOADU((const VEC*)(d + i)); \
    VEC acc = AND(SHUF(l0, AND(v, m0f)), SHUF(h0, AND(SRLI(v, 4), m0f))); \
    v = LOADU((const VEC*)(d + i + 1)); \
    acc = AND(acc, AND(SHUF(l1, AND(v, m0f)), SHUF(h1, AND(SRLI(v, 4), m0f)))); \
    v = LOADU((const VEC*)(d + i + 2)); \
    acc = AND(acc, AND(SHUF(l2, AND(v, m0f)), SHUF(h2, AND(SRLI(v, 4), m0f)))); \
    v = LOADU((const VEC*)(d + i + 3)); \
    acc = AND(acc, AND(SHUF(l3, AND(v, m0f)), SHUF(h3, AND(SRLI(v, 4), m0f)))); \
    unsigned m = ~(unsigned)MOVEMASK(CMPEQ(acc, z)); \
    if (W == 16) m &= 0xffffu; \
    if (m != 0) return i + __builtin_ctz(m); \
  } \
  *next = i; \
  return -1;

#define RENI_LOAD128(p) _mm_loadu_si128((const __m128i*)(p))
__attribute__((target("ssse3"))) static NI reni_shuf16(
    const unsigned char* d, NI i, NI starts, const unsigned char* lo,
    const unsigned char* hi, int plen, NI* next) {
  RENI_SHUF_BODY(16, __m128i, _mm_loadu_si128, _mm_set1_epi8, _mm_and_si128,
    _mm_shuffle_epi8, _mm_srli_epi16, _mm_cmpeq_epi8, _mm_setzero_si128,
    _mm_movemask_epi8, RENI_LOAD128)
}

__attribute__((target("ssse3"))) static NI reni_shuf16x4(
    const unsigned char* d, NI i, NI starts, const unsigned char* lo,
    const unsigned char* hi, NI* next) {
  RENI_SHUF4_BODY(16, __m128i, _mm_loadu_si128, _mm_set1_epi8, _mm_and_si128,
    _mm_shuffle_epi8, _mm_srli_epi16, _mm_cmpeq_epi8, _mm_setzero_si128,
    _mm_movemask_epi8, RENI_LOAD128)
}

#define RENI_BCAST256(p) _mm256_broadcastsi128_si256(_mm_loadu_si128((const __m128i*)(p)))
__attribute__((target("avx2"))) static NI reni_shuf32(
    const unsigned char* d, NI i, NI starts, const unsigned char* lo,
    const unsigned char* hi, int plen, NI* next) {
  RENI_SHUF_BODY(32, __m256i, _mm256_loadu_si256, _mm256_set1_epi8, _mm256_and_si256,
    _mm256_shuffle_epi8, _mm256_srli_epi16, _mm256_cmpeq_epi8, _mm256_setzero_si256,
    _mm256_movemask_epi8, RENI_BCAST256)
}

__attribute__((target("avx2"))) static NI reni_shuf32x4(
    const unsigned char* d, NI i, NI starts, const unsigned char* lo,
    const unsigned char* hi, NI* next) {
  RENI_SHUF4_BODY(32, __m256i, _mm256_loadu_si256, _mm256_set1_epi8, _mm256_and_si256,
    _mm256_shuffle_epi8, _mm256_srli_epi16, _mm256_cmpeq_epi8, _mm256_setzero_si256,
    _mm256_movemask_epi8, RENI_BCAST256)
}

/* The pair scan over the starts [i, starts), at least 32 of them: a start
   is a candidate where its bytes at i1 and i2 are the needle's, and a hit
   where the whole needle is there.  RENI_PAIR_GAVE_UP with *next at the
   first start not ruled out once *budget runs out.  The constants are
   findPair's. */
__attribute__((target("avx2"))) static NI reni_pair32(
    const unsigned char* d, NI i, NI starts, const unsigned char* nd, NI n,
    NI i1, NI i2, NI* budget, NI* next) {
  __m256i v1 = _mm256_set1_epi8((char)nd[i1]), v2 = _mm256_set1_epi8((char)nd[i2]);
  NI b = *budget;
  #define RENI_PAIR_MASK(q) ((unsigned)_mm256_movemask_epi8(_mm256_and_si256( \
    _mm256_cmpeq_epi8(_mm256_loadu_si256((const __m256i*)(d + (q) + i1)), v1), \
    _mm256_cmpeq_epi8(_mm256_loadu_si256((const __m256i*)(d + (q) + i2)), v2))))
  #define RENI_PAIR_CONFIRM(q, mask) do { \
    unsigned m_ = (mask); \
    while (m_ != 0) { \
      NI c_ = (q) + __builtin_ctz(m_); \
      if (memcmp(d + c_, nd, (size_t)n) == 0) { *budget = b; return c_; } \
      b -= n + RENI_PAIR_FAIL_COST; \
      if (b < 0) { *budget = b; *next = c_ + 1; return RENI_PAIR_GAVE_UP; } \
      m_ &= m_ - 1; \
    } \
  } while (0)
  for (; i + 32 <= starts; i += 32) {
    b += 32 * RENI_PAIR_CREDIT;
    unsigned m = RENI_PAIR_MASK(i);
    if (m != 0) RENI_PAIR_CONFIRM(i, m);
  }
  if (i < starts) {
    b += (starts - i) * RENI_PAIR_CREDIT;
    NI q = starts - 32;
    unsigned m = RENI_PAIR_MASK(q) & ~((1u << (i - q)) - 1u);
    if (m != 0) RENI_PAIR_CONFIRM(q, m);
  }
  #undef RENI_PAIR_MASK
  #undef RENI_PAIR_CONFIRM
  *budget = b;
  return -1;
}

/* findLineTail over [i, size), at least 32 bytes long, i at least 1: the
   first q with d[q] == '\n' and d[q - 1] in the set of n runs, of which the
   first ns one byte wide (lo and w are ByteSetScan's, [8][16]), or -1.  A
   block without a '\n' is passed over before the set is tested. */
__attribute__((target("avx2"))) static NI reni_tail32(
    const unsigned char* d, NI i, NI size, const unsigned char* lo,
    const unsigned char* w, int ns, int n) {
  __m256i nl = _mm256_set1_epi8('\n');
  __m256i vl[8], vw[8];
  for (int k = 0; k < n; k++) {
    vl[k] = RENI_BCAST256(lo + 16 * k);
    vw[k] = RENI_BCAST256(w + 16 * k);
  }
  #define RENI_TAIL_MASK(q, out) do { \
    unsigned m_ = (unsigned)_mm256_movemask_epi8(_mm256_cmpeq_epi8( \
      _mm256_loadu_si256((const __m256i*)(d + (q))), nl)); \
    if (m_ != 0) { \
      __m256i b_ = _mm256_loadu_si256((const __m256i*)(d + (q) - 1)); \
      __m256i acc_ = _mm256_setzero_si256(); \
      for (int k = 0; k < ns; k++) \
        acc_ = _mm256_or_si256(acc_, _mm256_cmpeq_epi8(b_, vl[k])); \
      for (int k = ns; k < n; k++) { \
        __m256i t_ = _mm256_sub_epi8(b_, vl[k]); \
        acc_ = _mm256_or_si256(acc_, _mm256_cmpeq_epi8(_mm256_min_epu8(t_, vw[k]), t_)); \
      } \
      m_ &= (unsigned)_mm256_movemask_epi8(acc_); \
    } \
    out = m_; \
  } while (0)
  for (; i + 32 <= size; i += 32) {
    unsigned m;
    RENI_TAIL_MASK(i, m);
    if (m != 0) return i + __builtin_ctz(m);
  }
  if (i < size) {
    NI q = size - 32;
    unsigned m;
    RENI_TAIL_MASK(q, m);
    m &= ~((1u << (i - q)) - 1u);
    if (m != 0) return q + __builtin_ctz(m);
  }
  #undef RENI_TAIL_MASK
  return -1;
}

static int reni_shuffle_width(void) {
  __builtin_cpu_init();
  if (__builtin_cpu_supports("avx2")) return 32;
  if (__builtin_cpu_supports("ssse3")) return 16;
  return 0;
}
"""
  .}

  proc shuf16(
    d: ptr UncheckedArray[char],
    i, starts: int,
    lo, hi: pointer,
    plen: cint,
    next: var int,
  ): int {.importc: "reni_shuf16", nodecl.}

  proc shuf32(
    d: ptr UncheckedArray[char],
    i, starts: int,
    lo, hi: pointer,
    plen: cint,
    next: var int,
  ): int {.importc: "reni_shuf32", nodecl.}

  proc shuf16x4(
    d: ptr UncheckedArray[char], i, starts: int, lo, hi: pointer, next: var int
  ): int {.importc: "reni_shuf16x4", nodecl.}

  proc shuf32x4(
    d: ptr UncheckedArray[char], i, starts: int, lo, hi: pointer, next: var int
  ): int {.importc: "reni_shuf32x4", nodecl.}

  proc pair32(
    d: ptr UncheckedArray[char],
    i, starts: int,
    needle: ptr UncheckedArray[char],
    n, i1, i2: int,
    budget: var int,
    next: var int,
  ): int {.importc: "reni_pair32", nodecl.}

  proc tail32(
    d: ptr UncheckedArray[char], i, size: int, lo, w: pointer, ns, n: cint
  ): int {.importc: "reni_tail32", nodecl.}

  proc cShuffleWidth(): cint {.importc: "reni_shuffle_width", nodecl.}

const ShuffleWidthCap {.intdefine: "reniShuffleWidth".} = 32
  ## The widest bucket scan to use: ``-d:reniShuffleWidth=16`` tests the
  ## SSSE3 loop on an AVX2 CPU, and ``0`` leaves the scan unused.
static:
  doAssert ShuffleWidthCap in [0, 16, 32], "-d:reniShuffleWidth takes 0, 16 or 32"

when ShuffleScan:
  let cpuShuffleWidth = uint8(min(int(cShuffleWidth()), ShuffleWidthCap))
    ## Asked once, at module init, before any thread compiles a pattern:
    ## ``__builtin_cpu_init`` writes libgcc's CPU model, which threads
    ## asking at once would race on.

proc shuffleWidth*(): uint8 {.inline.} =
  ## Starts the bucket scan reads at a time on this CPU: 32 under AVX2, 16
  ## under SSSE3, else 0 (no bucket scan).
  when ShuffleScan: cpuShuffleWidth else: 0

const PairScan* = BlockScan
  ## Whether [findPair] reads a block at a time; without, the caller keeps
  ## its own scan.

proc findPair*(
    data: ptr UncheckedArray[char],
    start, size: int,
    needle: string,
    i1, i2: int,
    next: var int,
): int =
  ## Index of the first ``needle`` in ``data[start ..< size]``, or -1, or
  ## [PairGaveUp] with ``next`` at the first index not ruled out.  Two bytes
  ## of ``needle``, at ``i1`` and ``i2``, are compared at many starts at once
  ## (the packed pair of Rust's ``memchr::memmem``), and the needle at each
  ## start where both are there.  The caller picks the two least likely bytes.
  ## Where the needle's bytes are common and its start rare (``aab`` in a run
  ## of ``a``), every start is a candidate: once failed ones cost more than
  ## [PairCredit] per start read ([PairFailCost] and the needle's length
  ## each), it gives up, which the caller answers with ``memmem`` to stay
  ## linear.  Needs ``needle.len >= 2``, ``i1 != i2``, both below
  ## ``needle.len``, and sixteen starts, ``size - needle.len + 1 - start``.
  ## Builds without [PairScan] give up at once.
  when PairScan:
    let n = needle.len
    let starts = size - n + 1
    when not defined(release):
      doAssert n >= 2 and i1 != i2 and i1 in 0 ..< n and i2 in 0 ..< n
      doAssert start >= 0 and starts - start >= 16
    let nd = cast[ptr UncheckedArray[char]](unsafeAddr needle[0])
    var budget = PairCandidates * (n + PairFailCost)
    when ShuffleScan:
      if cpuShuffleWidth == 32 and starts - start >= 32:
        return pair32(data, start, starts, nd, n, i1, i2, budget, next)
    findPairBlocks(data, start, starts, nd, n, i1, i2, budget, next)
  else:
    next = start
    PairGaveUp

proc skipFind(
    data: ptr UncheckedArray[char], start, size: int, needle: string
): int {.raises: [].} =
  ## Index of the first ``needle`` in ``data[start ..< size]``, or -1, by
  ## Horspool's skip table: [findNeedle]'s ``memmem`` where the C library
  ## has none, as ``strutils.find`` does there.
  let n = needle.len
  var skip {.noinit.}: array[char, int]
  for ch in char.low .. char.high:
    skip[ch] = n
  for i in 0 ..< n - 1:
    skip[needle[i]] = n - 1 - i
  var i = start
  while i <= size - n:
    if equalMem(addr data[i], unsafeAddr needle[0], n):
      return i
    i += skip[data[i + n - 1]]
  -1

const NeedleCandidates = 4
  ## Places [findNeedle] compares around its least likely byte, under
  ## sixteen starts, before it hands the rest to ``memmem``.

proc findNeedle*(
    data: ptr UncheckedArray[char], start, size: int, needle: string, i1, i2: int
): int {.noinline, raises: [].} =
  ## Index of the first ``needle`` in ``data[start ..< size]``, or -1: by
  ## [findPair] over sixteen starts or more, ``memmem`` once it gives up;
  ## under sixteen, ``memchr`` for the byte at ``i1`` and a compare around
  ## it, then ``memmem``.  ``i1`` and ``i2`` as [findPair] takes them.  Out
  ## of line: the scan calls it once per candidate, and its body kept in
  ## ``engine`` would move gcc's inlining there.
  ##
  ## ``engine.findString`` is the same search for a required string, kept
  ## apart (see there); a change to one belongs in both.
  let n = needle.len
  when not defined(release):
    doAssert n >= 2
  let starts = size - n + 1
  var c = max(start, 0) # The first place not yet ruled out.
  if starts <= c:
    return -1
  template memmemFrom(): int =
    when declared(cMemmem):
      let q = cMemmem(addr data[c], csize_t(size - c), unsafeAddr needle[0], csize_t(n))
      if q == nil:
        -1
      else:
        cast[int](q) -% cast[int](data)
    else:
      skipFind(data, c, size, needle)

  when PairScan:
    if starts - c >= 16:
      let hit = findPair(data, c, size, needle, i1, i2, c)
      if hit != PairGaveUp:
        return hit
      return memmemFrom()
  let b = cint(uint8(needle[i1]))
  for _ in 0 ..< NeedleCandidates:
    if c >= starts:
      return -1
    let q = cMemchr(addr data[c + i1], b, csize_t(starts - c))
    if q == nil:
      return -1
    c = (cast[int](q) -% cast[int](data)) - i1
    if equalMem(addr data[c], unsafeAddr needle[0], n):
      return c
    inc c
  if c >= starts:
    return -1
  memmemFrom()

proc findAnyByte*(
    data: ptr UncheckedArray[char], start, size: int, bs: set[uint8], sc: ByteSetScan
): int {.inline.} =
  ## Index of the first byte of ``bs`` in ``data[start ..< size]``, or -1.
  ## ``sc`` is ``bs`` laid out by [initByteSetScan].
  var i = start
  # The first bytes one at a time: a set that holds a common byte answers
  # there most of the time, before the block loop's setup.
  let probe = min(size, start + ScalarProbe)
  while i < probe:
    if uint8(data[i]) in bs:
      return i
    inc i
  when BlockScan:
    if sc.runs > 0 and size - i >= 16:
      return findBlocks(data, i, size, sc)
  while i < size:
    if uint8(data[i]) in bs:
      return i
    inc i
  -1

proc findEither*(
    data: ptr UncheckedArray[char], start, size: int, a, b: uint8
): int {.noinline.} =
  ## Index of the first ``a`` or ``b`` in ``data[start ..< size]``, or -1.
  ## Each is looked for by ``memchr``, within windows that double: a search to
  ## the end for the one the subject lacks would cost every match of a scan
  ## the rest of the subject (``[>\n]`` over lines without a ``>`` was
  ## quadratic).  This way a call reads within a few times the way to its
  ## hit, plus [EitherWindow], and nothing is kept for the next.
  var i = start
  var window = EitherWindow
  while i < size:
    let stop = i + min(window, size - i)
    var last = stop
    let qa = cMemchr(addr data[i], cint(a), csize_t(last - i))
    if qa != nil:
      last = cast[int](qa) -% cast[int](data)
    # Up to the first's hit only: past it the second changes nothing.
    let qb = cMemchr(addr data[i], cint(b), csize_t(last - i))
    if qb != nil:
      return cast[int](qb) -% cast[int](data)
    if qa != nil:
      return last
    i = stop
    # Only while more is left than a window: doubling past that could overflow
    # a 32-bit ``int``.
    if window < size - i:
      window *= 2
  -1

proc findFirstSet*(
    data: ptr UncheckedArray[char], start, size: int, ps: PrefixScan
): int {.noinline.} =
  ## [findAnyByte] for a one-position ``ps``, which [findPrefix]'s block path
  ## does not take (it reads two positions or three).  Out of line: inlined
  ## into ``types``' ``findRegionFold``, it cost that proc's every call 16
  ## instructions more for a prefix scan.
  when not defined(release):
    # Buckets and ``early`` are not read here: a scan laid out by them
    # would be run on ``sets[0]`` alone.
    doAssert ps.len == 1 and ps.shuffle == 0 and not ps.early
  findAnyByte(data, start, size, ps.sets[0], ps.scans[0])

proc rfindAnyByte*(
    data: ptr UncheckedArray[char], start, size: int, bs: set[uint8], sc: ByteSetScan
): int {.inline.} =
  ## Index of the last byte of ``bs`` in ``data[start ..< size]``, or -1.
  var e = size
  let probe = max(start, size - ScalarProbe)
  while e > probe:
    dec e
    if uint8(data[e]) in bs:
      return e
  when BlockScan:
    if sc.runs > 0 and e - start >= 16:
      return rfindBlocks(data, start, e, sc)
  while e > start:
    dec e
    if uint8(data[e]) in bs:
      return e
  -1

proc rfindByte*(
    data: ptr UncheckedArray[char], start, size: int, c: char
): int {.inline.} =
  ## Index of the last ``c`` in ``data[start ..< size]``, or -1.  A greedy
  ## run hands repetitions back to the byte that must follow it with this.
  ## The last bytes one at a time first: the byte is often close.
  var e = size
  let probe = max(start, size - ScalarProbe)
  while e > probe:
    dec e
    if data[e] == c:
      return e
  when BlockScan:
    if e - start >= 16:
      return rfindByteBlocks(data, start, e, c)
  while e > start:
    dec e
    if data[e] == c:
      return e
  -1

proc findLineTail*(
    data: ptr UncheckedArray[char], start, size: int, tail: set[uint8], sc: ByteSetScan
): int =
  ## Index of the first ``\n`` in ``data[start ..< size]`` that follows a byte
  ## of ``tail``, or -1: the end of the first line from ``start`` on that ends
  ## in one.  ``tail`` holds no ``\n``, so an empty line never ends in it, and
  ## ``sc`` is ``tail`` laid out by [initByteSetScan].  A block is read under
  ## AVX2 where the CPU has it ([shuffleWidth] 32), else under SSE2, and a
  ## block without a ``\n`` is passed over at one compare; a set read a byte
  ## at a time (``sc.runs`` 0) goes from ``\n`` to ``\n`` by ``memchr``.
  ## Line mode's tail-led walk calls it once a line that ends in ``tail``.
  when not defined(release):
    doAssert uint8('\n') notin tail
  var i = max(start, 1)
  when ShuffleScan:
    if cpuShuffleWidth == 32 and sc.runs > 0 and size - i >= 32:
      return tail32(
        data,
        i,
        size,
        unsafeAddr sc.lo,
        unsafeAddr sc.width,
        cint(sc.singles),
        cint(sc.runs),
      )
  when BlockScan:
    if sc.runs > 0 and size - i >= 16:
      return lineTailBlocks(data, i, size, sc)
  while i < size:
    let q = cMemchr(addr data[i], cint('\n'), csize_t(size - i))
    if q == nil:
      return -1
    let k = cast[int](q) -% cast[int](data)
    if uint8(data[k - 1]) in tail:
      return k
    i = k + 1
  -1

func bucketsHold(
    data: ptr UncheckedArray[char], i: int, ps: PrefixScan
): bool {.inline.} =
  ## Whether some bucket of ``ps`` (``shuffle``) holds at the start ``i``,
  ## whose ``len`` bytes are all there.
  var acc = 0xFF'u8
  for k in 0 ..< ps.len:
    let b = uint8(data[i + k])
    acc = acc and ps.nibLo[k][b and 15] and ps.nibHi[k][b shr 4]
  acc != 0

when ShuffleScan:
  proc findBucketsIn(
      data: ptr UncheckedArray[char], start, starts: int, ps: PrefixScan
  ): int {.inline.} =
    ## [findBuckets] without ``leadSkip``.
    var i = start
    let probe = min(starts, start + PrefixProbe)
    while i < probe:
      if bucketsHold(data, i, ps):
        return i
      inc i
    template shuf16Any(d, i, starts, next: untyped): int =
      if (ps.shuffle and FourBit) != 0:
        shuf16x4(d, i, starts, addr ps.nibLo, addr ps.nibHi, next)
      else:
        shuf16(d, i, starts, addr ps.nibLo, addr ps.nibHi, cint(ps.len), next)

    # Four positions by a loop of their own (``reni_shuf32x4``), told by
    # ``shuffle`` itself: a test of ``len`` before every call cost
    # ``(?i)RESULT`` 0.2% more instructions.
    if ps.shuffle == 32 and starts - i >= 32:
      let hit = shuf32(data, i, starts, addr ps.nibLo, addr ps.nibHi, cint(ps.len), i)
      if hit >= 0:
        return hit
    elif ps.shuffle == 32 + FourBit and starts - i >= 32:
      let hit = shuf32x4(data, i, starts, addr ps.nibLo, addr ps.nibHi, i)
      if hit >= 0:
        return hit
    if starts - i >= 16:
      let hit = shuf16Any(data, i, starts, i)
      if hit >= 0:
        return hit
    if i < starts and starts - start >= 16:
      # The last starts as one block ending at ``starts``, as [findBlocks]
      # ends.  Those it reads again held no bucket, so its first hit is new.
      var past: int
      return shuf16Any(data, starts - 16, starts, past)
    while i < starts:
      if bucketsHold(data, i, ps):
        return i
      inc i
    -1

  proc findLeadBuckets(
      data: ptr UncheckedArray[char], start, starts: int, ps: PrefixScan
  ): int {.noinline.} =
    ## [findBuckets] under ``leadSkip``: from each ``lead`` byte ``memchr``
    ## finds, over [LeadWindow] starts at a time.  ``Шерлок|Джон`` over 9 MB
    ## of source code, which lacks ``\xD0``: 0.31 ms by the buckets, 0.06 by
    ## ``memchr``; over Russian text the buckets are 50 times as fast.  Its
    ## own proc: the loop in [findBuckets] cost a bucket scan without it 8
    ## instructions a call (``(?i)RESULT`` +0.6%).
    var i = start
    while i < starts:
      let q = cMemchr(addr data[i], cint(ps.lead), csize_t(starts - i))
      if q == nil:
        return -1
      let k = cast[int](q) -% cast[int](data)
      let e = min(starts, k + LeadWindow)
      let hit = findBucketsIn(data, k, e, ps)
      if hit >= 0:
        return hit
      i = e
    -1

  proc findBuckets(
      data: ptr UncheckedArray[char], start, starts: int, ps: PrefixScan
  ): int {.noinline.} =
    ## [findPrefix] under ``shuffle``, over the starts ``[start, starts)``.
    ## Out of line: in it, the set scan's callers lost up to 9%
    ## (``[0-9][0-9a-f]{3}`` under line mode).
    if ps.leadSkip:
      return findLeadBuckets(data, start, starts, ps)
    findBucketsIn(data, start, starts, ps)

proc findPrefix*(
    data: ptr UncheckedArray[char], start, size: int, ps: PrefixScan
): int =
  ## First index in ``[start, size)`` where ``ps`` holds, reading no byte at
  ## or past ``size``, or -1.  Under ``shuffle``, where its buckets hold
  ## ([bucketsHold]) rather than its ``sets``.  Two positions or more: the
  ## block path reads one as three ([findFirstSet] takes it).
  when not defined(release):
    doAssert ps.len >= 2 or ps.shuffle != 0
    doAssert ps.len <= MaxSetPrefixLen or ps.shuffle != 0
  var i = start
  let starts = size - ps.len + 1
  # Past ``starts`` a whole prefix does not fit, though ``testAt`` may still
  # hold there under ``early``.  No match begins there (the reason is at the
  # bucket path below), so such a hit only costs the matcher an attempt;
  # the set scan keeps testing there as it did before the bucket path.
  let last = if ps.early: size else: starts
  template testAt(i: int) =
    ## Returns ``i`` where ``ps`` holds there.
    block:
      var k = 0
      while i + k < size and uint8(data[i + k]) in ps.sets[k]:
        inc k
        if k == ps.len or ps.early and uint8(data[i + k - 1]) >= 0x80'u8:
          return i

  when ShuffleScan:
    if ps.shuffle != 0:
      # Under ``early`` too: no match begins past ``starts``, nor does a run
      # of ``Regex.lineRun``.  A match, or a run of one, consumes a byte at
      # least for each position up to one past ASCII, and that character at
      # least one for each after it: no character is narrower than the ASCII
      # characters it folds to (``ß`` is two bytes, ``ﬀ`` three).
      return findBuckets(data, start, starts, ps)
  let probe = min(last, start + PrefixProbe)
  while i < probe:
    testAt(i)
    inc i
  when BlockScan:
    if starts - i >= 16:
      let hit =
        if ps.len == 2:
          if ps.early:
            findPrefixBlocks(data, i, starts, ps, 2, true)
          else:
            findPrefixBlocks(data, i, starts, ps, 2, false)
        elif ps.early:
          findPrefixBlocks(data, i, starts, ps, 3, true)
        else:
          findPrefixBlocks(data, i, starts, ps, 3, false)
      if hit >= 0:
        return hit
      i = starts
  while i < last:
    testAt(i)
    inc i
  -1

proc findNewlineOrHigh*(
    data: ptr UncheckedArray[char], start, size: int
): int {.inline.} =
  ## Index of the first ``\n`` or byte past ASCII in ``data[start ..< size]``,
  ## or -1.  Line mode finds a candidate line's end with it, and learns on
  ## the way whether the line holds a byte to check for malformed UTF-8.
  ## Without the block scan, a byte at a time.
  when BlockScan:
    if size - start >= 16:
      return newlineOrHighBlocks(data, start, size)
  var i = start
  while i < size:
    let b = uint8(data[i])
    if b == uint8('\n') or b >= 0x80'u8:
      return i
    inc i
  -1

const MaxChainElems* = 8 ## Elements a [RegionChain] holds at most.

const LeadChainCounted* = 512
  ## Bytes a [LeadChain]'s ``minRun`` looks for, at most: they are read again
  ## at every start, for no step, so this bounds what a start may cost unseen
  ## by ``stepLimit``.  A longer minimum's other bytes are the chain's to read,
  ## or the matcher's where it has no more elements.

const LeadChainMost* = 1024
  ## Bytes [leadChainAt] takes for the counted elements together, at most,
  ## before it answers ``LeadChainLong``, and [leadChainLong] reads on, for
  ## steps.  Not those one read answers for, run by run
  ## (``LeadChainObj.wholeRuns``).

const LeadChainLong* = low(int)
  ## [leadChainAt]'s answer where the read stopped at ``LeadChainMost``.

const LeadChainBytesPerStep* = 64
  ## Counted bytes past ``LeadChainMost`` that cost one step.  A search earns
  ## ``SearchStepsPerByte`` for each byte its start moves, so a start may read
  ## 6,400 more without drawing on the limit.  At a step a byte, as the matcher
  ## charges, ``[a-z]{1,2000}\d+`` ran out of them over 8,000 letters, before
  ## one read answered for a run (``LeadChainObj.wholeRuns``).

type ChainCount = enum ## What [chainRead] does with the counted bytes.
  ccNone ## Nothing: they cannot go past ``LeadChainMost``.
  ccStop ## Stops where they do.
  ccTotal ## Reads them all, and adds them up.

type
  ChainElem* = object
    ## One element of a [RegionChain]: ``min`` to ``max`` (-1 unbounded)
    ## bytes of ``accept``, all ASCII.
    accept*: set[uint8]
    min*, max*: int32

  RegionChain* = ref object
    ## What every match consumes right before the required byte, read
    ## leftwards from it: ``elems[0]`` ends where the byte stands.  Each
    ## element but the last has a width the bytes decide: a fixed one, or a
    ## variable one whose set shares no byte with the next element's (nor,
    ## past next ones that may be empty, with the first beyond them that may
    ## not), so it takes the whole run of its bytes.  The last may not be
    ## empty.  ``complete``: nothing a match consumes comes before
    ## ``elems[len - 1]``.
    len*: int
    complete*: bool
    elems*: array[MaxChainElems, ChainElem]

proc chainStart(
    data: ptr UncheckedArray[char], floor, q: int, ch: RegionChain
): int {.inline.} =
  ## Leftmost start of a match whose required byte is ``data[q]`` that the
  ## bytes ``data[floor ..< q]`` allow by ``ch``: -1 when they allow none,
  ## ``floor`` where they cannot tell (a byte past ASCII, which may belong to
  ## a character of an element's class) or where ``ch`` is not ``complete``.
  ## ``floor`` is a character's first byte.
  template leadNear(low, reach: int): bool =
    # Every byte read is ASCII, but a lead byte up to ``reach`` before
    # ``low`` may take some of them into its character (a malformed one).
    # ``floor`` heads a character, so none before it reaches past it.
    var near = false
    if low - 4 >= floor:
      # One load: a byte past ASCII in the four (or the three nearest).
      var w: uint32
      copyMem(addr w, addr data[low - 4], 4)
      when cpuEndian == littleEndian:
        let mask = if reach >= 4: 0x80808080'u32 else: 0x80808000'u32
      else:
        let mask = if reach >= 4: 0x80808080'u32 else: 0x00808080'u32
      near = (w and mask) != 0
    else:
      for i in max(floor, low - reach) ..< low:
        if uint8(data[i]) >= 0x80'u8:
          near = true
    near

  template refuted(low: int): int =
    # ``low`` is the lowest byte read.
    (if leadNear(low, 3): floor else: -1)

  var p = q
  for j in 0 ..< ch.len:
    let e = addr ch.elems[j]
    if e.min == e.max:
      let n = int(e.min)
      if p - n < floor:
        return refuted(p)
      for i in 1 .. n:
        let b = uint8(data[p - i])
        if b notin e.accept:
          return (if b >= 0x80'u8: floor else: refuted(p - i))
      p -= n
    else:
      var i = p - 1
      while i >= floor and uint8(data[i]) in e.accept:
        dec i
      if i >= floor and uint8(data[i]) >= 0x80'u8:
        # The run may go on through characters past ASCII.
        return floor
      let c = p - 1 - i
      let low = max(i, floor)
      if c < int(e.min):
        return refuted(low)
      if j == ch.len - 1:
        p -= (if e.max >= 0 and c > int(e.max): int(e.max)
        else: c)
      else:
        if e.max >= 0 and c > int(e.max):
          # The next element cannot take the rest of the run.
          return refuted(low)
        p = i + 1
  if ch.complete:
    # ``p`` heads a character, and the last element stopped on the byte
    # before it, unless a lead byte up to four before ``p`` takes either in
    # (the one at ``floor`` too, which heads a character that may be long).
    if leadNear(p, 4): floor else: p
  else:
    floor

proc chainRegion*(
    data: ptr UncheckedArray[char],
    floor, size: int,
    q: var int,
    ch: RegionChain,
    b: uint8,
): int {.noinline.} =
  ## From ``q``, an occurrence of the required byte ``b``, the first one in
  ## ``data[q ..< size]`` that [chainStart] does not rule out, into ``q``
  ## (-1 for none), and the start it allows.  Past an occurrence it rules
  ## out the next is read with the same ``floor``: the chain never walks past
  ## an occurrence, for want of the byte in its sets.  Out of ``engine``'s
  ## translation unit, as the block loops are, and out of line: the scan
  ## calls it once an occurrence, and only for a pattern with a chain.
  while true:
    let lo = chainStart(data, floor, q, ch)
    if lo >= 0:
      return lo
    if q + 1 >= size:
      q = -1
      return floor
    let hit = cMemchr(addr data[q + 1], cint(b), csize_t(size - q - 1))
    if hit == nil:
      q = -1
      return floor
    q = cast[int](hit) -% cast[int](data)

type
  MinRun* = ref object ## A run every match begins with, for [minRunStart].
    n*: int ## Characters in it at least, ``MinRunProbe`` or more.
    accept*: set[uint8] ## The ASCII bytes it takes.
    high*: set[uint8]
      ## The bytes past ASCII that a character it takes may hold, all of
      ## ``0x80 .. 0xBF`` if any: empty where it takes none past ASCII.
    goOn*: bool
      ## Go on past refused starts to the first that has such a run, where
      ## the search has no faster way to the next start.
    gapSet*: set[uint8]
      ## The bytes a start may stand on: ``accept``, and unless ``high`` is
      ## empty every byte past ASCII.
    gap*: ByteSetScan
      ## ``gapSet`` laid out for the block scan, or ``runs`` 0 where its
      ## bytes are too common for one, or strides pass the text faster.

  LeadChain* = ref LeadChainObj ## A [LeadChainObj] a ``Regex`` holds.

  LeadChainObj* = object
    ## What every match consumes first, read rightwards from its start:
    ## ``elems[0]`` begins where the match does.  The rule [RegionChain]
    ## holds, mirrored: each element but the last has a width the bytes
    ## decide, a fixed one or a variable one whose set shares no byte with
    ## the next element's (nor, past next ones that may be empty, with the
    ## first beyond them that may not), so it takes the whole run of its
    ## bytes.  The last may not be empty.  At least two elements, or one that
    ## takes ``MinRunProbe`` characters or more.
    len*: int
    elems*: array[MaxChainElems, ChainElem]
    wholeSteps*: int
      ## Above 0 where the elements are the whole pattern, item for item,
      ## each set the very bytes its item takes ([chainWholeSteps]): a read
      ## where every element stopped on an ASCII byte, its count or the
      ## subject's end is then the match ([leadChainAt]), and the machine's
      ## steps for it are these plus its length.
    farStops*: uint16
      ## Bit ``k`` set where a read refused at element ``k`` rules out every
      ## start before where it stopped, not only those in the first run
      ## ([chainFarStops]).
    scanRuns*: bool
      ## Whether [leadChainAt] reads with [runsScan]: every element takes one
      ## or more bytes, any number of them ([chainRunsOnly]), and the search
      ## has no region to pass refused starts with, which is faster: neither
      ## a required byte's nor a caseless string's (``regionFold``).  Off
      ## under a literal scan too, which steps one byte past every refusal
      ## whatever the read returns ([runsScan]).
    minRun*: MinRun
      ## The first element's minimum as a run to look for, where it is
      ## ``MinRunProbe`` or more, or nil: [leadChainAt] then reads with
      ## [minRunRead].  Nil under a literal scan, as ``scanRuns``.
    leadHigh*: set[uint8] ## The first element's ``MinRun.high``.
    mayPassCount*: bool
      ## Whether the counted elements may take more than ``LeadChainMost``
      ## bytes together, so that the read has to count them.
    wholeRuns*: int
      ## How many elements, from the first on, take the whole run of their
      ## bytes in every match ([chainWholeRuns]), so that one read of those
      ## runs answers for every start in them ([wholeRunRead]).  0 under a
      ## literal scan, as ``scanRuns``.
    detour*: bool
      ## ``minRun != nil or mayPassCount or wholeRuns > 0``: one test for all in
      ## [leadChainAt], where a second cost ``(?:[A-Z][a-z]+\s*){10,100}``
      ## 2.7% of its time.

func chainRunsOnly*(ch: LeadChainObj): bool =
  ## Whether every element takes one or more bytes, any number of them, so
  ## that each reads a whole run; the last may take one byte instead.
  for j in 0 ..< ch.len:
    if ch.elems[j].min != 1:
      return false
    if ch.elems[j].max >= 0 and not (j == ch.len - 1 and ch.elems[j].max == 1):
      return false
  true

func chainWholeRuns*(ch: LeadChainObj): int =
  ## [LeadChainObj.wholeRuns].  An element can only stop where its run does
  ## where its set shares no byte with the next element's, nor, past next ones
  ## that may be empty, with the first's that may not.  [chainPush] holds a
  ## variable element to that, but not a fixed one.
  ##
  ## Up to the first element that may not be empty, where that is a counted
  ## one of such a run: the ones before it that may be empty all are
  ## (``-?[a-z]{600}\d+``).  Else the first alone, if it is a counted one.
  func stopsWithRun(ch: LeadChainObj, k: int): bool =
    if ch.elems[k].max < 2:
      return false
    for j in k + 1 ..< ch.len:
      if ch.elems[k].accept * ch.elems[j].accept != {}:
        return false
      if ch.elems[j].min > 0:
        return true
    false

  var k = 0
  while k < ch.len and ch.elems[k].min == 0:
    inc k
  if k < ch.len and ch.stopsWithRun(k):
    return k + 1
  ord(ch.stopsWithRun(0))

func chainFarStops*(ch: LeadChainObj): uint16 =
  ## [LeadChainObj.farStops].  For a refusal at element ``k``, at ``q``,
  ## each element from 0 to ``k`` must take one or more bytes, any number
  ## of them: the refusal took none (a byte its set refuses), and every
  ## element before took a whole run, ``R_1`` to ``R_(k-1)`` after the
  ## first, as each set shares no byte with the next one's.  A start inside
  ## the first run reads the rest of it and the same runs after it.  One
  ## inside ``R_i`` meets ``R_i`` to ``R_(k-1)`` with elements 0 to
  ## ``k - i - 1``, then ``q`` with element ``k - i``: an element whose set
  ## is the run's reads it whole, as before; one that shares no byte with
  ## it takes nothing and refuses the start there (the run is not empty).
  ## Where every run up to the first such one is met by its own set, and
  ## ``q``, if reached, by element ``k``'s, each start before ``q`` is
  ## refused, so ``q`` is the next start worth trying.  Every byte read was
  ## ASCII: a byte past it ends a run only where the next element takes
  ## nothing.
  ##
  ## ``(?:\w+\s+){3,}`` on ``let x = 1``: refused at ``=``, element 4;
  ## the start at ``x`` would be refused there too.
  for k in 1 ..< ch.len:
    var ok = true
    for j in 0 .. k:
      if ch.elems[j].min != 1 or ch.elems[j].max >= 0:
        ok = false
        break
    var i = 1
    while ok and i < k:
      var j = 0
      while true:
        let a = ch.elems[j].accept
        let b = ch.elems[i + j].accept
        if a == b:
          if i + j == k:
            break # refused at ``q`` by element ``k``'s set
        elif i + j < k and a * b == {}:
          break # refused inside ``R_(i+j)``
        else:
          ok = false
          break
        inc j
      inc i
    if ok:
      result = result or (1'u16 shl k)

# Off: ``q`` stays below ``size`` where it reads, ``j`` below ``ch.len``.
{.push checks: off.}

proc runsRead(
    data: ptr UncheckedArray[char], p, size: int, ch: LeadChain
): int {.inline, raises: [].} =
  ## [leadChainAt]'s read where every element is a run, or the last one
  ## byte ([chainRunsOnly]): no counts, no widths to add up.  A refusal at
  ## the first element refuses ``p`` alone; past it, the first run's end,
  ## as [leadChainAt] answers with no fixed width before an unbounded
  ## element, or where it stopped by ``ch.farStops``.
  var q = p
  var firstEnd = p
  template refused(j: int) =
    if q < size and uint8(data[q]) >= 0x80'u8:
      return -1
    if ((ch.farStops shr j) and 1) != 0:
      return q
    return firstEnd

  let last = ch.len - 1
  for j in 0 ..< last:
    let accept = addr ch.elems[j].accept
    let start = q
    while q < size and uint8(data[q]) in accept[]:
      inc q
    if q == start:
      refused(j)
    if j == 0:
      firstEnd = q
  # Out of the loop, so that the runs before it test no width.
  let accept = addr ch.elems[last].accept
  if ch.elems[last].max < 0:
    let start = q
    while q < size and uint8(data[q]) in accept[]:
      inc q
    if q == start:
      refused(last)
  elif q < size and uint8(data[q]) in accept[]:
    inc q
  else:
    refused(last)
  # As [leadChainAt]: only an unbounded last element may have stopped on a
  # byte past ASCII.
  if ch.wholeSteps > 0 and
      (ch.elems[ch.len - 1].max >= 0 or q >= size or uint8(data[q]) < 0x80'u8):
    return -2 - q
  -1

const MinRunProbe* = 4
  ## The shortest run [minRunStart] looks for.  Over text full of shorter
  ## runs it breaks even with a read from the start at about 3 to 4 bytes.

const MinRunQuiet = 2
  ## Strides of [minRunStart] in a row that met no byte of the run before it
  ## looks for the next one in blocks.

const MinRunBackOff = 32
  ## Strides more before the next look in blocks, after one that passed less
  ## than ``MinRunGain`` strides' bytes: a look costs several strides, which
  ## hex digits in prose do not pay back.

const MinRunGain = 2 ## See ``MinRunBackOff``.

const MinRunLong = 16
  ## The shortest run whose strides are long enough for ``MinRunBackOff``:
  ## under it a look in blocks is the faster whatever it passes.

const MinRunCount* = 6
  ## The shortest run [minRunStart] counts the characters of where they take
  ## more bytes than one.  ``\w{4,}\b`` over Russian and Japanese lost 6-8%
  ## to the count, which refuses too few words there to pay for itself.

proc shortRunEnd(
    data: ptr UncheckedArray[char], s, size: int, run: MinRun
): int {.inline, raises: [].} =
  ## Past the character the run refuses before ``run.n`` characters from
  ## ``s``, or ``size`` where the text ends first: no start before it has such
  ## a run.  -1 where ``n`` characters come first, or one the bytes do not
  ## tell the width of (malformed), which is left to the matcher.  A character
  ## past ASCII is refused by its first byte alone.
  result = s
  for _ in 1 .. run.n:
    if result >= size:
      return size
    let b = uint8(data[result])
    if b < 0x80'u8:
      if b notin run.accept:
        return result + 1
      inc result
      continue
    let width =
      if b < 0xC2'u8 or b > 0xF4'u8:
        return -1
      elif b < 0xE0'u8:
        2
      elif b < 0xF0'u8:
        3
      else:
        4
    if result + width > size:
      return -1
    for i in result + 1 ..< result + width:
      if (uint8(data[i]) and 0xC0'u8) != 0x80'u8:
        return -1
    result += width
    if b notin run.high:
      return
  result = -1

proc minRunStart*(
    data: ptr UncheckedArray[char], p, size, bound: int, run: MinRun, wide: var bool
): int {.noinline, raises: [].} =
  ## The first start at or after ``p`` that ``run`` may stand at, ``size``
  ## where none is left; every start before it is refused.  Unless
  ## ``run.goOn``, only as far as the first refusal carries it.  ``p`` is a
  ## character's first byte, or a position the matcher decodes from as such.
  ##
  ## No start at or past ``bound``, ``size`` or less, is asked for: an answer
  ## there says only that none is left before it.
  ##
  ## The ``n`` bytes from a start are read from the last one back: ``n``
  ## characters take that many bytes or more, so a byte among them that the
  ## run refuses ends every run from the starts up to it, and the next start
  ## is past it.  So a text of shorter runs is read in strides of up to ``n``
  ## bytes, and the strides read no byte twice.
  ##
  ## Digits are rare in prose: there the block scan for the next one passes
  ## the text several times faster than strides of a few bytes, so it takes
  ## over once ``MinRunQuiet`` strides in a row met none, and later again
  ## where it passed little (``MinRunBackOff``).
  ##
  ## ``n`` bytes past ASCII may be fewer characters: from ``MinRunCount`` on
  ## those are counted too ([shortRunEnd]).
  ##
  ## ``wide``: the bytes read do not decide whether a run stands at the
  ## answer.  A byte past ASCII among them may be a character of the run, or
  ## a lead byte before the refused one takes that into its character (a
  ## malformed one).
  wide = false
  let n = run.n
  var s = p
  var known = p ## No refused byte between ``s`` and it.
  var high = -1 ## The last byte of ``run.high`` met.
  var quiet = 0 ## Strides in a row refused by the first byte they read.
  var blocks = run.gap.runs > 0
  let goTo = if run.goOn: bound else: 0 ## Return from here on.

  template leadReaches(last, head: int): bool =
    ## Whether a character from before ``head`` (none from before ``s``) may
    ## reach past ``last``, by the width its lead byte declares.
    var reaches = false
    for i in max(s, head - 3) ..< head:
      let b = uint8(data[i])
      let width =
        if b >= 0xF0'u8:
          4
        elif b >= 0xE0'u8:
          3
        elif b >= 0xC0'u8:
          2
        else:
          1
      if i + width > last:
        reaches = true
    reaches

  while true:
    if n > size - s:
      return size
    let stop = s + n - 1
    var q = stop
    while q >= known:
      let b = uint8(data[q])
      if b notin run.accept:
        if b notin run.high:
          break
        if q > high:
          high = q
      dec q
    if q < known:
      if high < s:
        return s
      let e =
        if n >= MinRunCount:
          shortRunEnd(data, s, size, run)
        else:
          -1
      if e < 0:
        wide = true
        return s
      if e >= size:
        return size
      s = e
      known = s
      if s >= goTo:
        return s
      quiet = min(quiet, 0)
      continue
    var next = q + 1
    if uint8(data[q]) < 0x80'u8:
      if leadReaches(q, q):
        wide = true
        return s
    elif run.high != {}:
      # A lead byte, of a character no run takes, if it is well formed and
      # none before it takes the byte into its own.  A byte of the next
      # character's may be a stray one that is a character by itself.
      let b = uint8(data[q])
      next =
        if b < 0xE0'u8:
          q + 2
        else:
          q + 3
      var whole = next <= size and not leadReaches(q, q)
      if whole:
        for i in q + 1 ..< next:
          if (uint8(data[i]) and 0xC0'u8) != 0x80'u8:
            whole = false
      if not whole:
        wide = true
        return s
    else:
      # Past the rest of the refused character, to the next one's first byte.
      while next < size and (uint8(data[next]) and 0xC0'u8) == 0x80'u8:
        inc next
      if leadReaches(next, next):
        wide = true
        return s
    s = next
    known = max(next, stop + 1)
    if s >= goTo:
      return s
    if q < stop:
      quiet = min(quiet, 0)
    elif blocks:
      inc quiet
      if quiet == MinRunQuiet:
        quiet = 0
        let hit = findAnyByte(data, s, bound, run.gapSet, run.gap)
        if hit < 0:
          return bound
        if leadReaches(hit, hit):
          # No start, or not one the bytes tell: strides from here on, so
          # that this stretch is not looked through again.
          blocks = false
        else:
          if n >= MinRunLong and hit - s < MinRunGain * n:
            quiet = -MinRunBackOff
          s = hit
          known = max(known, hit)

const ChainGapScan = 16
  ## Bytes [leadChainAt] looks through for the next start after a refusal
  ## before it hands the gap to the search's own scans, which read a rare
  ## lead byte faster.

proc runsScan(
    data: ptr UncheckedArray[char], p, size: int, ch: LeadChain
): int {.noinline, raises: [].} =
  ## [runsRead] at ``p``; where it refuses ``p``, on to the next start whose
  ## byte the first element takes, read there too, and so on, so that a
  ## run of refused starts costs the search one call, not a pass of its
  ## loop each.  A refusal's result is then the first start not refused:
  ## one the chain reads through (the search reads it again and goes on),
  ## a byte past ASCII, or one ``ChainGapScan`` bytes past the last
  ## refusal's.  Every start skipped in between was refused: by the chain,
  ## or by a byte the first element does not take, ASCII, so each was a
  ## character's start.
  ##
  ## Not where the search has a required byte's region ([LeadChainObj.scanRuns]):
  ## reading every start up to the next region cost ``(\w+)\s*=\s*(\w+)``
  ## +55% instructions, and bounded by the region's end,
  ## ``[A-Za-z_][A-Za-z0-9_]*\s*=`` +6%.
  result = runsRead(data, p, size, ch)
  if result < 0:
    return
  let lead = addr ch.elems[0].accept
  var s = p
  while true:
    # A refusal of the start alone leaves it on an ASCII byte, the one the
    # first element refused.
    var t =
      if result == s:
        s + 1
      else:
        result
    let gapEnd = min(size, t + ChainGapScan)
    while t < gapEnd and uint8(data[t]) < 0x80'u8 and uint8(data[t]) notin lead[]:
      inc t
    if t >= gapEnd or uint8(data[t]) >= 0x80'u8:
      return t
    let r = runsRead(data, t, size, ch)
    if r < 0:
      return t
    s = t
    result = r

proc chainRead(
    data: ptr UncheckedArray[char],
    p, size: int,
    ch: LeadChain,
    taken: int,
    counts: static ChainCount,
    total: ptr int = nil,
    first: int = 0,
): int {.inline, raises: [].} =
  ## [leadChainAt]'s read of the elements in turn, from ``first`` on.  The
  ## first ``taken`` bytes are known to be that element's, no more than its
  ## minimum.
  ##
  ## Under ``ccStop``, ``LeadChainLong`` where the counted elements go on past
  ## ``LeadChainMost`` bytes.  Under ``ccTotal`` the bytes they took are added
  ## to ``total``.
  var q = p + taken
  when counts == ccStop:
    var room = LeadChainMost
  var jump = p
  var fixed = 0 ## Bytes the elements before the first unbounded one take.
  var skipped = false ## Whether one that may be empty took nothing since.
  for j in first ..< ch.len:
    let e = addr ch.elems[j]
    let lim =
      if e.max < 0:
        high(int)
      else:
        when counts == ccStop:
          min(int(e.max), room)
        else:
          int(e.max)
    var c = if j == first: taken else: 0
    while c < lim and q < size and uint8(data[q]) in e.accept:
      inc q
      inc c
    when counts == ccStop:
      if e.max >= 0:
        room -= c
        if room == 0 and c < int(e.max):
          return LeadChainLong
    elif counts == ccTotal:
      if e.max >= 0:
        total[] += c
    if fixed >= 0:
      if e.min == 0 and c == 0 and j + 1 < ch.len:
        # Its set shares no byte with any element after it up to the first
        # that may not be empty ([chainPush]), so where those read from
        # ``s`` plus ``fixed`` inside the next run, it takes nothing there
        # either.  Only the next unbounded element's run, though: past a
        # fixed one the bytes may be another element's.
        skipped = true
      elif e.max < 0:
        jump = max(p, q - fixed)
        fixed = -1
      elif e.min == e.max and not skipped:
        fixed += c
      else:
        fixed = -1
    if c < int(e.min):
      # A byte past ASCII that stopped the run may begin a character of
      # the class.  One that stopped an element that may be empty reaches
      # the next element, and in the end the last, which may not be.
      if q < size and uint8(data[q]) >= 0x80'u8:
        return -1
      return jump
  if ch.wholeSteps > 0:
    # Every element took what it may: one stopped on a byte past ASCII
    # left the rest nothing to read there, and the last, which may not be
    # empty, would have refused above.  So only the last may have stopped
    # on one, and only an unbounded one: a leaf stops at its one byte.
    if ch.elems[ch.len - 1].max >= 0 or q >= size or uint8(data[q]) < 0x80'u8:
      return -2 - q
  -1

proc chainReadCounting(
    data: ptr UncheckedArray[char], p, size: int, ch: LeadChain, taken: int
): int {.noinline, raises: [].} =
  ## [chainRead] under ``ch.mayPassCount``, out of line: few chains are.
  chainRead(data, p, size, ch, taken, ccStop)

proc wholeRunRead(
    data: ptr UncheckedArray[char],
    p, size: int,
    ch: LeadChain,
    taken, bound: int,
    total: ptr int = nil,
): int {.noinline, raises: [].} =
  ## [leadChainAt] under ``ch.wholeRuns``.  Every match that starts in the run
  ## takes it to its end, so from there on each of those starts reads the same
  ## bytes: what refuses one there refuses all.  A start further from the end
  ## than the maximum is refused too, whatever follows.  So the read goes past
  ## every start it refuses, and takes no more than twice the run's bytes over
  ## all of them, with no step to charge.  Stopping at the maximum instead,
  ## ``[a-z]{1,5000}\d+`` read 5,000 bytes at each start of a longer run.
  ##
  ## Likewise for each further run of ``ch.wholeRuns``.  All but the last of
  ## them may be empty, and no two sets up to it share a byte: a start inside
  ## one run takes nothing by the elements before that run's, then its rest
  ## and the same runs after it.  So a refusal at or past a run refuses every
  ## start before that run too.
  ##
  ## No start at or past ``bound``, itself past ``p``, is asked for, as in
  ## [minRunStart]: the read stops where the run is too long for any before
  ## it.  With ``total``, the elements past the first are read whole, as by
  ## [leadChainLong].
  ##
  ## Where the first element may be empty and takes nothing, ``p`` is in no
  ## run of its own, and [chainRead] answers for the whole chain: it goes past
  ## the next unbounded element's run, which ``[-+]{0,2}\d+[.]\d+`` read to
  ## its end again at every digit.
  var q = p + taken
  for j in 0 ..< ch.wholeRuns:
    let e = addr ch.elems[j]
    let start = if j == 0: p else: q
    var stop = size
    if e.max >= 0:
      # One byte more than fits from the last start before ``bound``, or from
      # ``start`` where the runs before this one went past that.
      let last = max(bound, start + 1)
      if size - last > int(e.max):
        stop = last + int(e.max)
    while q < stop and uint8(data[q]) in e.accept:
      inc q
    if e.max >= 0 and q - start > int(e.max):
      return q - int(e.max)
    if q - start < int(e.min):
      # A byte past ASCII may go on with the run, as in [chainRead].
      if q < size and uint8(data[q]) >= 0x80'u8:
        return -1
      return q
  if q == p:
    return
      if total != nil:
        chainRead(data, p, size, ch, 0, ccTotal, total)
      elif ch.mayPassCount:
        chainReadCounting(data, p, size, ch, 0)
      else:
        chainRead(data, p, size, ch, 0, ccNone)
  let rest =
    if total != nil:
      chainRead(data, q, size, ch, 0, ccTotal, total, first = ch.wholeRuns)
    elif ch.mayPassCount:
      chainRead(data, q, size, ch, 0, ccStop, first = ch.wholeRuns)
    else:
      chainRead(data, q, size, ch, 0, ccNone, first = ch.wholeRuns)
  if rest < 0:
    return rest
  # Where the rest would go on from is a start of its own, not of these runs.
  # But where it passed the run of an unbounded element right after the first,
  # no start in that run can match: the two sets share no byte, so the first
  # takes nothing there, and where it may, the same bytes refuse the rest.
  # The search read ``\w{2}\s+\d``'s long gaps a second time, 1.9x slower.
  if ch.wholeRuns == 1 and ch.elems[1].max < 0: rest else: q

proc leadChainLong*(
    data: ptr UncheckedArray[char], p, size: int, ch: LeadChain, total: var int
): int {.noinline, raises: [].} =
  ## [leadChainAt] where it answered ``LeadChainLong`` for ``p``: the elements
  ## read whole, and the bytes the counted ones took added to ``total``, for
  ## the caller to charge: not those of ``ch.wholeRuns``.
  if ch.wholeRuns > 0:
    return wholeRunRead(data, p, size, ch, 0, size, addr total)
  chainRead(data, p, size, ch, 0, ccTotal, addr total)

proc minRunRead(
    data: ptr UncheckedArray[char], p, size: int, ch: LeadChain, bound: int
): int {.noinline, raises: [].} =
  ## [leadChainAt] under ``ch.minRun``: the next start that run may stand at,
  ## or where that is ``p`` the rest of the chain read from the run's end.
  ## ``bound``, as [minRunStart] reads it, comes last: ahead of ``ch`` it
  ## cost [leadChainAt] three instructions a call, whatever it read.
  var wide: bool
  let s = minRunStart(data, p, size, bound, ch.minRun, wide)
  if s != p:
    return s
  if wide or ch.len == 1:
    return -1
  if ch.wholeRuns > 0:
    return wholeRunRead(data, p, size, ch, ch.minRun.n, bound)
  if ch.mayPassCount:
    return chainReadCounting(data, p, size, ch, ch.minRun.n)
  chainRead(data, p, size, ch, ch.minRun.n, ccNone)

proc leadChainAt*(
    data: ptr UncheckedArray[char], p, size: int, ch: LeadChain
): int {.noinline, raises: [].} =
  ## -1 where the bytes from ``p`` may begin a match by ``ch``; else they
  ## rule out a match at ``p``, and the result is the next start worth
  ## trying, ``p`` or past it.  Past it where the first unbounded element
  ## has only fixed-width ones before it, ``n`` bytes in all, or ones that
  ## may be empty and took nothing right before it: a start ``s``
  ## up to its run's end ``e`` less ``n`` reads those ``n`` bytes inside the
  ## run (or is refused by them), then the same run to ``e``, shorter but
  ## for the same refusal, and the same bytes past it.  A byte past ASCII
  ## where an element reads is -1: it may begin a character of the
  ## element's class.  Every byte read before it is a one-byte character,
  ## ``p`` being a character's first byte or a position the matcher decodes
  ## from as such.  Out of ``engine``'s translation unit and out of line, as
  ## [chainRegion].
  ##
  ## -2 less the end where ``ch.wholeSteps`` is set and every element
  ## stopped on an ASCII byte, its count or the subject's end: the bytes
  ## then decide the whole match, ``p`` to that end.
  ##
  ## ``LeadChainLong`` where ``ch.mayPassCount`` and the counted elements go on
  ## past ``LeadChainMost`` bytes: [leadChainLong] then answers.
  ##
  ## Where ``ch.scanRuns``, [runsScan] answers, which may go on past ``p``.
  ##
  ## Where ``ch.minRun``, [minRunRead] answers, which may go on past ``p``
  ## too.
  ##
  ## Where ``ch.wholeRuns``, [wholeRunRead] answers: past every start of the
  ## first run that it refuses.
  if ch.scanRuns:
    return runsScan(data, p, size, ch)
  if ch.detour:
    if ch.minRun != nil:
      return minRunRead(data, p, size, ch, size)
    if ch.wholeRuns > 0:
      return wholeRunRead(data, p, size, ch, 0, size)
    return chainReadCounting(data, p, size, ch, 0)
  chainRead(data, p, size, ch, 0, ccNone)

proc leadChainPlain*(
    data: ptr UncheckedArray[char], p, size, bound: int, ch: LeadChain
): int {.noinline, raises: [].} =
  ## [leadChainBefore] without the look for ``ch.minRun``, for a search that
  ## has turned it off: the elements still pass a long run of refused starts
  ## in one read, where the matcher would run out of steps.  Two elements or
  ## more: one alone has nothing past its run to refuse a start by.
  if ch.wholeRuns > 0:
    return wholeRunRead(data, p, size, ch, 0, bound)
  if ch.mayPassCount:
    return chainReadCounting(data, p, size, ch, 0)
  chainRead(data, p, size, ch, 0, ccNone)

proc leadChainBefore*(
    data: ptr UncheckedArray[char], p, size, bound: int, ch: LeadChain
): int {.noinline, raises: [].} =
  ## [leadChainAt] for a scan that tries no start at or past ``bound``: the
  ## walk to the next ``ch.minRun``, or through a run no start before it can
  ## take (``ch.wholeRuns``), ends there.  ``dist_scan``'s hand-over
  ## scans a stretch at a time, and each one read on to the next run, or to
  ## the subject's end, for the next to read again: ``[A-Z]{8}[0-9]`` took
  ## twice the time.  A proc of its own, so that the plain search passes no
  ## bound.
  if ch.minRun != nil and not ch.scanRuns:
    return minRunRead(data, p, size, ch, bound)
  if ch.wholeRuns > 0:
    return wholeRunRead(data, p, size, ch, 0, bound)
  leadChainAt(data, p, size, ch)

{.pop.}

const MaxFoldNeedle* = 16
  ## Longest needle [findFoldNeedle] takes: it compares a candidate whole,
  ## with no ``memmem`` to give up to, so its length bounds the work per
  ## start.

# Off: the starts stay below ``starts``, so every read is within ``size``,
# and ``mask`` is as long as ``needle``.
{.push checks: off.}

func foldEqual(
    data: ptr UncheckedArray[char], c: int, needle, mask: string
): bool {.inline.} =
  ## Whether each byte of ``data`` from ``c``, ORed with ``mask``'s, is
  ## ``needle``'s.
  for i in 0 ..< needle.len:
    if (uint8(data[c + i]) or uint8(mask[i])) != uint8(needle[i]):
      return false
  true

proc foldNeedleAt*(
    data: ptr UncheckedArray[char], size, p: int, needle, mask: string
): bool {.noinline, raises: [].} =
  ## Whether [findFoldNeedle] would find ``needle`` at ``p``.  Out of line,
  ## as [findFoldNeedle] is: in ``engine`` the compare moved gcc's inlining
  ## of ``pushChoice`` into ``runMachine`` (bench items +0.4% Ir).
  p >= 0 and p + needle.len <= size and foldEqual(data, p, needle, mask)

proc findFoldNeedle*(
    data: ptr UncheckedArray[char], start, size: int, needle, mask: string, i1, i2: int
): int {.noinline, raises: [].} =
  ## Index of the first place in ``data[start ..< size]`` whose bytes, each
  ## ORed with ``mask``'s, are ``needle``'s, or -1: a string an ASCII letter
  ## of which stands for both its cases (``mask`` 0x20 there, ``needle`` the
  ## lower case), the rest for their own byte (``mask`` 0).  The bytes at
  ## ``i1`` and ``i2`` are compared at sixteen starts at once, as [findPair]
  ## does, and the whole at each start where both are there.  Needs
  ## ``2 <= needle.len <= MaxFoldNeedle`` and ``i1 != i2``.
  let n = needle.len
  when not defined(release):
    doAssert n >= 2 and n <= MaxFoldNeedle and mask.len == n
    doAssert i1 != i2 and i1 in 0 ..< n and i2 in 0 ..< n
  let starts = size - n + 1
  var i = max(start, 0)
  if starts <= i:
    return -1
  when BlockScan:
    if starts - i >= 16:
      let v1 = mmSet1(cast[int8](needle[i1]))
      let v2 = mmSet1(cast[int8](needle[i2]))
      let m1 = mmSet1(cast[int8](mask[i1]))
      let m2 = mmSet1(cast[int8](mask[i2]))
      template maskAt(q: int): uint32 =
        let a = mmOr(mmLoadu(cast[ptr M128i](addr data[q + i1])), m1)
        let b = mmOr(mmLoadu(cast[ptr M128i](addr data[q + i2])), m2)
        cast[uint32](mmMoveMask(mmAnd(mmCmpEq(a, v1), mmCmpEq(b, v2))))

      template confirm(q: int, bits: uint32) =
        var m = bits
        while m != 0:
          let c = q + countTrailingZeroBits(m)
          if foldEqual(data, c, needle, mask):
            return c
          m = m and (m - 1)

      while i + 32 <= starts:
        let m = maskAt(i) or (maskAt(i + 16) shl 16)
        if m != 0:
          confirm(i, m)
        i += 32
      if i + 16 <= starts:
        let m = maskAt(i)
        if m != 0:
          confirm(i, m)
        i += 16
      if i < starts:
        let q = starts - 16
        let m = maskAt(q) and not ((1'u32 shl (i - q)) - 1)
        if m != 0:
          confirm(q, m)
      return -1
  while i < starts:
    if foldEqual(data, i, needle, mask):
      return i
    inc i
  -1

{.pop.}
