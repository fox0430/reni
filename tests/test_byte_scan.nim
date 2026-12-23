## The block scan for a byte set (``reni/byte_scan``), and the searches that
## read it: the scan's lead set, a required byte set and line mode's search
## for lines.  Each is checked against a byte at a time: the scan helpers
## against a loop, and a search against the same ``Regex`` with its layouts
## cleared, which the search then reads a byte at a time.

import std/[bitops, importutils, random, strutils, times, unittest, unicode]

import reni
import reni/byte_scan {.all.}
import reni/compiler {.all.}
import reni/types {.all.}
import reni/engine {.all.}

privateAccess(Regex)
privateAccess(MatchContext)
privateAccess(RunWalk)
privateAccess(MatchPrefix)
privateAccess(FoldFollow)

proc firstFrom(s: string, r: Regex, start: int): (bool, Span) =
  let m = search(s, r, start)
  (m.found, (if m.found: m.matchSpan else: Span()))

proc spansOf(ctx: MatchContext, s: string, r: Regex): seq[Span] =
  ## Every match ``scanNext`` hands back.
  var sc = initMatchScanner(s)
  var m: Match
  while scanNext(sc, ctx, s, r, m):
    result.add m.matchSpan

proc ctxFrom(ctx: MatchContext, s: string, r: Regex, start: int): (bool, Span) =
  var m: Match
  let found = searchIntoCtx(ctx, s, r, m, start)
  (found, (if found: m.matchSpan else: Span()))

proc withRegion(r: Regex): Regex =
  ## ``r`` with the region and chain its byte allows, which the compiler
  ## drops under a prefix scan (the gate before ``initRegex`` in ``re``).
  result = r
  var path: seq[int32]
  var folded = false
  result.requiredByte = requiredByteRegion(
    r.ast, r.flags, extractRequiredByte(r.ast, r.flags), path, folded
  )
  result.regionChain = regionChainOf(r.ast, r.flags, result.requiredByte, path, true)

proc withoutFoldRegion(r: Regex): Regex =
  ## ``r`` without the region a caseless string starts ([Regex.regionFold]),
  ## or what its leading repeats are followed by ([Regex.regionScan]).
  result = r
  if r.regionFold.kind != rlNone:
    result.regionFold = RequiredLiteral()
    result.regionScan = nil
    result.requiredByte.regionOk = false
    result.requiredByte.prefix = {}

proc naiveFind(s: string, start, size: int, bs: set[uint8]): int =
  for i in start ..< size:
    if uint8(s[i]) in bs:
      return i
  -1

proc naiveRfind(s: string, start, size: int, bs: set[uint8]): int =
  for i in countdown(size - 1, start):
    if uint8(s[i]) in bs:
      return i
  -1

proc bytesOf(s: string): ptr UncheckedArray[char] =
  cast[ptr UncheckedArray[char]](unsafeAddr s[0])

proc randomSet(r: var Rand, runs: int): set[uint8] =
  for _ in 0 ..< runs:
    let lo = r.rand(255)
    let hi = min(255, lo + (if r.rand(1) == 0: 0 else: r.rand(20)))
    for b in lo .. hi:
      result.incl uint8(b)

suite "initByteSetScan":
  test "one-byte runs come first":
    let sc = initByteSetScan({uint8('b') .. uint8('d'), uint8('q'), uint8('z')})
    check sc.runs == 3
    check sc.singles == 2
    check sc.lo[0][0] == uint8('q')
    check sc.lo[1][15] == uint8('z')
    check sc.lo[2][7] == uint8('b')
    check sc.width[2][0] == 2

  test "laid out at compile time as at run time":
    const ct =
      initByteSetScan({0'u8 .. 3'u8, uint8('q'), 64'u8 .. 70'u8, 250'u8 .. 255'u8})
    let rt =
      initByteSetScan({0'u8 .. 3'u8, uint8('q'), 64'u8 .. 70'u8, 250'u8 .. 255'u8})
    check ct == rt
    check ct.runs == 4

  test "a set the block scan does not take":
    check initByteSetScan({}).runs == 0
    check initByteSetScan({0'u8 .. 255'u8}).runs == 0
    var nine: set[uint8]
    for i in 0 ..< MaxScanRuns + 1:
      nine.incl uint8(2 * i)
    check initByteSetScan(nine).runs == 0
    nine.excl uint8(2 * MaxScanRuns)
    check initByteSetScan(nine).runs == MaxScanRuns

  test "a run that reaches 0 or 255":
    let sc = initByteSetScan({0'u8 .. 3'u8, 250'u8 .. 255'u8})
    check sc.runs == 2
    let s = "\x04abc\xF9xyz\x05abcdefghijklmnopq\xFAr"
    check findAnyByte(bytesOf(s), 0, s.len, {0'u8 .. 3'u8, 250'u8 .. 255'u8}, sc) ==
      s.len - 2

suite "findAnyByte and rfindAnyByte":
  test "agree with a byte at a time":
    var r = initRand(20261120)
    for round in 0 ..< 400:
      let bs = randomSet(r, 1 + r.rand(MaxScanRuns + 2))
      let sc = initByteSetScan(bs)
      # Mostly bytes outside the set, so a hit lies anywhere in a block.
      let n = r.rand(90)
      var s = newString(n)
      for i in 0 ..< n:
        s[i] =
          if r.rand(15) == 0:
            char(r.rand(255))
          else:
            char(uint8(r.rand(255)) xor 0x55'u8)
      if n == 0:
        continue
      for start in 0 .. n:
        for size in [n, max(start, n - 1), min(n, start + 16), min(n, start + 17)]:
          check findAnyByte(bytesOf(s), start, size, bs, sc) ==
            naiveFind(s, start, size, bs)
          check rfindAnyByte(bytesOf(s), start, size, bs, sc) ==
            naiveRfind(s, start, size, bs)

  test "a set past ASCII agrees over ASCII, whose blocks its sign bits rule out":
    var r = initRand(20261202)
    for round in 0 ..< 400:
      var bs: set[uint8]
      for _ in 0 .. r.rand(MaxScanRuns + 1):
        let lo = 0x80 + r.rand(127)
        for b in lo .. min(255, lo + (if r.rand(1) == 0: 0 else: r.rand(20))):
          bs.incl uint8(b)
      let sc = initByteSetScan(bs)
      # ASCII but for a byte past it now and then, in the set or not.
      let n = 1 + r.rand(120)
      var s = newString(n)
      for i in 0 ..< n:
        s[i] =
          if r.rand(30) == 0:
            char(0x80 + r.rand(127))
          else:
            char(r.rand(127))
      for start in 0 .. n:
        for size in [n, max(start, n - 1), min(n, start + 32), min(n, start + 33)]:
          check findAnyByte(bytesOf(s), start, size, bs, sc) ==
            naiveFind(s, start, size, bs)
          check rfindAnyByte(bytesOf(s), start, size, bs, sc) ==
            naiveRfind(s, start, size, bs)
    let bs = {0xCE'u8, 0xCF, 0xE0, 0xF0}
    let sc = initByteSetScan(bs)
    check sc.runs > 0
    for n in [16, 31, 32, 33, 63, 64, 65, 96]:
      for at in 0 ..< n:
        for hit in [0xCF'u8, 0xF0]:
          var s = newString(n)
          for i in 0 ..< n:
            s[i] = 'a'
          if at > 0:
            s[at - 1] = '\xC3' # past ASCII, out of the set
          s[at] = char(hit)
          for start in 0 .. n:
            check findAnyByte(bytesOf(s), start, n, bs, sc) ==
              (if start <= at: at else: -1)
            check rfindAnyByte(bytesOf(s), start, n, bs, sc) ==
              (if start <= at: at else: -1)

  test "a hit at each place in and around a block":
    let bs = {uint8('q'), uint8('x') .. uint8('z')}
    let sc = initByteSetScan(bs)
    for n in [16, 17, 31, 32, 33, 47, 48, 64, 70]:
      for at in 0 ..< n:
        var s = newString(n)
        for i in 0 ..< n:
          s[i] = 'a'
        s[at] = (if at mod 2 == 0: 'q' else: 'y')
        for start in 0 .. n:
          check findAnyByte(bytesOf(s), start, n, bs, sc) ==
            (if start <= at: at else: -1)
          check rfindAnyByte(bytesOf(s), start, n, bs, sc) ==
            (if start <= at: at else: -1)

suite "findEither":
  test "agrees with a byte at a time":
    # Hits around where a window ends, and past several.
    var r = initRand(20261221)
    for _ in 0 ..< 3_000:
      var s = repeat('.', r.rand(1 .. 3_000))
      for _ in 0 ..< r.rand(3):
        s[r.rand(s.high)] = sample(r, "ab")
      let start = r.rand(s.len)
      let size = r.rand(start .. s.len)
      check findEither(bytesOf(s), start, size, uint8('a'), uint8('b')) ==
        naiveFind(s, start, size, {uint8('a'), uint8('b')})

  test "a hit at each place around the first windows":
    for at in 0 ..< 4 * EitherWindow:
      var s = repeat('.', 4 * EitherWindow)
      s[at] = 'b'
      check findEither(bytesOf(s), 0, s.len, uint8('a'), uint8('b')) == at
      check findEither(bytesOf(s), 0, s.len, uint8('b'), uint8('a')) == at
      check findEither(bytesOf(s), 0, at, uint8('a'), uint8('b')) == -1

suite "findNewlineOrHigh":
  test "a newline or a byte past ASCII at each place in and around a block":
    for n in [1, 15, 16, 17, 31, 32, 33, 47, 48, 64, 70]:
      for at in 0 ..< n:
        for hit in ['\n', '\x80', '\xFF', '\xC3']:
          var s = newString(n)
          for i in 0 ..< n:
            s[i] = char(0x0B + i mod 0x70) # ASCII, never a newline
          s[at] = hit
          for start in 0 .. n:
            check findNewlineOrHigh(bytesOf(s), start, n) ==
              (if start <= at: at else: -1)

  test "the first of several":
    let s = "abcdefghijklmnopqrstuvwxyz\xE9abc\ndef\x80"
    check findNewlineOrHigh(bytesOf(s), 0, s.len) == 26
    check findNewlineOrHigh(bytesOf(s), 27, s.len) == 30
    check findNewlineOrHigh(bytesOf(s), 31, s.len) == 34
    check findNewlineOrHigh(bytesOf(s), 31, 34) == -1

proc naiveLineTail(s: string, start, size: int, tail: set[uint8]): int =
  for q in max(start, 1) ..< size:
    if s[q] == '\n' and uint8(s[q - 1]) in tail:
      return q
  -1

suite "rfindByte":
  test "a hit at each place in and around a block":
    for n in [1, 4, 5, 15, 16, 17, 20, 31, 32, 33, 47, 48, 64, 70]:
      for at in 0 ..< n:
        for hit in ['=', '\x80', '\xFF', '\0']:
          var s = newString(n)
          for i in 0 ..< n:
            s[i] = char(0x41 + i mod 0x30) # ASCII, never ``=`` nor NUL
          s[at] = hit
          for start in 0 .. n:
            for size in start .. n:
              check rfindByte(bytesOf(s), start, size, hit) ==
                (if start <= at and at < size: at else: -1)

  test "the last of several":
    let s = "a=bcdefghijklmnopqrstuvwxyz=abcdefghijklmnopqrstuvwxyz=ab"
    check rfindByte(bytesOf(s), 0, s.len, '=') == 54
    check rfindByte(bytesOf(s), 0, 54, '=') == 27
    check rfindByte(bytesOf(s), 0, 27, '=') == 1
    check rfindByte(bytesOf(s), 2, 27, '=') == -1

suite "findLineTail":
  test "agrees with a byte at a time":
    var r = initRand(20261207)
    for round in 0 ..< 400:
      let tail = randomSet(r, 1 + r.rand(MaxScanRuns + 2)) - {uint8('\n')}
      let sc = initByteSetScan(tail)
      # Lines of a few bytes, mostly outside the set, and empty ones.
      let n = r.rand(120)
      var s = newString(n)
      for i in 0 ..< n:
        s[i] =
          case r.rand(9)
          of 0, 1:
            '\n'
          of 2:
            char(r.rand(255))
          else:
            char(uint8(r.rand(255)) xor 0x55'u8)
      if n == 0:
        continue
      for start in 0 .. n:
        for size in [
          n,
          max(start, n - 1),
          min(n, start + 16),
          min(n, start + 17),
          min(n, start + 32),
          min(n, start + 33),
        ]:
          check findLineTail(bytesOf(s), start, size, tail, sc) ==
            naiveLineTail(s, start, size, tail)

  test "a hit at each place in and around a block":
    for tail in [
      {uint8(' ')},
      {9'u8, 32'u8},
      {9'u8 .. 13'u8, 32'u8} - {10'u8},
      {uint8('{')},
      {
        0x30'u8 .. 0x39'u8,
        0x41'u8 .. 0x5A'u8,
        0x5F'u8,
        0x61'u8 .. 0x7A'u8,
        0x80'u8 .. 0xFF'u8,
      },
    ]:
      let sc = initByteSetScan(tail)
      check sc.runs > 0
      for n in [2, 15, 16, 17, 18, 31, 32, 33, 34, 47, 48, 64, 65, 70, 97]:
        for at in 1 ..< n:
          var s = newString(n)
          for i in 0 ..< n:
            # Lines that end outside the set: '\n' after '!'.
            s[i] =
              if i mod 7 == 6:
                '\n'
              elif i mod 7 == 5:
                '!'
              else:
                'a'
          if s[at - 1] == '\n':
            continue
          s[at] = '\n'
          for b in tail:
            s[at - 1] = char(b)
            break
          for start in 0 .. n:
            check findLineTail(bytesOf(s), start, n, tail, sc) ==
              naiveLineTail(s, start, n, tail)
          check findLineTail(bytesOf(s), 0, n, tail, sc) == at

  when BlockScan:
    test "the SSE2 loop over many blocks agrees with a byte at a time":
      # Under AVX2 ``findLineTail`` gives every span of 32 bytes or more to
      # ``reni_tail32``, so the SSE2 loop past one block is called here.
      var r = initRand(20261208)
      for round in 0 ..< 300:
        let tail = randomSet(r, 1 + r.rand(MaxScanRuns + 2)) - {uint8('\n')}
        let sc = initByteSetScan(tail)
        if sc.runs == 0:
          continue
        let n = 17 + r.rand(200)
        var s = newString(n)
        for i in 0 ..< n:
          s[i] =
            case r.rand(15)
            of 0:
              '\n'
            of 1:
              char(r.rand(255))
            else:
              char(uint8(r.rand(255)) xor 0x55'u8)
        for start in 1 .. n - 16:
          for size in [n, max(start + 16, n - 1), start + 16, min(n, start + 33)]:
            check lineTailBlocks(bytesOf(s), start, size, sc) ==
              naiveLineTail(s, start, size, tail)

  test "the newline at 0 has no byte before it":
    let sc = initByteSetScan({uint8(' ')})
    for n in [1, 17, 33]:
      var s = repeat('\n', n)
      check findLineTail(bytesOf(s), 0, n, {uint8(' ')}, sc) == -1

proc naivePrefix(s: string, start, size: int, ps: PrefixScan): int =
  for i in start ..< size:
    for k in 0 ..< ps.len:
      if i + k >= size or uint8(s[i + k]) notin ps.sets[k]:
        break
      if k == ps.len - 1 or ps.early and s[i + k] >= '\x80':
        return i
  -1

suite "findPair":
  # Builds without the block scan never call it.
  when PairScan:
    proc pairOrFind(s, needle: string, start, i1, i2: int): int =
      ## [findPair]'s answer, its give-up finished by ``find`` as the engine does.
      var next = -1
      let hit = findPair(bytesOf(s), start, s.len, needle, i1, i2, next)
      if hit == PairGaveUp:
        check next >= start
        check find(s, needle, start) notin start ..< next
        find(s, needle, next)
      else:
        hit

    test "agrees with find":
      var r = initRand(20261201)
      for round in 0 ..< 3000:
        let alphabet = if r.rand(1) == 0: "ab" else: "abcdefgh"
        let n = 2 + r.rand(6)
        var needle = newString(n)
        for j in 0 ..< n:
          needle[j] = alphabet[r.rand(alphabet.high)]
        var s = newString(16 + n + r.rand(200))
        for j in 0 ..< s.len:
          s[j] = alphabet[r.rand(alphabet.high)]
        let start = r.rand(s.len - n + 1 - 16)
        let i1 = r.rand(n - 1)
        var i2 = r.rand(n - 2)
        if i2 >= i1:
          inc i2
        check pairOrFind(s, needle, start, i1, i2) == find(s, needle, start)

    test "a hit at each place in and around a block":
      for size in [16 + 3, 31 + 3, 32 + 3, 33 + 3, 64 + 3, 70 + 3, 100]:
        for at in 0 .. size - 4:
          var s = repeat('x', size)
          s[at ..< at + 4] = "TODO"
          for start in [0, max(0, at - 1), at]:
            if size - 3 - start >= 16:
              check pairOrFind(s, "TODO", start, 0, 1) == at
          if size - 3 - (at + 1) >= 16:
            check pairOrFind(s, "TODO", at + 1, 0, 1) == -1

    test "gives up where every start is a candidate":
      let s = repeat('a', 100_000) & "b"
      var next = -1
      let hit = findPair(bytesOf(s), 0, s.len, repeat('a', 40) & "b", 0, 1, next)
      check hit == PairGaveUp
      check next in 1 ..< s.len
      check pairOrFind(s, repeat('a', 40) & "b", 0, 0, 1) == 100_000 - 40

  test "the two bytes the compiler picks":
    check rareBytes("TODO") == (0, 1)
    check rareBytes("proc ") == (0, 3)
    check rareBytes("zzq") == (0, 2) # a tie goes to another byte
    check rareBytes("\t\tif") == (0, 3) # so does a heavier one
    check rareBytes("qq_") == (0, 2)
    check rareBytes("\t\t ") == (0, 2) # a space too
    check rareBytes("\t\t") == (0, 1) # unless there is no other
    check rareBytes("aa") == (0, 1)
    check rareBytes("ab") == (1, 0)

suite "findPrefix":
  test "agrees with a byte at a time":
    var r = initRand(20261124)
    var hits = 0
    for round in 0 ..< 400:
      let ps = PrefixScan(len: 2 + r.rand(1), early: r.rand(1) == 0)
      for k in 0 ..< ps.len:
        while ps.scans[k].runs == 0:
          ps.sets[k] = randomSet(r, 1 + r.rand(MaxScanRuns - 1))
          ps.scans[k] = initByteSetScan(ps.sets[k])
      let n = 1 + r.rand(89)
      var s = newString(n)
      for i in 0 ..< n:
        s[i] = char(r.rand(255))
      for _ in 0 .. r.rand(1):
        let at = r.rand(n - 1)
        for k in 0 ..< min(ps.len, n - at):
          for b in ps.sets[k]:
            s[at + k] = char(b)
            if r.rand(3) == 0:
              break
      for start in 0 .. n:
        for size in [n, max(start, n - 1), min(n, start + 17), min(n, start + 18)]:
          let hit = naivePrefix(s, start, size, ps)
          check findPrefix(bytesOf(s), start, size, ps) == hit
          if hit >= 0:
            inc hits
    check hits > 1000

  test "agrees over long stretches without a first byte":
    # Long enough that the scan leaves its blocks for `memchr`, for a first
    # set of one or two lone bytes, and for others stays.
    var r = initRand(20261125)
    var hits = 0
    for round in 0 ..< 600:
      let ps = PrefixScan(len: 2 + r.rand(1), early: r.rand(1) == 0)
      for k in 0 ..< ps.len:
        ps.sets[k] = {uint8('b'), uint8('y')}
        if k == 0 and round mod 3 == 0:
          ps.sets[k] = {uint8('b')}
        elif r.rand(2) == 0:
          ps.sets[k] = ps.sets[k] + {uint8('d') .. uint8('f'), 0xE9'u8}
        ps.scans[k] = initByteSetScan(ps.sets[k])
      let n = 1 + r.rand(4000)
      var s = repeat('.', n)
      for _ in 0 .. r.rand(6):
        # A whole prefix, or bytes of one.
        let at = r.rand(n - 1)
        for k in 0 ..< min(1 + r.rand(2), n - at):
          s[at + k] = "bydf\xE9"[r.rand(4)]
      for _ in 0 ..< 8:
        let start = r.rand(n)
        let size = start + r.rand(n - start)
        let hit = naivePrefix(s, start, size, ps)
        check findPrefix(bytesOf(s), start, size, ps) == hit
        if hit >= 0:
          inc hits
    check hits > 500

suite "findPrefix by buckets":
  test "agrees with a start at a time":
    # Up to eight buckets of literals and small classes, at every width the
    # CPU has: the 32-start loop, the 16-start one, and the starts after.
    var r = initRand(20261130)
    var hits = 0
    for width in [16'u8, 32'u8]:
      if width > shuffleWidth():
        continue
      for round in 0 ..< 600:
        let ps = PrefixScan(len: 2 + r.rand(1), shuffle: width)
        var alphabet: seq[char]
        let nb = 1 + r.rand(7)
        var tuples: seq[array[MaxPrefixLen, set[uint8]]]
        for b in 0 ..< nb:
          var t: array[MaxPrefixLen, set[uint8]]
          for k in 0 ..< ps.len:
            for _ in 0 .. (if r.rand(3) == 0: r.rand(3) else: 0):
              let c = char(
                if r.rand(5) == 0:
                  r.rand(255)
                else:
                  r.rand(97 .. 122)
              )
              t[k].incl uint8(c)
              alphabet.add c
            ps.sets[k] = ps.sets[k] + t[k]
          ps.addBucket(b, t)
          tuples.add t
        let n = 1 + r.rand(150)
        var s = newString(n)
        for i in 0 ..< n:
          s[i] =
            if r.rand(3) == 0:
              alphabet[r.rand(alphabet.high)]
            else:
              '.'
        for _ in 0 .. r.rand(2):
          # A whole start of some bucket.
          let t = tuples[r.rand(tuples.high)]
          let at = r.rand(n - 1)
          for k in 0 ..< min(ps.len, n - at):
            for b in t[k]:
              s[at + k] = char(b)
              break
        for start in 0 .. n:
          for size in [n, max(start, n - 1), min(n, start + 17), min(n, start + 40)]:
            var want = -1
            for i in start .. size - ps.len:
              if bucketsHold(bytesOf(s), i, ps):
                want = i
                break
            let got = findPrefix(bytesOf(s), start, size, ps)
            check got == want
            if got >= 0:
              inc hits
            # A bucket's own bytes always hold: nothing is passed over.
            block first:
              for i in start .. size - ps.len:
                for t in tuples:
                  var all = true
                  for k in 0 ..< ps.len:
                    all = all and uint8(s[i + k]) in t[k]
                  if all:
                    check got >= 0 and got <= i
                    break first
    if shuffleWidth() > 0:
      check hits > 1000

proc spans(s: string, r: Regex): seq[Span] =
  for m in s.findAll(r):
    result.add m.matchSpan

proc bucketCount(ps: PrefixScan): int =
  ## How many of its buckets ``ps`` lays out.
  var bits = 0'u8
  for k in 0 ..< ps.len:
    for n in 0 ..< 16:
      bits = bits or ps.nibLo[k][n]
  countSetBits(bits)

proc byteAtATime(r: Regex): Regex =
  result = withoutFoldRegion(r)
  result.leadScan = ByteSetScan()
  result.requiredScan = ByteSetScan()
  result.lineScan = ByteSetScan()
  result.prefixScan = nil
  result.prefixLines = false
  result.lineRun = nil
  result.leadLit = RequiredLiteral()

suite "a two-byte lead set":
  proc quickest(r: Regex, s: string, matches: int): float =
    ## The least CPU time of three scans of ``s``, which must find ``matches``.
    result = Inf
    let ctx = newMatchContext(r.captureCount)
    for _ in 0 ..< 3:
      var sc = initMatchScanner(s)
      var m: Match
      var n = 0
      let t = cpuTime()
      while scanNext(sc, ctx, s, r, m):
        inc n
      result = min(result, cpuTime() - t)
      check n == matches

  proc keepsUp(r, three: Regex, s: string, matches: int): bool =
    ## Whether ``r`` takes less than three times what ``three`` does.  Both are
    ## timed again on a miss, side by side: other load on the machine passes,
    ## a quadratic scan does not.
    for _ in 0 ..< 5:
      if quickest(r, s, matches) < quickest(three, s, matches) * 3:
        return true

  # The tail holds none of the bytes looked for.  A lookup to the end reads it
  # at every match, one in windows once, so few lines tell the two apart.
  const lines = 10_000
  let tail = repeat("fghjklmn", 500_000)
  let s = repeat("abcdefghi\n", lines)

  # Each match looked for the lacking byte to the end again.  The lacking
  # byte is the second of the pair in most, and the first (``compiler.orderPair``)
  # where it is a space: [findEither] bounds its two lookups apart, the second
  # by the first's hit and the first by its window alone.
  test "a byte the subject lacks costs a scan no more than a third one does":
    let three = re(r"[>!\n]")
    for p in [r"[>\n]", r"\n|>", r">[^\n]*\n|\n", r"[\n~]", r"[\t\n]", r"[ \n]"]:
      checkpoint p
      check keepsUp(re(p), three, s & tail, lines)

  test "nor in line mode":
    # ``lineLit`` holds the pair too and is looked for first; without it the
    # lines, and the stretches between malformed bytes, are picked by the pair.
    proc byLead(pattern: string): Regex =
      result = re(pattern, {rfLineMode})
      result.lineLit = RequiredLiteral()

    for subject in [s & tail, s.replace('\n', '\xFF') & tail]:
      let three = byLead(r"[!i~]")
      for p in [r"[i~]", r"[!i]", r"[ i]"]:
        checkpoint p
        let r = byLead(p)
        check r.firstCharInfo.pairOk and not r.requiredByte.valid
        check r.lineRun == nil and not r.prefixLines
        check keepsUp(r, three, subject, lines)

  proc byStretch(pattern: string): Regex =
    ## Nothing but the first-byte hint is left to pick a stretch by.
    result = re(pattern, {rfLineMode})
    result.lineLit = RequiredLiteral()
    result.lineRun = nil
    result.requiredByte = RequiredByteInfo(valid: false)
    result.prefixLines = false
    result.prefixScan = nil
    let fc = result.firstCharInfo
    result.leadScan =
      if fc.pairOk:
        ByteSetScan()
      else:
        initByteSetScan(fc.bytes)

  test "nor where the first stretch it picks in a line fails":
    # The tests above match in the first stretch [lineCandidate] names; here
    # each fails, and [stretchCandidate] looks for the next in the line.
    let subject = s.replace('\n', '\xFF') & "iz" & tail
    let three = byStretch(r"[!i~]z")
    for p in [r"[i~]z", r"[!i]z", r"[ i]z"]:
      checkpoint p
      let r = byStretch(p)
      check r.firstCharInfo.pairOk
      check keepsUp(r, three, subject, 1)

  test "a line's later stretches lose no match":
    var rnd = initRand(20261221)
    let ctx = newMatchContext()
    var later = 0
    for p in [r"[i~]z", r"[!i]z", r"(?i)iz"]:
      checkpoint p
      let r = byStretch(p)
      check r.firstCharInfo.pairOk
      var plain = r
      plain.firstCharInfo = FirstCharInfo(kind: fcNone)
      for _ in 0 ..< 2000:
        var subject = ""
        for _ in 0 ..< rnd.rand(30):
          subject.add [
            "i", "~", "!", "I", "z", "iz", "~z", "!z", "abc", "\xFF", "\xFF", "\n"
          ][rnd.rand(11)]
        let want = spansOf(ctx, subject, plain)
        check spansOf(ctx, subject, r) == want
        for m in want:
          # In a stretch that is not its line's first.
          if '\xFF' in subject[subject.rfind('\n', last = m.a) + 1 ..< m.a]:
            inc later
    check later > 1000

  test "the likelier byte is looked for first":
    # [findEither] reads a whole window for the first of the pair.
    for (p, first) in [
      (r"[eE]\d", 'e'),
      (r"(?i)e\d", 'e'),
      (r"[\t ]x", ' '),
      (r"[!e]\d", 'e'),
      (r"[\nq]\d", '\n'),
      (r"[\n ]\d", ' '),
      (r"[>\n]", '\n'),
      (r"E\d|e", 'e'),
    ]:
      checkpoint p
      let fc = re(p).firstCharInfo
      check fc.pairOk and fc.pair[0] == uint8(first)
      check {fc.pair[0], fc.pair[1]} == fc.bytes

  test "a line's view holds no newline to look for first":
    for (p, first) in [
      (r"[\n,]\d", ','), (r"[\n ]\d", ' '), (r"[\n\x01]\d", '\x01'), (r"[\t\n]\d", '\t')
    ]:
      checkpoint p
      let fc = re(p, {rfLineMode}).firstCharInfo
      check fc.pairOk and fc.pair[0] == uint8(first)
      check {fc.pair[0], fc.pair[1]} == fc.bytes

  test "nor under a string a bounded distance past the start":
    let three = re(r"[!a~]b?cde")
    check three.distExact.active
    let subject = s.replace("ab", "a") & tail
    for p in [r"[a~]b?cde", r"[!a]b?cde", r"[ a]b?cde"]:
      checkpoint p
      let r = re(p)
      check r.distExact.active and r.firstCharInfo.pairOk and r.leadScan.runs == 0
      check keepsUp(r, three, subject, lines)

suite "searches over the block scan":
  const patterns = [
    "foo|bar|baz|qux|quux|corge|grault|garply", "(?i)picker", "[A-Z]{2,}_[A-Z]",
    "[qz]x|é", "é|ü|q", "[b-d]+e", "(?i)x", "(?i)kx", "[éa]b", "(?:q|z)\\b",
    "[^a-y\\s]", "(?i)ab", "\\w+[a-z]", "[a-zA-Z]{8}", "(?i)foo|bar", "(?i)stq|zk",
    "(?i)sq|[ß]q", "b(?:q|z)x|é", "(?=[zq])[b-z]x", "(?i)ssq|zzz", "(?i)ffiq",
    "(?i)hax", "(?i)stop|halt", "(?i)while", "[A-Z][A-Z_]+b", "\\Rqz|zqb",
    "[bq](?=o)o|(?<=f)oq", "(?:qu){2}x|zzb", "(?i)\\s*picker", "(?i)\\w+stop",
    "\\w+(?:foo|bar)", "(?i)\\w*(?:while|hax)", "(?i)a\\w*sst?op", "[qz].*(?:foo|bar)",
    "(?i)\\s*stop", "(?i)\\w+hax", "foo|bar", "TODO|FIXME",
    "ab|cd|ef|gh|ij|kl|mn|op|qr", "\\b(?:proc|func)\\b", "(?:fo|ba)[a-z]x", "é|ab",
    "q(?:ux|uu)|zé", "aqx|cqx|eqx|gqx|iqx|kqx|mqx|oqx|qqx|sqx",
    "(?i)foo|bar|baz|qux|quux|corge|grault|garply",
    "(?i)error|warning|fatal|panic|abort|trace|debug|info|notice", "(?i)xss|yss|zss",
    "(?i)error", "(?i)kick", "[ab]cd", "(?i)result", "(?i)license", "(?i)window",
    "[0-9][0-9a-f]{3}", "(?i)\\s+todo", "[A-Z][İi]s", "[A-Z][éa]wl",
  ]
  const pieces = [
    "a", "b", "q", "z", "x", "K", "_", "AB", " ", "\n", "é", "ü", "\xE9", "\xF0",
    "\x80", "foo", "bar", "picker", "PiCkEr", "quux", "\xE2\x84\xAA", "e", "de", "ẞ",
    "ﬃ", "ẖ", "ﬆ", "ﬀ", "ſ", "h", "H", "s", "t", "stop", "While", "ha", "op",
    "\xC1\xB3", "\xE0\x81\xB3", "TODO", "FIX", "proc", "func", "cd", "ux", "ﬁ",
    "\xEF\xAC", "Error", "panic", "xs", "ſs", "re", "sult", "lic", "İ", "ense", "7a",
    "b3", "todo", "win", "Kis", "Bé", "wl", "Ai",
  ]

  test "a lead set is laid out where it is rare":
    check re("foo|bar|baz|qux|quux|corge|grault|garply").leadScan.runs > 0
    check re("[A-Z]{3,}_[A-Z]+").leadScan.runs > 0
    check re(r"\w+_\w+\(").leadScan.runs == 0
    check re("[a-z]+_").leadScan.runs == 0
    check re(r"\d{6,}").leadScan.runs > 0

  test "a prefix is laid out by buckets where the CPU has the scan":
    if shuffleWidth() > 0:
      for pat in [
        "foo|bar|baz|qux|quux|corge|grault|garply", "foo|bar", "TODO|FIXME",
        r"\b(proc|func|method|iterator)\b", "fuzzyRank|newPicker",
      ]:
        check re(pat).prefixScan != nil and re(pat).prefixScan.shuffle > 0
      # The pair's ``memchr`` scan gives way to the bucket scan, which line
      # mode picks its lines by.
      let todo = re("TODO|FIXME", {rfLineMode})
      check todo.leadScan.runs > 0 and todo.prefixLines
      # A run is weighed against the buckets' rate, not the union of the
      # sets': here the run beats the union and loses to the buckets.
      let buckets = re(r"(?:ta|ne|si|or)\s+[xzk][qjv]", {rfLineMode})
      check buckets.prefixLines and buckets.lineRun == nil
      # Under (?i) a byte past ASCII (ẚ for a, ſ for s) is a way of its own,
      # any byte after it; the letters go on as they would.
      for pat in [
        "(?i)foo|bar", "(?i)error|warning", r"\b(?i:proc|func|method|iterator)\b"
      ]:
        let ps = re(pat).prefixScan
        check ps != nil and ps.shuffle > 0 and ps.early
      for (pat, s, at) in [
        ("(?i)foo|bar", "xxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxBAR", 47),
        ("(?i)foo|bar|sxy", "xxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxſXY", 47),
        ("(?i)foo|bar|bsx", "xxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxbſx", 47),
        ("(?i)foo|bar|fix", "xxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxﬁx", 47),
      ]:
        check re(pat).prefixScan.shuffle > 0
        check search(s, re(pat)).matchSpan.a == at
      # One way takes buckets where they leave no more than [OneWaySlack]
      # times what its sets leave, below; (?i)'s letters are exact in
      # nibbles, a tie.  Under ``early`` too, where they read further than the
      # sets without it: (?i)picker stops at i there (İ folds to i̇), and goes
      # on to c by an ASCII way and a way past it.
      let err = re("(?i)error").prefixScan
      check err != nil and err.shuffle > 0 and not err.early and err.len == 3
      let picker = re("(?i)picker").prefixScan
      check picker != nil and picker.shuffle > 0 and picker.early and picker.len == 3
      # Without ``early`` a last set's bytes past ASCII are a way of their
      # own: ſ folds to s.
      let res = re("(?i)result").prefixScan
      check res != nil and res.shuffle > 0 and not res.early and res.len == 3
      # Where the sets without ``early`` serve, buckets with it take the
      # slack against them too: [A-Z][İi]s stops at its class without it.
      let upper = re("[A-Z][İi]s").prefixScan
      check upper != nil and upper.shuffle > 0 and upper.early and upper.len == 3
      for (pat, s, at) in [
        ("(?i)picker", "xxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxPICKER", 47),
        ("(?i)error", "xxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxeRrOr", 47),
        ("(?i)result", "xxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxreſult", 47),
        ("[A-Z][İi]s", "xxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxAİxKİs", 51),
        (
          "[0-9][0-9a-f]{3}", "xxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxx`hi 7ab3",
          51,
        ),
      ]:
        check search(s, re(pat)).matchSpan.a == at
      # A first letter that folds past ASCII leads a way with each of those
      # lead bytes in a bucket of its own, where buckets are to spare: the
      # nibbles of [\xC5\xE0\xF0] (ſ and an overlong s) take six bytes,
      # which outweighs [Ss].
      for pat in ["(?i)select", "(?i)string", "(?i)filter", "(?i)fixme"]:
        let ps = re(pat).prefixScan
        check ps != nil and ps.shuffle > 0 and ps.early and ps.len == 3
      check bucketCount(re("(?i)select").prefixScan) == 6
      for (pat, s, at) in [
        ("(?i)select", "xxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxſELECT", 47),
        ("(?i)string", "xxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxﬆring", 47),
        ("(?i)fixme", "xxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxﬁxme", 47),
        ("(?i)fixme", "xxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxﬀﬁxme", 50),
      ]:
        check search(s, re(pat)).matchSpan.a == at
      # The ways of the overlong forms' lead bytes send the search where a
      # search without the prefix goes.
      for s in [
        "xxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxx\xE0\x81\xB3elect",
        "xxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxx\xF0\x80\x81\xB3elect",
        "xxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxſ\xC5select",
        "xxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxx\xC5\xBF\xC5\xBFelect",
      ]:
        let r = re("(?i)select")
        check search(s, r).matchSpan == search(s, byteAtATime(r)).matchSpan
      # Branches whose letters fold past ASCII at one position share the
      # bytes' buckets: ``n``'s and ``t``'s ``\xE0``/``\xF0`` one each, so
      # ``\xE1`` and ``\xEF`` get theirs too.  Without the sharing, the
      # buckets ran out and ``(?i:WIREFRAME|SOLID)`` read three sets.
      # ``(?i)<(?:noscript|title)`` takes seven: its ways past ASCII are
      # followed by their continuation bytes, and leave too few to split.
      let tag = re("(?i)<(?:noscript|title)").prefixScan
      check tag != nil and tag.shuffle > 0 and bucketCount(tag) == 7
      let wire = re("(?i:WIREFRAME|SOLID)").prefixScan
      check wire != nil and wire.shuffle > 0 and bucketCount(wire) == 8
      for (pat, s) in [
        (
          "(?i)<(?:noscript|title)",
          "xxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxx<ﬅitle",
        ),
        (
          "(?i)<(?:noscript|title)",
          "xxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxx<ẗ<NOSCRIPT",
        ),
        (
          "(?i:WIREFRAME|SOLID)",
          "xxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxſoliwireframe",
        ),
        (
          "(?i:WIREFRAME|SOLID)",
          "xxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxSOſolid",
        ),
      ]:
        let r = re(pat)
        check search(s, r).matchSpan == search(s, byteAtATime(r)).matchSpan
      # The way past ASCII holds here; the match does not.
      check not search(
        "xxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxpİcker", re("(?i)picker")
      ).found
      # One way takes buckets that leave up to [OneWaySlack] times what its
      # sets do: the nibbles of [0-9a-f] take ` and g-i too.
      let hex = re("[0-9][0-9a-f]{3}").prefixScan
      check hex != nil and hex.shuffle > 0
      # An alternation takes a tie only.  (?i)todo|fixme's ﬀ-ﬆ and overlong
      # ``f`` lead with \xEF and \xF0, a bucket each, so its buckets win
      # anyway; line mode still picks its lines by the runs of its branches
      # (``odo``, ``xme``), three bytes each.
      let tf = re("(?i)todo|fixme").prefixScan
      check tf != nil and tf.shuffle > 0
      let tfLines = re("(?i)todo|fixme", {rfLineMode}).lineRun
      check tfLines != nil and tfLines.shuffle > 0 and tfLines.len == 3 and
        bucketCount(tfLines) == 2
      # So does one past 64 ways, kept as their union: the nibbles of
      # ``[9a-f]`` take ``1``-``6`` and ``i`` too.
      var wide = "[0-9](?:"
      for c in "9abcdef":
        for d in '0' .. '9':
          if wide[^1] != ':':
            wide.add '|'
          wide.add c & d
      wide.add ')'
      let wideScan = re(wide).prefixScan
      check wideScan != nil and wideScan.shuffle == 0
      check re("foo").prefixScan == nil
      check re("foo|b|qux").prefixScan == nil
      # A first set of more runs than the block test takes still sends the
      # search to the bucket scan.
      let many = re("aqx|cqx|eqx|gqx|iqx|kqx|mqx|oqx|qqx|sqx")
      check many.prefixScan.scans[0].runs == 0 and many.prefixScan.shuffle > 0
      check many.leadScan.runs > 0
      # Past eight ways, a way met twice takes no bucket share of its own,
      # though another of its first bytes sorts between them.
      let twice = re("a[bc]q|abq|a[bc]q|eqz|gqz|iqz|kqz|mqz|oqz|sqz").prefixScan
      let once = re("a[bc]q|abq|eqz|gqz|iqz|kqz|mqz|oqz|sqz").prefixScan
      check twice.shuffle > 0 and once.shuffle > 0
      check twice.rate == once.rate
      check twice.nibLo == once.nibLo and twice.nibHi == once.nibHi

  test "a prefix is laid out where it is rarer than the first byte":
    when BlockScan:
      # Whether or not the bucket scan is there.
      check re("[A-Z]{3,}_[A-Z]+").prefixScan == nil
      check re(r"\w+_\w+\(").prefixScan == nil
      check re("foo").prefixScan == nil
      # A branch of one character leaves nothing to test after the first.
      check re("foo|b|qux").prefixScan == nil
      # What is weighed is what the first byte alone looks for, less what a
      # look-ahead takes from it.
      check re("(?=[~@#])[!-/:-@~][0-9]").prefixScan == nil
      # A set that holds an earlier one is not the runs of that one.
      check re("[0-9][0-9a-f]{3}").prefixScan != nil
      check re("foo|bar|qux", {rfLineMode}).prefixLines
      if shuffleWidth() == 0:
        check re("foo|bar|baz|qux|quux|corge|grault|garply").prefixScan.len == 3
        check re("(?i)foo|bar").prefixScan.early
        # A rare pair keeps its ``memchr`` scan, and a rare line set picks its
        # lines.
        let todo = re("TODO|FIXME", {rfLineMode})
        check todo.leadScan.runs == 0 and not todo.prefixLines
        check re("日本|中国").prefixScan == nil
    else:
      check re("foo|bar|qux").prefixScan == nil

  test "a required or line set is laid out however common":
    # (?i)ab requires {B, b}.  [a-z] and [a-zA-Z] are heavier than any lead
    # set the scan lays out, and still laid out here.
    check re("(?i)ab").requiredScan.runs > 0
    check re("(?i)ab", {rfLineMode}).lineScan.runs > 0
    check re(r"\w+[a-z]").requiredLit.kind == rlSet
    check re(r"\w+[a-z]").requiredScan.runs > 0
    check re("[a-zA-Z]{8}", {rfLineMode}).lineLit.kind == rlSet
    check re("[a-zA-Z]{8}", {rfLineMode}).lineScan.runs > 0

  test "agree with a byte at a time":
    var r = initRand(7)
    for pattern in patterns:
      for flags in [RegexFlags({}), {rfLineMode}]:
        let fast = re(pattern, flags)
        let slow = byteAtATime(fast)
        for _ in 0 ..< 300:
          var s = ""
          for _ in 0 ..< r.rand(40):
            s.add pieces[r.rand(pieces.high)]
          check spans(s, fast) == spans(s, slow)

  test "a line is picked by the prefix and the line set together":
    let r = re("(?:the|and) .*[qz]", {rfLineMode})
    when BlockScan:
      check r.prefixLines
    let slow = byteAtATime(r)
    var rnd = initRand(11)
    const words = ["the ", "and ", "\n", "q", "z", "cat ", "then ", "\xE9", "\r\n"]
    for _ in 0 ..< 3000:
      var s = ""
      for _ in 0 ..< rnd.rand(40):
        s.add words[rnd.rand(words.high)]
      check spans(s, r) == spans(s, slow)
    check spans("z the cat\nand\nthe z\nthe q", r) ==
      @[Span(a: 14, b: 19), Span(a: 20, b: 25)]

  test "a common lead byte or line byte gives way to buckets":
    # A one-byte line literal (``:``, ``1``) is weighed against the prefix as
    # a set of one; a common lead byte followed by a set takes buckets, a
    # rare one (``%``) or one followed by a string keeps ``memchr``.
    when BlockScan:
      if shuffleWidth() > 0:
        for pat in ["(?i)todo:", "(?i)todo1", "(?i)to-do"]:
          let r = re(pat, {rfLineMode})
          check r.lineLit.kind == rlString and r.prefixLines
        for pat in ["(?i):todo", "(?i)#if", "\"[`*]+\"", ";[a-z][0-9]"]:
          for fl in [RegexFlags({}), {rfLineMode}]:
            let r = re(pat, fl)
            check r.firstCharInfo.kind == fcByteSet and r.prefixScan != nil and
              r.prefixScan.shuffle > 0
        for pat in ["%[*/ox]%", "\\?[a-z][0-9]", ":todo", "ab[cd]"]:
          check re(pat).firstCharInfo.kind == fcByte
        check re(":todo").leadLit.kind == rlString
    var rnd = initRand(17)
    const words = [
      ":", "todo", "TODO", "ſ", "\xE1\xBA\x97", "to", "do", "1", "-", "#", "if", "İf",
      "\n", " ", "\xC5", "\"", "`", "*", ";", "q7",
    ]
    for pat in [
      "(?i)todo:", "(?i)todo1", "(?i)to-do", "(?i):todo", "(?i)#if", "\"[`*]+\"",
      ";[a-z][0-9]",
    ]:
      for fl in [RegexFlags({}), {rfLineMode}]:
        let fast = re(pat, fl)
        let slow = byteAtATime(fast)
        # The hint as it was before the lead byte was taken as a set of one,
        # so the conversion itself is tested and not only the scans.
        var unconverted = slow
        let fc = fast.firstCharInfo
        if fc.kind == fcByteSet and fc.bytes.card == 1:
          for b in fc.bytes:
            unconverted.firstCharInfo = FirstCharInfo(kind: fcByte, byte: b)
        for _ in 0 ..< 400:
          var s = ""
          for _ in 0 ..< rnd.rand(50):
            s.add words[rnd.rand(words.high)]
          let want = spans(s, unconverted)
          check spans(s, fast) == want
          check spans(s, slow) == want

  test "a run anywhere in the match picks lines":
    proc runOf(pattern: string, flags: RegexFlags = {}): seq[set[uint8]] =
      let run = re(pattern, flags + {rfLineMode}).lineRun
      if run != nil:
        for k in 0 ..< run.len:
          result.add run.sets[k]

    proc sets(spelled: varargs[string]): seq[set[uint8]] =
      for s in spelled:
        var bs: set[uint8]
        for c in s:
          bs.incl uint8(c)
        result.add bs

    when BlockScan:
      check runOf("(?i)^\\s*todo") == sets("Oo", "Dd", "Oo")
      # ``t`` has folds past ASCII, so the run would end with it.
      check runOf("(?i)\\s+(?:todo|fixme)") == sets("OoXx", "DdMm", "OoEe")
      check runOf("\\w+(foo|bar)") == sets("fb", "ao", "or")
      check runOf("\\s*(?:(?:foo)|(?<n>b[a]r))") == sets("fb", "ao", "or")
      check runOf("a?[qx]\\b(?=.)[jz][kv]\\w*") == sets("qx", "jz", "kv")
      # One where every run ends at its first byte without ``early``.
      check runOf("(?i)\\s+state").len == 3
      # A repeat of a fixed number is gone through, another begun and ended.
      check runOf("\\w+(?:[jq]){2}[kz]") == sets("jq", "jq", "kz")
      check runOf("\\w+[qz](?:[jx][kv])+[qz]") == sets("qz", "jx", "kv")
      check runOf("\\w+[qz](?:[jx][kv])*[qz]") == sets()
      check runOf("\\w+[qz]\\w[jx]+[kv]") == sets()
      check runOf("\\w+[qz](?:[jx][kv]){0}[jx]") == sets("qz", "jx")
      check runOf("\\w+[qz](?:[jx][kv]){2}") == sets("qz", "jx", "kv")
      # A look-ahead is read from where the match stands, and not consumed.
      check runOf("(?=[qz][jx][kv])\\w+") == sets("qz", "jx", "kv")
      check runOf("\\w+(?=[qz][jx])[kv]") == sets("qz", "jx")
      check runOf("(?![qz][jx][kv])\\w+") == sets()
      check runOf("\\w+(?<=[qz][jx])\\w") == sets()
      # No line holds a newline.
      check runOf("[a-y]*[\\nqz][\\njx]") == sets("qz", "jx")
      # A rare line set, a string and a prefix as rare need none.
      check runOf("\\w+(?:TODO|FIXME)") == sets()
      check runOf("\\w+foo") == sets()
      check runOf("(?i)todo") == sets()
      check runOf("(?i)picker") == sets()
      check runOf("foo|bar|qux") == sets()
      check runOf("\\w+\\d") == sets()
      check runOf("\\w+(foo|\\1)") == sets()
      check runOf("\\w+(foo|)") == sets()
      check runOf("\\w+[qz](?~ab)[jx]") == sets()
      # ``nse`` may lie in fewer lines than the prefix.  ``(?i)license``'s
      # prefix by buckets, its continuation bytes counted, leaves too few for
      # a run.
      check runOf("[0-9][0-9a-f]{3}.*[Nn][Ss][Ee]") == sets("Nn", "Ss", "Ee")
      if shuffleWidth() > 0:
        check runOf("(?i)license") == sets()
    check re("(?i)^\\s*todo").lineRun == nil

  test "a run through an alternation is laid out by buckets, a branch to each":
    # ``odo`` or ``xme``: the union of the sets takes ``ode`` and ``ome`` too.
    for pattern in [
      "(?i)todo|fixme", "(?i)\\b(todo|fixme)\\b", "(?i)\\s+(?:todo|fixme)"
    ]:
      let r = re(pattern, {rfLineMode})
      if shuffleWidth() > 0:
        check r.lineRun != nil and r.lineRun.shuffle > 0
      let slow = byteAtATime(r)
      var rnd = initRand(17)
      const words = [
        "todo", "TODO", "fixme", "FiXmE", "code", "some", "mode", "xm", "od", " ", "\n",
        "\r\n", "\xE9", "é", "ﬁxme", "ſ", "t", "o", "d", "x", "m", "e",
      ]
      for _ in 0 ..< 2000:
        var s = ""
        for _ in 0 ..< rnd.rand(30):
          s.add words[rnd.rand(words.high)]
        check spans(s, r) == spans(s, slow)
      check spans("code\nsome todo\nmode\n FIXME\nxme", r).len == 2
    # A bucket prefix finds the starts themselves: no branch runs over it.
    if shuffleWidth() > 0:
      let r = re("(?i)todo|fixme|hack|xxx", {rfLineMode})
      check r.prefixScan != nil and r.prefixScan.shuffle > 0 and r.lineRun == nil
      # One way's run by buckets too, as a prefix of one way.
      for pattern in ["(?i)\\s+todo", "(?i)^\\s*todo"]:
        let one = re(pattern, {rfLineMode})
        check one.lineRun != nil and one.lineRun.shuffle > 0
        check spans(" x todo\ntodo\n  TOdo\n\tTODOS", one) ==
          spans(" x todo\ntodo\n  TOdo\n\tTODOS", byteAtATime(one))
      # Over a bucket prefix that picks the lines as well: the run it would
      # be otherwise is laid out by sets, which read slower.
      let lic = re("[0-9][0-9a-f]{3}.*[Ll][Ii][Cc][Ee][Nn][Ss][Ee]", {rfLineMode})
      check lic.prefixScan != nil and lic.prefixScan.shuffle > 0 and lic.prefixLines
      check lic.lineRun != nil and lic.lineRun.shuffle > 0
      const licLines =
        "0abc public\n1234 LICENSE\n12ab lİcense x\n9fff unlicensed\nlicense\n" &
        "1aaa licence\n0000 LiCeNſE\n0000 LiCeNsE"
      check spans(licLines, lic) == spans(licLines, byteAtATime(lic))
      # One way's prefix reads no ways, so a later alternation's branches
      # still take a bucket each, not one for their union.
      let hex = re("[0-9][0-9a-f]{3}.*(?:zqj|jqz|vxk|kxv)", {rfLineMode})
      check hex.prefixScan != nil and hex.prefixScan.shuffle > 0 and hex.prefixLines
      check hex.lineRun != nil and hex.lineRun.shuffle > 0 and
        bucketCount(hex.lineRun) == 4
      const hexLines = "7ab3 zqj\nzqj 7ab3\n7ab3 zjq\n0000 kxv\n0000 kxV\n"
      check spans(hexLines, hex) == spans(hexLines, byteAtATime(hex))
      # Where their buckets give nothing, their union takes one, as over an
      # alternation's prefix.
      # ``mes|mod`` as ``[Mm][EOeo][DSds..]``.
      let setRe = re("[0-9][0-9a-f]{3}\\s+(?i:namespace|module)\\s+\\w+", {rfLineMode})
      check setRe.prefixScan != nil and setRe.prefixScan.shuffle > 0 and
        setRe.prefixLines
      check setRe.lineRun != nil and setRe.lineRun.shuffle > 0 and
        setRe.lineRun.sets[0] == {uint8('M'), uint8('m')}
      const setLines =
        "1234 module x\n0abc  NAMESPACE y\n1111 modules\n1111 nameſpace z\n" &
        "2222 moduſe\n2222 MoDuLe z\n"
      check spans(setLines, setRe) == spans(setLines, byteAtATime(setRe))
      # ``(?i)using``'s prefix, its ``s`` past ASCII a bucket a lead byte,
      # leaves too few lines for a run, so the prefix picks them alone.
      let usingRe = re("(?i)using\\s+(?:namespace|module)\\s+\\w+", {rfLineMode})
      check usingRe.prefixScan != nil and usingRe.prefixScan.shuffle > 0 and
        usingRe.prefixLines and usingRe.lineRun == nil
      const usingLines =
        "using module x\nUSING  NAMESPACE y\nusing modules\nuſing ſpace\nusing moduſe\n"
      check spans(usingLines, usingRe) == spans(usingLines, byteAtATime(usingRe))
      # Without the continuation bytes it had no prefix and was found by a
      # run (3.3 s over the GREP corpus); with them, by its prefix (575 ms).
      let mods = re("(?i)final|abstract|public|private|protected|static", {rfLineMode})
      check mods.prefixScan != nil and mods.prefixScan.shuffle > 0 and mods.prefixLines
      const modLines = "FINAL\nabſtract x\npubli\nprivatE\n\nstatic final\nprotecte\n"
      check spans(modLines, mods) == spans(modLines, byteAtATime(mods))
      # And with no prefix, where there would be no run otherwise.
      let consts = re("(?i:\\s*\\b(Empty|False|Nothing|Null|True)\\b)", {rfLineMode})
      check consts.prefixScan == nil and consts.lineRun != nil and
        consts.lineRun.shuffle > 0
      const constLines = "x = Empty\nfalse\nNOTHING;\nnul\n(true)\nTrues\n"
      check spans(constLines, consts) == spans(constLines, byteAtATime(consts))
    # Branches the bucket scan refuses leave the run the union walk picks:
    # ``he`` (early), not nil or the union ``[ACac..][BDbd]``.  The walk does
    # offer ``[aé]b|[cç]d`` as ways, so this is the fallback and not a
    # pattern the bucket path never sees.  Laid out by sets, or by buckets
    # where the CPU has the scan: a byte past ASCII each (``ẖ``'s ``\xE1``,
    # the overlong ``h``'s ``\xF0``).  The classes' lead bytes are no
    # letter's folds, so every byte follows them; ``(?i)ab|cd`` is followed by
    # ``ẚ``'s continuation bytes, and its branches are laid out.
    when BlockScan:
      for (pattern, len, buckets) in [
        ("(?i)^\\s*the\\w*(?-i:[aé]b|[cç]d)", 2, 3),
        ("(?i)^\\s*ate\\w*(?-i:[aé]b|[cç]d)", 3, 6),
      ]:
        let r = re(pattern, {rfLineMode})
        check r.lineRun != nil and r.lineRun.len == len
        check r.lineRun.sets[len - 1] == {uint8('E'), uint8('e')}
        if shuffleWidth() == 0:
          check r.lineRun.shuffle == 0
        else:
          # ``he``: ``[Hh][Ee]``, and ``h``'s ``\xE1`` and ``\xF0`` a bucket
          # each; ``ate``: ``[Aa][Tt][Ee]``, ``a``'s two, ``t``'s three
          # (``ẗ``, ``ﬅ``, the overlong ``t``).
          check r.lineRun.shuffle > 0 and bucketCount(r.lineRun) == buckets
        const lines =
          "theab\nTHEcd\n  ẖecd\nh\u0331ecd\nateab\naẗecd\n ATEXcd\nate cd\n" &
          "theéb\nATEçd\nateçd\n"

        check spans(lines, r) == spans(lines, byteAtATime(r))
        if shuffleWidth() > 0:
          var w = RunWalk(early: true, ways: true)
          w.runWalk(r.ast, {rfLineMode, rfIgnoreCase})
          w.close()
          check w.wayBest.len == 2 and w.wayBest.alts.len == 2
    # Under ``(?i)``, ``ab|cd`` is laid out by its branches: ``[Aa][Bb]``,
    # ``[Cc][Dd]``, and ``a``'s folds past ASCII a bucket each, followed by
    # their continuation bytes (``ẚ``'s ``\xE1\xBA``, and ``\xF0\x81`` of its
    # overlong form).
    when BlockScan:
      for pattern in ["(?i)^\\s*the\\w*(?:ab|cd)", "(?i)^\\s*ate\\w*(?:ab|cd)"]:
        let r = re(pattern, {rfLineMode})
        if shuffleWidth() > 0:
          check r.lineRun != nil and r.lineRun.len == 2 and r.lineRun.shuffle > 0
          check r.lineRun.sets[1] == {uint8('B'), uint8('D'), uint8('b'), uint8('d')}
          check bucketCount(r.lineRun) == 4
        const lines =
          "theab\nTHEcd\n  ẖecd\nh\u0331ecd\nateab\naẗecd\n ATEXcd\nate cd\n" &
          "theẚb\nATEẚd\nate\xF0\x81\xBA\x9Ab\nTHEAB\n"
        check spans(lines, r) == spans(lines, byteAtATime(r))

  test "a run goes through a character wider than its byte in the set":
    # U+212A is a fold of ``k``, U+017F of ``s``, U+FB06 of ``st``.
    for (pattern, subject) in {
      "(?i)\\w*(?:ms|ks)": "a\u212As",
      "(?i)\\w*(?:ms|ks)": "aM\u017F",
      "(?i)\\w*(?:ms|sts)": "1\uFB06s",
      "(?i)\\w*(?:ms|sts)": "1\u017Fts",
    }:
      let r = re(pattern, {rfLineMode})
      when BlockScan:
        check r.lineRun.early
      let s = "ms\xE2\n" & subject & "\n" & subject
      check spans(s, r).len == 3
      check spans(s, r) == spans(s, byteAtATime(r))

  test "a line is picked by the run and the line set in either order":
    for pattern in ["(?i)[jq]+.*err", "(?i)err.*[jq]", "[jq].*(?:foo|bar)"]:
      let r = re(pattern, {rfLineMode})
      let slow = byteAtATime(r)
      var rnd = initRand(13)
      const words = [
        "err", "ERR", "foo", "bar", "q", "J", "j", "e", "r", "\n", "\n", " ", "\xE9",
        "\r\n", "é", "xxxxxxxxxxxxxxxxxxxxxxxx",
      ]
      for _ in 0 ..< 2000:
        var s = ""
        for _ in 0 ..< rnd.rand(30):
          s.add words[rnd.rand(words.high)]
        check spans(s, r) == spans(s, slow)
    let r = re("(?i)[jqv]+.*err", {rfLineMode})
    when BlockScan:
      check r.lineRun != nil
    check spans("err\nq\nq err\nerr q\nj\nQ ERR q\nerr", r) ==
      @[Span(a: 6, b: 11), Span(a: 20, b: 25)]

  test "the answers under a run are those of a search of every line":
    const
      atoms = [
        "a", "b", "s", "k", "st", "ss", "to", "err", "to", "err", "bk", "oS", "\\s",
        "\\w", "\\S", "\\d", "[ab]", "[^a]", "[ßs]", "ß", "[s]", "[a-z]", "[qz]",
        "[a-z&&[^b]]", "(?iI:[as])", "é", "日", "ﬆ", "[kK]", ".", "\\R", "\\X",
        "\\h", "(?:a|é)", "(?:ss|ß|b)", "(a|b)", "(?:st|ke|é)", "(?:to|err)",
        "(?i:s)", "(?-i:s)", "(?i)", "(?=st)", "(?=.*q)", "(?!b)", "(?<=a)", "\\b",
        "\\B", "\\K", "^", "$", "(?>a+)", "(?:a(?i)s|t)", "\\1", "\\xE9", "K",
        "(?<n>ab)",
      ]
      quants = [
        "", "", "", "", "", "", "", "", "?", "*", "+", "{2}", "{1}", "+?", "*+", "{0}",
        "{1,2}",
      ]
      pieces = [
        "a", "b", "s", "S", "k", "q", "e", "r", "t", "T", "o", "err", "ERR", "to", " ",
        "\t", "ß", "ẞ", "é", "日", "ﬆ", "ſ", "K", "1", "\r", "\n", "\n", "\r\n",
        "\xE9", "\x80", "\xC3", "ss", "st", "\xE1", "aaaaaaaaaaaaaaaaaaaa", "ŉ", "ẖ",
      ]
    var rng = initRand(20261125)
    var tested, hits = 0
    for _ in 0 ..< 10000:
      var p = ""
      for _ in 0 .. 1 + rng.rand(4):
        let atom = rng.sample(atoms)
        p.add atom
        if atom notin ["(?i)", "^", "$", "\\K", "\\b", "\\B"]:
          p.add rng.sample(quants)
      if rng.rand(5) == 0:
        p = p & "|" & rng.sample(atoms) & rng.sample(atoms)
      var flags = {rfLineMode}
      if rng.rand(1) == 0:
        flags.incl rfIgnoreCase
      if rng.rand(2) == 0:
        flags.incl rfCrlf
      if rng.rand(5) == 0:
        flags.incl rfFindLongest
      var r: Regex
      try:
        r = re(p, flags)
      except RegexError:
        continue
      if r.lineRun == nil:
        continue
      inc tested
      var plain = r
      plain.lineRun = nil
      for _ in 0 ..< 20:
        var s = ""
        for _ in 0 .. rng.rand(60):
          s.add rng.sample(pieces)
        checkpoint p & " " & $flags & " " & s.escape
        let got = spans(s, r)
        hits += got.len
        check got == spans(s, plain)
        let at = rng.rand(s.len)
        check search(s, r, start = at).boundaries ==
          search(s, plain, start = at).boundaries
    when BlockScan:
      check tested > 500
      check hits > 1000

  test "a hit inside a character is no start":
    # 0xE9 declares three bytes, so the character walk steps from it over the
    # two ``q`` after it, to the third, as a byte at a time does.
    let r = re("q|z|j")
    check r.leadScan.runs > 0
    let s = "aaaaaaaaaaaaaaaaaaaaaaaaa\xE9qqq"
    check spans(s, r) == @[Span(a: 28, b: 29)]
    check spans(s, byteAtATime(r)) == @[Span(a: 28, b: 29)]

  test "a prefix inside a character is no start":
    # 0xE9 declares three bytes, so the walk steps from it over "fo" to "o".
    let r = re("foo|bar|qux")
    when BlockScan:
      check r.prefixScan != nil
    for s in [
      "aaaaaaaaaaaaaaaaaaaaaaaaa\xE9foo", "aaaaaaaaaaaaaaaaaaaaaaaaa\xE9foo bar foo"
    ]:
      check spans(s, r) == spans(s, byteAtATime(r))
    check spans("aaaaaaaaaaaaaaaaaaaaaaaaa\xE9foo", r).len == 0

  test "a prefix begins with no byte the first byte alone rules out":
    for pattern in ["(?i)while", "(?i)hello", "(?i)stop|halt", "(?i)foo|bar"]:
      let r = re(pattern)
      when BlockScan:
        check r.prefixScan != nil
        check r.prefixScan.sets[0] <= r.firstCharInfo.bytes
        check r.leadScan == initByteSetScan(r.prefixScan.sets[0])

suite "a required string over the pair scan":
  # The search reads a required string by two of its bytes over sixteen starts
  # or more ([findPair]); the same ``Regex`` without the string tries every
  # start, so its answers are the reference.
  proc withoutString(r: Regex): Regex =
    result = byteAtATime(r)
    result.requiredLit = RequiredLiteral()
    result.lineLit = RequiredLiteral()

  const patterns = ["\\w+TODO", "\\w*: \\w", "\\d*abab", "\\w+ != nil", "x?\\t\\t "]

  test "each pattern reads a string":
    for pattern in patterns:
      check re(pattern).requiredLit.kind == rlString

  test "agree around the sixteen starts the scan needs":
    for pattern in patterns:
      for flags in [RegexFlags({}), {rfLineMode}]:
        let fast = re(pattern, flags)
        let slow = withoutString(fast)
        let n = fast.requiredLit.str.len
        let hit = "zz" & fast.requiredLit.str
        for starts in 13 .. 19:
          # ``starts`` places the string could begin at from 0; a hit last,
          # first, or none.
          let size = starts + n - 1
          for s in [
            repeat('-', size - hit.len) & hit,
            hit & repeat('-', size - hit.len),
            repeat('-', size),
            repeat(fast.requiredLit.str[0], size),
          ]:
            for start in 0 .. s.len:
              check firstFrom(s, fast, start) == firstFrom(s, slow, start)

  test "agree where the scan gives up":
    # Every other start is a candidate in a run of ``qz``, all failing at the
    # ``k``: the scan gives up, and the search finishes from where it stopped,
    # which may be the hit itself.
    let needle = repeat("qz", 10) & "k"
    let fast = re("[^b]?" & needle)
    check fast.requiredLit.kind == rlString
    check fast.requiredLit.str == needle
    let slow = withoutString(fast)
    let run = repeat("qz", 10_000)
    when PairScan:
      var next = -1
      let lit = fast.requiredLit
      check findPair(bytesOf(run), 0, run.len, needle, lit.at, lit.at2, next) ==
        PairGaveUp
      check next in 1 ..< run.len - needle.len
    else:
      let next = 100
    var subjects = @[run, run & needle, needle & run]
    for d in -2 .. 2:
      subjects.add run[0 ..< next + d] & needle & run[next + d .. ^1]
    for s in subjects:
      for start in [0, 1, 15, 16, 17, max(0, next - 1), next, s.len - 22, s.len - 21]:
        check firstFrom(s, fast, start) == firstFrom(s, slow, start)

suite "a required fold string":
  # Under ``(?i)`` a letter that only its other case stands for (``[tT]``
  # alike) joins a required string compared with each such byte ORed with
  # 0x20 ([findFoldNeedle]); the same ``Regex`` without it tries every start.
  proc withoutString(r: Regex): Regex =
    result = byteAtATime(r)
    result.requiredLit = RequiredLiteral()
    result.lineLit = RequiredLiteral()

  proc fold(pattern: string): string =
    let lit = re(pattern).requiredLit
    if lit.kind == rlFoldString:
      lit.str
    else:
      "<" & $lit.kind & ">"

  test "takes the letters no other character stands for":
    check fold("(?i)\\s+todo") == "todo"
    check fold("\\s+[tT][oO][dD][oO]") == "todo"
    check fold("(?i)\\s+t-do") == "t-do"
    check re("(?i)\\s+todo").requiredLit.mask == "\x20\x20\x20\x20"
    check re("(?i)\\s+t-do").requiredLit.mask == "\x20\0\x20\x20"
    # ``k`` and ``s`` have a character past ASCII of their own (K, ſ).
    check fold("(?i)\\s+kind") == "ind"
    check fold("(?i)\\s+st") == "<rlSet>"
    # At the match start the first-byte scan looks for it already.
    check re("(?i)todo").requiredLit.kind != rlFoldString
    # Nor where the prefix scan finds it next to every start: `(?i)RESULT`'s
    # `ul`.  Without the block scan there is no prefix scan, and `{r, R}`
    # alone leaves enough starts for it.
    when BlockScan:
      check re("(?i)RESULT").requiredLit.kind != rlFoldString
    check re("todo").requiredLit.kind != rlFoldString
    # A look-ahead after a leading letter goes on from the match's own fold
    # run, which stays with the scan, as ``e(?=num\\b)\\w+``'s run does.
    check fold("(?i)e(?=num)") == "<rlSet>"
    check fold("(?i)e(?=num\\b)\\w+") == "<rlSet>"
    # A lead string the scan looks for whole ([Regex.leadLit]) leaves too few
    # starts: ``ab``, not ``a``, is what it is weighed by.
    check re("ab\\s+(?i:todo)").leadLit.str == "ab"
    check fold("ab\\s+(?i:todo)") != "todo"
    check fold("the\\s+(?i:todo)") != "todo"

  test "an exact string many times likelier gives way":
    # Flushed where the fold run began: ``--`` alone would stop at every
    # ``--`` in the subject.
    check fold("(?i)\\s+--todo") == "--todo"
    check fold("(?i)\\s+(?-i:ab)todo") == "abtodo"
    check fold("\\s+ab[tT][oO][dD][oO]") == "abtodo"
    check fold("(?y{g})\\s+[tT]xy") == "txy"
    check re("(?i)\\s+--").requiredLit.str == "--"

  test "(?I) alone compares byte for byte":
    check re("(?I)\\s+todo").requiredLit.kind == rlString
    check re("(?I)\\s+todo").requiredLit.str == "todo"
    check re("(?I)\\s+(?:to)do").requiredLit.str == "todo"
    check fold("(?iI)\\s+todo") == "todo"
    check not search(" TODO", re("(?I)\\s+todo")).found

  test "a long fold run keeps its rarest window":
    check fold("(?i)\\s+eeeeeeeeeeeeeeeeeeeeqqzz") == "eeeeeeeeeeeeqqzz"
    # Weighed whole: the 45-letter run is the longer, as the exact runs are.
    check fold("(?i)\\s+" & repeat('e', 45) & "\\s+" & repeat("qqzz", 4) & "q") ==
      repeat('e', MaxFoldNeedle)

  test "casePairOf takes a letter's two cases and nothing else":
    check casePairOf({uint8('t'), uint8('T')}) == ord('t')
    check casePairOf({uint8('a'), uint8('A')}) == ord('a')
    check casePairOf({uint8('z'), uint8('Z')}) == ord('z')
    check casePairOf({uint8('t'), uint8('U')}) == -1
    check casePairOf({uint8('t')}) == -1
    check casePairOf({uint8('@'), uint8('`')}) == -1
    check casePairOf({uint8('['), uint8('{')}) == -1
    check casePairOf({uint8('t'), uint8('T'), 0xE2'u8}) == -1
    check casePairOf({}) == -1

  test "a letter a multi-character fold may hold is left out where it is spelled":
    # ﬁ for ``fi``, ﬆ for ``st`` (across a group, as [stringAdvance] reads
    # it), ẗ for ``t`` + U+0308; past the string's end nothing is known.
    check fold("(?i)\\s+fixme") == "xme"
    check fold("(?i)\\s+(?:s)todo") == "odo"
    check fold("(?i)\\st\\x{308}o") == "<rlSet>"
    check fold("(?i)\\s+import") == "impor"
    check fold("(?i)\\s+ʼnono") == "ono"
    check fold("(?i)\\s+zyﬀlqjw") == "lqj" # ``w`` past the end may spell ẘ
    for (pattern, subject) in [
      ("(?i)\\s+fixme", " ﬁxme"),
      ("(?i)\\s+(?:s)todo", " ﬆodo"),
      ("(?i)\\st\\x{308}o", " ẗo"),
      ("(?i)\\s+importer", " imporẗ\u0308er"),
      ("(?i)\\s+ʼnono", " ŉono"),
      ("(?i)\\s+todo", " ToDo"),
      # A letter after a character whose full fold is several (``ﬀ``) starts
      # a fold run: no subject character folds across ``ﬀl`` (``ﬄ``) today.
      # Should one come to, this string turns that match away.
      ("(?i)\\s+zyﬀlqjw", " zyﬄqjw"),
      ("(?i)\\s+zyﬀlqjw", " zyfflqjw"),
    ]:
      check firstFrom(subject, re(pattern), 0) ==
        firstFrom(subject, withoutString(re(pattern)), 0)

  test "agrees with every start tried":
    const patterns = [
      "(?i)\\s+todo", "\\s+[tT][oO][dD][oO]", "(?i)\\w*\\(do-re\\)", "(?i)x?bee",
      "(?i)[a-c]+qu?ux", "(?i:\\d+mode)", "(?i)\\s+--todo",
    ]
    const atoms = [
      "t", "T", "o", "O", "d", "D", "-", "(", ")", " ", "\n", "x", "q", "Q", "u", "U",
      "b", "e", "E", "m", "1", "todo", "ToDo", "do-RE", "BEE", "Mode", "ﬆ", "ẗ",
      "\xC1\xB4", "\xE2",
    ]
    var r = initRand(20261203)
    for pattern in patterns:
      let fast = re(pattern)
      check fast.requiredLit.kind == rlFoldString
      let slow = withoutString(fast)
      for round in 0 ..< 400:
        var s = ""
        for _ in 0 ..< r.rand(40):
          s.add atoms[r.rand(atoms.high)]
        for start in 0 .. s.len:
          check firstFrom(s, fast, start) == firstFrom(s, slow, start)

  test "findFoldNeedle agrees with a compare at every start":
    var r = initRand(20261205)
    for round in 0 ..< 4000:
      let n = 2 + r.rand(MaxFoldNeedle - 2)
      var needle, mask = newString(n)
      for j in 0 ..< n:
        if r.rand(1) == 0:
          needle[j] = char(ord('a') + r.rand(2))
          mask[j] = '\x20'
        else:
          needle[j] = "-ab"[r.rand(2)]
          mask[j] = '\0'
      var s = newString(r.rand(80))
      for j in 0 ..< s.len:
        s[j] = "abcABC-"[r.rand(6)]
      let start = r.rand(s.len)
      var want = -1
      for c in start .. s.len - n:
        var ok = true
        for j in 0 ..< n:
          if (uint8(s[c + j]) or uint8(mask[j])) != uint8(needle[j]):
            ok = false
            break
        if ok:
          want = c
          break
      let (i1, i2) = foldRareBytes(needle, mask)
      let got =
        if s.len == 0:
          -1
        else:
          findFoldNeedle(bytesOf(s), start, s.len, needle, mask, i1, i2)
      check got == want

suite "a region from a fold string":
  # Without a required byte, the scan walks back from where the caseless
  # string ([Regex.regionFold]) begins, over what every match consumes before
  # it, as it does from the byte (``\s+error`` from its ``e``).
  proc needle(pattern: string, flags: RegexFlags = {}): string =
    let r = re(pattern, flags)
    if r.regionFold.kind == rlFoldString:
      check not r.requiredByte.valid
      check r.requiredByte.regionOk
      check r.regionChain == nil
      r.regionFold.str
    else:
      "<none>"

  test "the string every match begins past the walk-back":
    check needle("(?i)\\s+error") == "error"
    check needle("(?i)\\s+todo") == "todo"
    check needle("\\s+[tT][oO][dD][oO]") == "todo"
    check needle("(?i)^\\s*the\\w*(?:ab|cd)") == "the"
    check needle("(?i)\\s+error", {rfLineMode}) == "error"
    # The letters before it go into the walk-back set.
    check needle("(?i)\\s+kind") == "ind"
    check needle("(?i)\\s+fixme") == "xme"
    let kind = re("(?i)\\s+kind").requiredByte.prefix
    check {uint8('k'), uint8('K'), uint8(' '), 0xE2'u8} <= kind
    check uint8('i') notin kind
    let error = re("(?i)\\s+error").requiredByte.prefix
    check uint8(' ') in error and uint8('\n') in error
    check uint8('e') notin error and uint8('E') notin error
    # Across groups and zero-width nodes, up to a repeat's end.
    check needle("(?i)\\s+(err)or") == "error"
    check needle("(?i)\\s+e(?=r)r\\Bror") == "error"
    check needle("(?i)\\s+(?:err)+or") == "err"
    check needle("(?i)\\s+(?:x|yy)*error") == "error"

  test "none where a byte starts the region, or nothing is required":
    check needle("(?i)\\s+todo:") == "<none>"
    check re("(?i)\\s+todo:").requiredByte.valid
    check needle("(?i)\\s+(error|xx)") == "<none>"
    check needle("(?i)todo") == "<none>"
    check needle("\\s+todo") == "<none>"
    check needle("(?i)(\\s)+\\1error") == "<none>"
    check needle("(?i)(?<n>\\s)+\\g<n>error") == "<none>"

  test "agrees with every start tried":
    const patterns = [
      "(?i)\\s+error", "(?i)\\s+todo", "\\s+[tT][oO][dD][oO]", "(?i)\\s+kind",
      "(?i)\\s+fixme", "(?i)^\\s*the\\w*(?:ab|cd)", "(?i)[ab]*\\.?todo",
      "(?i)\\s+(?:err)+or", "(?i)\\s*(?:x|yy)*error\\b",
    ]
    const atoms = [
      "t", "T", "o", "O", "d", "D", "e", "E", "r", "R", "k", "K", "i", "n", "the",
      "THE", "ab", "cd", "x", "yy", "fi", "xme", "-", ".", " ", "  ", "\t", "\n", "a",
      "b", "todo", "ToDo", "error", "ERROR", "kind", "ﬁ", "ﬆ", "ẗ", "K", "ſ",
      " ", "\xC1\xA5", "\xE2", "\xC3",
    ]
    var r = initRand(20261204)
    for pattern in patterns:
      for flags in [RegexFlags({}), {rfLineMode}]:
        let fast = re(pattern, flags)
        check fast.regionFold.kind == rlFoldString
        let slow = withoutFoldRegion(fast)
        # One context for every subject, as a caller reusing it would have.
        let fastCtx = newMatchContext()
        let slowCtx = newMatchContext()
        for round in 0 ..< 300:
          var s = ""
          for _ in 0 ..< r.rand(40):
            s.add atoms[r.rand(atoms.high)]
          for start in 0 .. s.len:
            check firstFrom(s, fast, start) == firstFrom(s, slow, start)
            check ctxFrom(fastCtx, s, fast, start) == ctxFrom(slowCtx, s, slow, start)
          check spansOf(fastCtx, s, fast) == spansOf(slowCtx, s, slow)

suite "a region from a string whose first byte may come before it":
  # The region starts from the string rather than the byte where what comes
  # before it may take that byte (``n`` of ``\\w+nn``).
  proc withoutStrings(r: Regex): Regex =
    ## Without the required string either: it is mostly the region's own, and
    ## would refuse what a wrong one refuses.
    result = withoutFoldRegion(r)
    result.requiredLit = RequiredLiteral()
    result.lineLit = RequiredLiteral()

  proc needle(pattern: string, flags: RegexFlags = {}, caseless = false): string =
    let r = re(pattern, flags)
    if r.regionFold.kind == rlFoldString:
      check r.requiredByte.valid and r.requiredByte.regionOk
      check r.regionChain == nil
      check (r.regionFold.mask != "") == caseless
      check uint8(r.regionFold.str[0]) == r.requiredByte.byte
      r.regionFold.str
    else:
      "<none>"

  test "the string is taken only where the byte may come before it":
    check needle("\\b\\w+nn\\b") == "nn"
    check needle("[a-zA-Z]+ing") == "ing"
    check needle("(\\w+)_id\\b") == "_id"
    check needle("\\w+ing\\s+\\w+ed") == "ing"
    check needle("\\w+nn", {rfLineMode}) == "nn"
    check needle("\\s+todo") == "<none>"
    check needle("\\w+n") == "<none>"
    check needle("(?<n>\\w)+\\g<n>nn") == "<none>"
    # What comes before takes every byte: the walk back would skip nothing.
    check needle("\\w+[\\s\\S]{0,9}nn") == "<none>"
    # Another string than the byte's: it may stand where the byte is rare.
    check needle("\\w+[eE][rR][\\w$]*\\$=") == "<none>"
    check needle("\\w+[nN][tT][\\s\\S]*:=") == "<none>"

  test "a caseless string is looked for whole":
    for pattern in ["\\w+nn[eE]rr", "\\w+nn(?i:err)", "\\w+n[nN]err"]:
      check needle(pattern, caseless = true) == "nnerr"
    check re("\\w+nn[eE]rr").regionFold.mask == "\0\0\x20\0\0"
    check needle("\\w+_[iI]d\\b", caseless = true) == "_id"
    check needle("\\w+nn[eE]rr", {rfLineMode}, caseless = true) == "nnerr"
    # No letter of either case in it: byte for byte.
    check needle("(?i)\\w+__\\d") == "__"
    check needle("\\w+nn\\d+(?i:todo)") == "nn"
    check re("\\w+nn\\d+(?i:todo)").requiredLit.kind == rlFoldString
    # Whole too where the search looks for an exact string further on.
    for pattern in ["\\w+nn[eE]rr\\d+identifier", "\\w+n[nN]err\\d+identifier"]:
      check needle(pattern, caseless = true) == "nnerr"
      check re(pattern).requiredLit.kind == rlString
    # It must begin with the required byte, not with a letter of either case.
    check needle("\\w+[eE]rr") == "<none>"

  test "a candidate scan still skips by the byte":
    let ctx = newMatchContext()
    for pattern in ["\\w+nn", "[a-z]+ing", "(\\w+)_id\\b"]:
      let r = re(pattern)
      check r.regionFold.kind == rlFoldString
      check nextCandidateIntoCtx(ctx, "zzz zzz", r) == -1
      check nextCandidateIntoCtx(ctx, "zzz zzz", r, 4) == -1
    check nextCandidateIntoCtx(ctx, "zzz ann", re("\\w+nn")) == 4
    check nextCandidateIntoCtx(ctx, "zzz zzz", re("\\w+nn[eE]rr")) == -1
    check nextCandidateIntoCtx(ctx, "zzz annErr", re("\\w+nn[eE]rr")) == 4
    check nextCandidateIntoCtx(ctx, "zzz zzz", re("\\w+[eE]rr")) == -1
    check re("(?<=a)\\w+nn").leadPrev != nil
    # A string with no byte held in one case has none to skip by.
    check nextCandidateIntoCtx(ctx, "zzz zzz", re("(?i)\\w+error")) == 0
    check nextCandidateIntoCtx(ctx, "zzz zzz", re("(?i)\\s+error")) == 0
    # A literal every match starts with is skipped to, and gets no region: the
    # run that may take its first byte is in a look-ahead.
    for pattern in ["(?=\\w+n)nn[eE]r\\d+foo", "(?=\\w+n)\\bnn[eE]r\\d+foo"]:
      let r = re(pattern)
      check r.literalScan
      check r.regionFold.kind == rlNone
      check nextCandidateIntoCtx(ctx, "zn zn foo", r) == -1
      check nextCandidateIntoCtx(ctx, "zn nnEr1foo", r) == 3

  test "agrees with every start tried":
    # ``rfCrlf`` searches by the byte's region even here: line mode picks its
    # form before ``altScan``.
    const patterns = [
      "\\b\\w+nn\\b", "[a-n]+nan", "(\\w+)nn!", "\\w+\\s+nn\\w*", "(?:a|nn|-)+nna",
      "\\w{2,3}nn", "[^x]+nna", "\\w++\\s*nn", "(?<=a)\\w+nn", "\\w+nn[aA]",
      "\\w+n(?i:an)", "\\w{2,3}n[nN]a", "(\\w+)\\s*n[aA][nN]\\b", "[^x]+nn(?i:s)a",
      "\\w+nn\\s*(?i:nana)", "\\w+n[aA]\\s+nn-", "\\w+nn[aA]\\s*x!", "[^x]+nn[sSſ]a",
    ]
    const atoms = [
      "n", "nn", "a", "nan", "nna", " ", "\n", "-", "!", "x", "né", "é", "ab", "日",
      "\xC1\xAE", "\xE2", "\xC3", "\xF0", "\x80", "\xFF", "\r\n", "\r", "A", "N", "nA",
      "\xC1\xA1", "\xC1\x8E", "nnſa", "nnsa",
    ]
    var r = initRand(20261222)
    for pattern in patterns:
      for flags in [RegexFlags({}), {rfLineMode}, {rfLineMode, rfCrlf}]:
        let fast = re(pattern, flags)
        check fast.regionFold.kind == rlFoldString
        let slow = withoutStrings(fast)
        let fastCtx = newMatchContext()
        let slowCtx = newMatchContext()
        for round in 0 ..< 200:
          var s = ""
          for _ in 0 ..< r.rand(30):
            s.add atoms[r.rand(atoms.high)]
          for start in 0 .. s.len:
            check firstFrom(s, fast, start) == firstFrom(s, slow, start)
            check ctxFrom(fastCtx, s, fast, start) == ctxFrom(slowCtx, s, slow, start)
            let want = firstFrom(s, slow, start)
            if want[0]:
              let cand = nextCandidateIntoCtx(fastCtx, s, fast, start)
              check cand >= 0 and cand <= want[1].a
          check spansOf(fastCtx, s, fast) == spansOf(slowCtx, s, slow)

  test "agrees past the region's stand-down and the distance scan's hand-over":
    # Hits close together: the region stands down after 32, and
    # ``\\w{2,3}nn``'s distance scan then hands over after 16 rounds more.
    const patterns = [
      "\\w+nn!", "\\w{2,3}nn!", "\\w{2,3}nn", "[^x]+nna", "\\w+n[nN]!", "\\w{2,3}n[nN]"
    ]
    const dense = ["nn", "nN", "ann", "n", "nn ", "-nn", "énn", "nn-", "nn\r\n"]
    const tails =
      ["\xE2nn!", "\xC3ann!", "aa\xF0nn!nna", "日nn!", "ann!nna", "\x80abnn!"]
    var r = initRand(20261223)
    for pattern in patterns:
      for flags in [RegexFlags({}), {rfLineMode}, {rfLineMode, rfCrlf}]:
        let fast = re(pattern, flags)
        check fast.regionFold.kind == rlFoldString
        if pattern.startsWith("\\w{2,3}") and flags == {}:
          check fast.distExact.active and fast.distExact.handoff
        let slow = withoutStrings(fast)
        let fastCtx = newMatchContext()
        let slowCtx = newMatchContext()
        for round in 0 ..< 60:
          var s = ""
          for _ in 0 ..< 200 + r.rand(200):
            s.add dense[r.rand(dense.high)]
          for _ in 0 .. r.rand(3):
            s.add tails[r.rand(tails.high)]
          for start in [0, 1, 7, s.len div 2]:
            check firstFrom(s, fast, start) == firstFrom(s, slow, start)
            check ctxFrom(fastCtx, s, fast, start) == ctxFrom(slowCtx, s, slow, start)
          check spansOf(fastCtx, s, fast) == spansOf(slowCtx, s, slow)

suite "a region past leading repeats":
  # Without a required byte or a fold string, the scan walks back from where
  # what the leading repeats are followed by may begin ([Regex.regionScan]),
  # over the repeats' bytes (notes/GREP_WORKLOAD.md §3.26).
  proc skips(pattern: string, flags: RegexFlags = {}): bool =
    let r = re(pattern, flags)
    result = r.regionScan != nil
    if result:
      check r.regionFold.kind == rlSet
      check not r.requiredByte.valid
      check r.requiredByte.regionOk
      check r.regionChain == nil

  when BlockScan:
    # Without the block scan there is no prefix scan to start from.
    test "taken past a leading run":
      check skips("\\s*\\b(Empty|False|Nothing|Null|True)\\b")
      if shuffleWidth() > 0:
        # By its sets alone the caseless rest is not rare enough.
        check skips("(?i:\\s*\\b(Empty|False|Nothing|Null|True)\\b)")
      check skips("\\s*(?:foo|bar)")
      check skips("\\s+(?:TODO|FIXME)")
      check skips("^\\s*(proc|func|var|let|const)\\b")
      check skips("\\s*(?:foo|bar)", {rfLineMode})
      let p = re("\\s*(?:foo|bar)").requiredByte.prefix
      check {uint8(' '), uint8('\t'), uint8('\n'), 0xC2'u8, 0xA0'u8} <= p
      check uint8('f') notin p and uint8('b') notin p

    test "taken past repeats in a group, and before a repeated rest":
      check skips("(\\s+)(?:TODO|FIXME)")
      check skips("^(\\s*)(?:proc|func|var|let|const)\\b")
      check skips("(?:\\s*)(?:foo|bar)")
      check skips("(?<sp>\\s*)(?:foo|bar)")
      check skips("(?:^\\s*)(?:foo|bar)")
      check skips("(\\s*)(\\s*)(?:foo|bar)")
      check skips("\\s*(\\s*(?:foo|bar))")
      check skips("\\s*(?:TODO|FIXME)+")
      check skips("\\s*(?:TODO|FIXME)+\\s*")
      check skips("\\s*((?:TODO|FIXME)+)")
      check skips("\\s*(?:foo|bar)+(\\s*)")
      check skips("\\s*(?:foo|bar)+()")
      check skips("\\s*(?:foo|bar)+(\\b)")
      check skips("\\s*(?:foo|bar)+(?:x?)")
      check skips("(\\s*(?:foo|bar)+)x?")
      check skips("\\s*(\\s*(?:foo|bar)+)x?")
      let p = re("(\\s+)(?:TODO|FIXME)").requiredByte.prefix
      check uint8(' ') in p and uint8('T') notin p
      let q = re("\\s*(?:TODO|FIXME)+").requiredByte.prefix
      check uint8(' ') in q and uint8('T') notin q and uint8('F') notin q

  test "none without a leading run, or where something else starts it":
    check not skips("(?:foo|bar)")
    check not skips("\\s+error")
    check re("\\s+error").requiredByte.valid
    check not skips("(?i)\\s+todo")
    check re("(?i)\\s+todo").regionFold.kind == rlFoldString
    check not skips("\\s*")
    check not skips("\\s*(?:foo|)")
    check not skips("(?<n>\\s*(?:foo|bar))\\g<n>")
    check not skips("(\\s*)")
    check not skips("(\\s*)(?:foo)*")
    check not skips("\\s*(?:foo|bar)*")

  when BlockScan:
    test "agrees with every start tried":
      const patterns = [
        "\\s*\\b(Empty|False|Nothing|Null|True)\\b",
        "(?i:\\s*\\b(Empty|False|Nothing|Null|True)\\b)", "\\s*(?:foo|bar)",
        "\\s+(?:TODO|FIXME)", "^\\s*(proc|func|var)\\b", "(\\s*(?:foo|bar))x?",
        "\\s*?(?:foo|bar)", "\\s*+(?:foo|bar)", "[ab]*\\s*(?:foo|bar)",
        "(\\s+)(?:TODO|FIXME)", "^(\\s*)(?:proc|func|var)\\b", "(?:\\s*)(?:foo|bar)",
        "(?:^\\s*)(?:foo|bar)", "(\\s*)(\\s*)(?:foo|bar)", "\\s*(\\s*(?:foo|bar))",
        "\\s*(?:TODO|FIXME)+", "\\s*(?:foo|bar)+\\s*", "\\s*((?:foo|bar)+)",
        "(\\s*)(?:foo|bar)\\1", "\\s*(?:foo|bar)+(\\s*)", "\\s*(?:foo|bar)+()",
        "\\s*(?:foo|bar)+(\\b)", "(\\s*(?:foo|bar)+)x?", "\\s*(\\s*(?:foo|bar)+)x?",
        "(\\s*(?:foo|bar)+)(\\s*)",
      ]
      const atoms = [
        "foo", "bar", "FOO", "Foo", "Empty", "EMPTY", "empty", "Null", "nul", "True",
        "TODO", "FIXME", "proc", "var", "a", "b", "x", " ", "  ", "\t", "\n", "\r\n",
        "\u00A0", "\u3000", "\u2028", "\xA0", "\xC2", "\xE3\x80", "\xC0\xA0", "ﬀ",
        "K", "-",
      ]
      var r = initRand(20261204)
      for pattern in patterns:
        for flags in [RegexFlags({}), {rfLineMode}]:
          let fast = re(pattern, flags)
          if fast.regionScan == nil:
            # The caseless pattern without buckets ("taken past a leading run").
            check shuffleWidth() == 0
            check pattern.startsWith("(?i")
            continue
          let slow = withoutFoldRegion(fast)
          let fastCtx = newMatchContext()
          let slowCtx = newMatchContext()
          for round in 0 ..< 300:
            var s = ""
            for _ in 0 ..< r.rand(40):
              s.add atoms[r.rand(atoms.high)]
            for start in 0 .. s.len:
              check firstFrom(s, fast, start) == firstFrom(s, slow, start)
              check ctxFrom(fastCtx, s, fast, start) == ctxFrom(slowCtx, s, slow, start)
            check spansOf(fastCtx, s, fast) == spansOf(slowCtx, s, slow)

suite "a region from the required set":
  # Without a required byte, a fold string or leading repeats to start from,
  # the scan walks back from the first leaf every match consumes a byte of
  # the required set from, or from the byte every match consumes right
  # before it and that leaf's together (notes/GREP_WORKLOAD.md §3.30).
  proc regionLen(pattern: string, flags: RegexFlags = {}): int =
    let r = re(pattern, flags)
    if r.regionScan == nil:
      return 0
    check r.regionFold.kind == rlSet
    check not r.requiredByte.valid
    check r.requiredByte.regionOk
    check r.regionChain == nil
    r.regionScan.len

  when BlockScan:
    # Without the block scan the required set gives no region:
    # [matchPrefix] and [lineRun] take no scan there either.
    test "taken from the required set, with the byte before it":
      check regionLen("[a-z]+[0-9]+[a-z]+") == 2
      check regionLen("[a-z]+[0-9]") == 2
      check regionLen("[a-z]+([0-9])") == 2
      check regionLen("[a-z]+(?:[0-9][a-z])+") == 2
      check regionLen("[a-z]+(?=[0-9])[0-9]") == 2
      check regionLen("[a-z]+[0-9]", {rfLineMode}) == 2
      let r = re("[a-z]+[0-9]+[a-z]+")
      check r.regionScan.sets[0] == {uint8('a') .. uint8('z')}
      check r.regionScan.sets[1] == {uint8('0') .. uint8('9')}
      check r.requiredByte.prefix == {uint8('a') .. uint8('z')}
      # Every matching line holds the pair.
      check re("[a-z]+[0-9]+[a-z]+", {rfLineMode}).lineRun != nil

    test "the set alone where nothing one byte wide comes right before it":
      check regionLen("[A-Za-z_]\\w*[0-9]") == 1
      check regionLen("[a-z]*[0-9]+[a-z]") == 1
      check regionLen("\\w+[0-9]") == 1
      check regionLen("(?:[a-z][a-z]|q)[0-9]") == 1
      let p = re("[A-Za-z_]\\w*[0-9]").requiredByte.prefix
      check {uint8('A'), uint8('_'), uint8('5'), 0xC3'u8} <= p
      check uint8(' ') notin p
      check re("[A-Za-z_]\\w*[0-9]", {rfLineMode}).lineRun == nil
      # A set rare enough by itself (``PrefixMinWeight``) is looked for alone,
      # and line mode does not pick its lines by a scan of it.
      check regionLen("[a-z]+[~^]") == 1
      check regionLen("[a-z]+[~^]", {rfLineMode}) == 1
      check re("[a-z]+[~^]", {rfLineMode}).lineRun == nil

  test "none where the set leads, is no ASCII leaf, or under folding":
    check regionLen("[0-9]+[a-z]+") == 0
    check regionLen("[a-z]+\\d") == 0
    check regionLen("(?i)[a-z]+[0-9]") == 0
    check regionLen("[a-z]+x[0-9]") == 0
    check re("[a-z]+x[0-9]").requiredByte.valid
    check regionLen("(?<n>[a-z]+)[0-9]\\g<n>") == 0
    check regionLen("[a-z]+[0-9]?") == 0

  test "agrees with every start tried":
    const patterns = [
      "[a-z]+[0-9]+[a-z]+", "[a-z]+[0-9]", "[A-Za-z_]\\w*[0-9]", "[a-z]+([0-9])",
      "[a-z]+(?:[0-9][a-z])+", "[a-z]+(?=[0-9])[0-9]", "[a-z]*[0-9]+[a-z]", "\\w+[0-9]",
      "(?:[a-z][a-z]|q)[0-9]", "[a-z]+?[0-9]", "[a-z]++[0-9]", "[a-z]{2,}[0-9]{2}",
      "(?:[a-z]+[0-9])+", "[a-z ]+[0-9]", "[a-z]+(?<=[a-z])[0-9]", "[a-z]+\\b[0-9]",
      "\\s+[0-9]+[a-z]", "(?>[a-z]+)[0-9]", "([a-z]+)[0-9]\\1", "[a-z]+(?:\\B[0-9])",
      "^[a-z]+[0-9]", "[a-z]+[0-9]$", "(?:x|[a-z]+)[0-9]", ".[0-9]", "[^0-9]+[0-9]",
      "[a-z]+[~^]",
    ]
    const atoms = [
      "a", "b", "z", "Q", "_", "0", "7", "9", "a1", "ab12", " ", "  ", "\t", "\n",
      "\r\n", "-", "~", "^", "\u0663", "\uFF11", "\xC0\xB0", "\xE0\x80\xB1", "\xC3",
      "é", "\xA0",
    ]
    var r = initRand(20261206)
    var taken = 0
    for pattern in patterns:
      for flags in [RegexFlags({}), {rfLineMode}]:
        let fast = re(pattern, flags)
        if fast.regionScan == nil:
          continue
        inc taken
        var slow = withoutFoldRegion(fast)
        slow.lineRun = nil
        let fastCtx = newMatchContext()
        let slowCtx = newMatchContext()
        for round in 0 ..< 300:
          var s = ""
          for _ in 0 ..< r.rand(40):
            s.add atoms[r.rand(atoms.high)]
          for start in 0 .. s.len:
            check firstFrom(s, fast, start) == firstFrom(s, slow, start)
            check ctxFrom(fastCtx, s, fast, start) == ctxFrom(slowCtx, s, slow, start)
          check spansOf(fastCtx, s, fast) == spansOf(slowCtx, s, slow)
    when BlockScan:
      check taken >= 24
    else:
      check taken == 0

suite "findNeedle":
  test "agrees with find, under sixteen starts and over":
    var r = initRand(20261202)
    for round in 0 ..< 4000:
      let alphabet = if r.rand(1) == 0: "ab" else: "abcdefgh"
      let n = 2 + r.rand(6)
      var needle = newString(n)
      for j in 0 ..< n:
        needle[j] = alphabet[r.rand(alphabet.high)]
      var s = newString(n + r.rand(80))
      for j in 0 ..< s.len:
        s[j] = alphabet[r.rand(alphabet.high)]
      let start = r.rand(s.len)
      let (i1, i2) = rareBytes(needle)
      check findNeedle(bytesOf(s), start, s.len, needle, i1, i2) ==
        find(s, needle, start)

  test "a run that every start fails in stays linear and right":
    let s = repeat('a', 100_000) & "b"
    let needle = repeat('a', 40) & "b"
    check findNeedle(bytesOf(s), 0, s.len, needle, 0, 1) == 100_000 - 40
    check findNeedle(bytesOf(s), 0, s.len - 1, needle, 0, 1) == -1

  test "the skip table, findNeedle's memmem without one, agrees with find":
    var r = initRand(20261204)
    for round in 0 ..< 4000:
      let alphabet = if r.rand(1) == 0: "ab" else: "abcdefgh"
      let n = 2 + r.rand(6)
      var needle = newString(n)
      for j in 0 ..< n:
        needle[j] = alphabet[r.rand(alphabet.high)]
      var s = newString(n + r.rand(80))
      for j in 0 ..< s.len:
        s[j] = alphabet[r.rand(alphabet.high)]
      let start = r.rand(s.len)
      let size = start + r.rand(s.len - start)
      check skipFind(bytesOf(s), start, size, needle) ==
        find(s[0 ..< size], needle, start)

suite "a leading string over the pair scan":
  # A pattern that begins with a string of two bytes or more looks for its
  # starts by the whole string ([Regex.leadLit]); the same ``Regex`` without it
  # looks for the first byte, so its answers are the reference.
  proc withoutLead(r: Regex): Regex =
    result = r
    result.leadLit = RequiredLiteral()

  test "which patterns read a leading string":
    check re("todo:").leadLit.str == "todo:"
    check re("\\bproc\\b").leadLit.str == "proc"
    check re("(ab)(?:c(?=d)d)\\Ke").leadLit.str == "abcde"
    check re("ab{2,}c").leadLit.str == "ab" # the repeat's first iteration
    check re("ab{2}c").leadLit.str == "abbc"
    check re("ab(?i:c)").leadLit.str == "ab"
    check re("日本").leadLit.str == "日本"
    check re("a").leadLit.kind == rlNone # one byte
    check re("ab?c").leadLit.kind == rlNone
    check re("(?i)ab").leadLit.kind == rlNone
    check re("\\Aab").leadLit.kind == rlNone
    # Line mode looks for it inside each line it searches.
    check re("ab", {rfLineMode}).leadLit.str == "ab"
    check re("\\bnew[A-Z]\\w+\\(", {rfLineMode}).leadLit.str == "new"

  test "what an alternation's branches share":
    check re("(?<n>ab)c|abd").leadLit.str == "ab"
    check re("fn is_(\\w+)|fn as_(\\w+)").leadLit.str == "fn "
    check re("\\bab\\.c\\b|ab\\.d").leadLit.str == "ab."
    check re("a(?:bc|bd)").leadLit.str == "ab"
    check re("a(?:bc|bd)e").leadLit.str == "ab" # not past where they part
    check re("ab(?:c|d)").leadLit.str == "ab"
    check re("(?:abc|abd)+x").leadLit.str == "ab"
    check re("(?:ab(?:cd|ce)|abc)").leadLit.str == "abc"
    check re("ab|abc").leadLit.str == "ab" # a branch that ends first
    check re("ab(?i:c)|abC").leadLit.str == "ab"
    check re("日本|日曜").leadLit.str == "日\xE6" # cut inside a character
    check re("abc|abd|xbc").leadLit.kind == rlNone
    check re("abc|abd|").leadLit.kind == rlNone # an empty branch
    check re("abc|(?i)abd").leadLit.kind == rlNone
    check re("abc|a?bd").leadLit.kind == rlNone
    check re("abc|(?:abd)?").leadLit.kind == rlNone
    check re("abc|adc").leadLit.kind == rlNone # one byte
    check re("(?i:abc|abd)").leadLit.kind == rlNone

  test "line mode picks its lines by what the branches share":
    # Longer than the byte [reqWalk] states for the alternation.
    for flags in [{rfLineMode}, {rfLineMode, rfCrlf}]:
      check re("self\\.\\w+\\(|self\\.\\w+ =", flags).lineLit.str == "self."
      check re("th(?:en|ere|ese)", flags).lineLit.str == "the"
      # A longer string further on stays.
      check re("(?:abc|abd)\\w+longer", flags).lineLit.str == "longer"
    check re("self\\.\\w+\\(|self\\.\\w+ =", {rfLineMode}).leadIsLine
    # A byte likely rarer than the string stays, the string rarer replaces it.
    check re("(?:int|inf)\\w*@", {rfLineMode}).lineLit.str == "@"
    check re("(?:    if|    for).*@", {rfLineMode}).lineLit.str == "@"
    check re("(?:gets|geta)\\w*=", {rfLineMode}).lineLit.str == "get"
    # However long the word.
    check re("(?:return|returned)\\w*@", {rfLineMode}).lineLit.str == "@"
    # Nor over a string past ASCII, unless the shared one holds it.
    check re("(?:return|returned)\\w*é", {rfLineMode}).lineLit.str == "é"
    check re("(?:return|returned)\\w*→", {rfLineMode}).lineLit.str == "→"
    check re("(?:日本|日曜)", {rfLineMode}).lineLit.str == "日\xE6"

  test "line mode asks a line for the byte the shared string replaced":
    let r = re("(?:the|thy).*\\)", {rfLineMode})
    check r.lineLit.str == "th"
    check r.lineByte == int16(')')
    check re("(?:gets|geta)\\w*=", {rfLineMode}).lineByte == int16('=')
    # In the string already, or nothing replaced.
    check re("self\\.a|self\\.b", {rfLineMode}).lineByte < 0
    check re("(?:int|inf)\\w*@", {rfLineMode}).lineByte < 0
    check re("(?:the|thy).*\\)").lineByte < 0
    for (s, a, b) in [
      ("the\nx)\nthe )\n", 7, 12),
      ("the\n) the\nthy)", 10, 14), # before the string is no help
      (")\nthe\nthe )", 6, 11),
      ("the )", 0, 5),
      ("\x80the\n\xFFthe )", 6, 11),
    ]:
      let m = search(s, r)
      check m.found
      check m.boundaries[0] == Span(a: a, b: b)
    for s in ["", "the", "the\n)", ")the\n)the", "the\n\n)"]:
      check not search(s, r).found

  test "a longer required string keeps its place over the shared one":
    # Its rarest byte alone let through a line without it, whose attempts
    # raised ``RegexLimitError``.
    for (pattern, lit) in [
      ("(?:gets|geta).*\\)\\)", "))"),
      ("(?:self\\.a|self\\.b).*\\)\\)", "))"),
      ("(?:gets|geta).*\\(\\)", "()"),
    ]:
      let r = re(pattern, {rfLineMode})
      check r.lineLit.str == lit
      check r.lineByte < 0
    let head = repeat("gets ", 20_000) & ")\n"
    let m = search(head & "gets))\n", re("(?:gets|geta).*\\)\\)", {rfLineMode}))
    check m.found
    check m.boundaries[0] == Span(a: head.len, b: head.len + 6)

  test "a stretch between malformed bytes needs the replaced byte too":
    let r = re("(?:the|thy).*\\)", {rfLineMode})
    check r.lineByte == int16(')')
    let the = repeat("the ", 20_000)
    for head in ["\xFF" & the & "\xFF ", "\xFFthe)\xFF" & the & "\xFF"]:
      # From ``start`` on, past the match the second head holds.
      let start = if head[4] == ')': 6 else: 0
      let m = search(head & "the)\n", r, start)
      check m.found
      check m.boundaries[0] == Span(a: head.len, b: head.len + 4)
      check not search(head & ")\n", r, start).found
      check not search(head & ")\xFFthe\n", r, start).found

  test "the replaced byte's lines and stretches agree with it alone":
    var r = initRand(20261223)
    for flags in [{rfLineMode}, {rfLineMode, rfCrlf}, {rfLineMode, rfFindLongest}]:
      for pattern in [
        "(?:the|thy).*\\)", "(?:the|thy)[^)]*\\)", "(?:the|thy).*\\)$",
        "^(?:the|thy).*\\)",
      ]:
        let fast = re(pattern, flags)
        check fast.lineByte == int16(')')
        var slow = fast
        slow.lineLit = RequiredLiteral(kind: rlString, str: ")")
        slow.lineByte = -1
        slow.leadIsLine = false
        for round in 0 ..< 400:
          var s = ""
          for _ in 0 ..< r.rand(14):
            s.add sample(
              r,
              ["the", "thy", "th", ")", " ", "\n", "\r\n", "é", "\xFF", "\x80", "\xE3"],
            )
          for start in 0 .. s.len:
            check firstFrom(s, fast, start) == firstFrom(s, slow, start)

  test "what the branches share keeps the required byte's region":
    for (pattern, lead) in [
      ("(?:\\bint|inf)\\w*\\$f", "in"),
      ("(?:\\breturn|returned)\\w*\\$f", "return"),
      ("(?:\\bset|sete)\\w*\\(", "set"),
    ]:
      let r = re(pattern)
      check not r.literalScan
      check r.altScan
      check r.leadLit.str == lead
      check r.requiredByte.regionOk
    # Past the last required byte no start is tried: each of these ran an
    # attempt to the end from every hit and raised ``RegexLimitError``.
    check not search(";\n" & repeat("fn x\n", 3000), re("(?:\\bfn |fn mut )[^;]*;")).found
    check not search("=" & repeat("let x ", 2000), re("(?:\\blet |let mut )[^=;]*=")).found
    check not search(
      "(" & repeat("set ", 20_000), re("(?:\\bset|sete)[\\w ]*\\(", {rfLineMode})
    ).found
    # ``\\Z`` turns the region off, which leaves the string.
    let byEnd = re("(?:\\bint|inf)\\w*\\$\\Z")
    check byEnd.semiEndAnchored
    check byEnd.leadLit.str == "in"
    check byEnd.altScan
    # The hints weigh the first byte's rate, not the shared string's.
    let byWord = re("(?:in|int)\\s+(?i:todo)")
    check byWord.leadLit.str == "in"
    check byWord.requiredLit.kind == rlFoldString
    check byWord.requiredLit.str == "todo"

  test "no region from a byte the shared string holds":
    for pattern in ["(?:\\bint|inf)\\w*n", "(?:\\bset|sete)\\w*t", "(?:\\bab|abb)\\w*b"]:
      let r = re(pattern)
      check r.altScan and not r.literalScan
      check r.leadLit.kind == rlString
      check r.requiredByte.valid
      check char(r.requiredByte.byte) in r.leadLit.str
      check not r.requiredByte.regionOk
      check r.regionChain == nil
    check re("(?:\\bfn |fn mut )[^;]*;").requiredByte.regionOk
    let m = search("xint in int inf in", re("(?:\\bint|inf)\\w*n"))
    check not m.found
    let n = search("xint int inf inten", re("(?:\\bint|inf)\\w*n"))
    check n.found
    check n.boundaries[0] == Span(a: 13, b: 18)

  test "a string's rate counts characters, not bytes":
    check pickRate("──") == pickRate("─")
    check pickRate("日\xE6") == pickRate("日")
    check pickRate("日本") == pickRate("日") / 4
    check pickRate("日本日") == pickRate("日") / 16
    check pickRate("  ") == pickRate(" ")
    check pickRate("é\xC3") == pickRate("é")

  test "a candidate scan looks for the string where it walks characters":
    let ctx = newMatchContext()
    let r = re("\\bfn is\\b|fn as")
    check r.altScan
    check not r.literalScan
    check r.candidateScan
    check nextCandidateIntoCtx(ctx, "zzf fn as", r) == 4
    check nextCandidateIntoCtx(ctx, "zzf fn as", r, 5) == -1
    check nextCandidateIntoCtx(ctx, "zzf zzz", r) == -1
    # Beside a string further on too, the region then the required byte's.
    for (pattern, lead, further) in [
      ("(?:\\bin|int)\\w*nn", "in", "nn"), ("(?:\\bab|abb)\\w*xx", "ab", "xx")
    ]:
      let both = re(pattern)
      check both.leadLit.str == lead
      check both.regionFold.kind == rlFoldString
      check both.regionFold.str == further
      check both.requiredByte.valid
      check both.candidateScan

  test "agree with the first-byte scan":
    var r = initRand(20261203)
    const patterns = [
      "ab", "aab", "ab\\b", "(ab)+x?", "a(?=b)bc", "ab{1,3}c", "\\bab", "ba\\w*", "éa",
      "ab$", "ab\\K\\w", "abc|aba", "ab\\b|abb+", "a(?:b |bc)", "(ab)x|(ab)c",
      "(?:abc|ab)+x", "ab(?=c)|ab\\b", "éa|éb", "(?<=c)ab|abx", "\\babc|abx",
      "(?<=x)abc|ab\\b", "(?:\\bab|abb)\\w*x", "(?:\\bab|abb)[^x]*x",
      "(?:\\bab|abb)[ab ]*x", "(?:\\bab|abb)\\w*xx", "(?:\\bab|abb)[^c]*xx",
    ]
    let ctx = newMatchContext()
    for pattern in patterns:
      let fast = re(pattern)
      check fast.leadLit.kind == rlString
      let slow = withoutLead(fast)
      for round in 0 ..< 200:
        var s = ""
        let size = r.rand(60)
        while s.len < size:
          s.add sample(r, ["a", "b", "c", "x", " ", "é", "\x80", "aab", "abbc"])
        for start in 0 .. s.len:
          let want = firstFrom(s, slow, start)
          check firstFrom(s, fast, start) == want
          if want[0]:
            let cand = nextCandidateIntoCtx(ctx, s, fast, start)
            check cand >= 0 and cand <= want[1].a

  test "agree with the first-byte scan in line mode":
    # Under ``leadIsLine`` the scan starts at the line's candidate without
    # looking for the string again ([MatchContext.leadAt]); without the hint
    # it looks, without the string it walks first bytes.  All three agree,
    # under the flags that cut the line's view (``rfCrlf``) or read around
    # it, and over lines long enough for [findPair]'s blocks.
    var r = initRand(20261204)
    const patterns = [
      "ab", "aab", "ab\\b", "(ab)+x?", "ab{1,3}c", "\\bab", "ab$", "ab\\K\\w", "éa",
      "abc|aba", "ab$|abx", "(ab)x|(ab)c", "a(?:b |bc)", "(?:ab|abb).*x",
      "(?:\\bab|abb)[^x]*x",
    ]
    const flagSets = [
      {rfLineMode},
      {rfLineMode, rfCrlf},
      {rfLineMode, rfWordBeginEnd},
      {rfLineMode, rfFindLongest},
    ]
    let ctx = newMatchContext()
    for flags in flagSets:
      for pattern in patterns:
        let fast = re(pattern, flags)
        # Under ``rfCrlf`` only where ``literalScan`` holds.
        check fast.leadLit.kind == rlString or rfCrlf in flags and not fast.literalScan
        var unhinted = fast
        unhinted.leadIsLine = false
        # Nor may the reference pick its lines by the string, or by a run,
        # which counts on ``lineLit`` near the end.
        var slow = withoutLead(fast)
        slow.lineLit = RequiredLiteral()
        slow.lineRun = nil
        slow.prefixLines = false
        slow.leadIsLine = false
        for round in 0 ..< 120:
          var s = ""
          # One round in four is a single line long enough for the block
          # scan, the hint landing far from the scan's start.
          let long = round mod 4 == 0
          let size =
            if long:
              40 + r.rand(160)
            else:
              r.rand(60)
          while s.len < size:
            if long:
              s.add sample(r, ["a", "b", "c", "x", " ", "é", "ab", "\r"])
            else:
              s.add sample(
                r,
                [
                  "a", "b", "c", "x", " ", "\n", "é", "\x80", "aab", "a\nb", "ab\r\n",
                  "\r",
                ],
              )
          for start in 0 .. s.len:
            let want = firstFrom(s, slow, start)
            check firstFrom(s, fast, start) == want
            check firstFrom(s, unhinted, start) == want
            check ctxFrom(ctx, s, fast, start) == ctxFrom(ctx, s, slow, start)
          check spansOf(ctx, s, fast) == spansOf(ctx, s, slow)
          check searchBackward(s, fast).matchSpan == searchBackward(s, slow).matchSpan

  test "take the line literal's candidate as the scan's first hit":
    check re("ab", {rfLineMode}).leadIsLine
    check re("\\bproc\\b", {rfLineMode}).leadIsLine
    check not re("ab").leadIsLine # plain mode
    check not re("(?i)ab", {rfLineMode}).leadIsLine # no lead string

suite "a required byte's chain":
  # Where every match consumes runs of known bytes right before its required
  # byte ([RegionChain]), the scan reads them leftwards from each occurrence
  # and passes over one they rule out; the same ``Regex`` without the chain
  # walks back over the union only, so its answers are the reference.
  proc withoutChain(r: Regex): Regex =
    result = r
    result.regionChain = nil

  proc shape(pattern: string): string =
    let ch = withRegion(re(pattern)).regionChain
    if ch == nil:
      "nil"
    else:
      $ch.len & (if ch.complete: " complete" else: "")

  test "which patterns read a chain":
    check shape("(\\w+\\s+){3}\\w+\\(") == "7 complete"
    check shape("\\w+\\s*=") == "2 complete"
    check shape("(\\w+)\\s*=\\s*(\\w+)") == "2 complete"
    check shape("[A-Z]{3,}_[A-Z]+") == "1 complete"
    check shape("[ab]\\s+x?=") == "3 complete" # x? may be empty: \s+ and [ab] apart
    check shape("\\w+\\w=") == "2 complete" # the fixed \w decides where \w+ ends
    check shape("(?:\\w+\\s+){2,}\\(") == "4" # more iterations may come before
    check shape("\\b\\w+=") == "1" # an anchor ends it
    check shape("\\w\\w+=") == "1" # \w+ cannot be told from the \w before it
    check shape("ab\\s+=") == "nil" # the byte is a, the first literal
    check shape("\\w+_\\w+\\(") == "nil" # _ is in \w, before the byte too
    check shape("\\w+(?=\\()") == "nil" # the byte is in a look-ahead
    check shape("[A-Za-z_][A-Za-z0-9_]*\\s*=") == "nil" # only parts that may be empty
    # Under (?i) a leaf reads as its case closure, and a character past ASCII
    # (ſ, K) ends the chain's reading at its floor (notes/GREP_WORKLOAD.md
    # §3.24).
    check shape("(?i)ab=") == "2 complete"
    check shape("(?i)[a-z_]\\(") == "1 complete"
    check shape("(?i:\\w+)\\s*=") == "2 complete"
    check shape("(?i)foo\\(") == "3 complete" # letters of the string before (
    check shape("(?i)[a-zß]\\(") == "nil" # ß consumes "ss"
    check shape("(?i)[[:alpha:]]+=") == "nil" # a predicate under (?i)
    check shape("(?i)é\\(") == "nil" # no byte: é comes first
    check shape("(?i)[^a]+=") == "nil" # = is in [^a], before the byte too
    check shape("proc ") == "nil" # nothing before the byte
    # An empty iteration ends the count: nested counts never multiply.
    check shape("(?:(?:(?:(?:)){1000}){1000}){1000}\\w=") == shape("\\w=")
    check shape("(?:(?:()){100000}){100000}\\w+\\s=") == shape("\\w+\\s=")

  test "chainStart reads the bytes before an occurrence":
    let ch = re("(\\w+\\s+){3}\\w+\\(").regionChain
    proc at(s: string, floor = 0): int =
      chainStart(bytesOf(s), floor, s.find('('), ch)

    check at("a b c(") == -1
    check at("a b c d(") == 0
    check at("x a b c d(") == 2
    check at("x a b c d(", floor = 3) == -1
    check at("a b c\xC3\xA9 d(") == 0 # a run that goes on past ASCII: no answer
    check at("\xF0 a b c d(") == 0 # the lead may take " a " in: no answer
    check at("\xF0xy a b c d(") == 0
    check at("\xF0xyz a b c d(") == 5 # past its reach
    check at("a\tb c d(") == 0
    check at("a b c d (") == -1

  test "agree with the walk over the union":
    var r = initRand(20261205)
    const patterns = [
      "(\\w+\\s+){3}\\w+\\(", "\\w+\\s*=", "(\\w+)\\s*=\\s*(\\w+)", "[A-Z]{3,}_[A-Z]+",
      "(?:\\w+\\s+){2,}\\(", "\\b\\w+=", "[ab]\\s+x?=", "\\w{2}=", "\\w{1,2}\\s=",
      "(?>\\w+)\\(", "\\d+\\s*x?=", "(?:[ab]\\s+){1,2}\\(", "\\w+\\w=", "\\b\\w{3}=",
    ]
    for pattern in patterns:
      for flags in [{}, {rfLineMode}]:
        # As ``re`` builds it: none of these loses its chain to the prefix
        # gate.
        let fast = re(pattern, flags)
        check fast.regionChain != nil
        let slow = withoutChain(fast)
        for round in 0 ..< 200:
          var s = ""
          let size = r.rand(60)
          while s.len < size:
            s.add sample(
              r,
              [
                "a", "bc", "AB", "1", " ", "  ", "\t", "=", "(", "_", "\n", "é",
                "\xE0", "\xF0", "\x80",
              ],
            )
          for start in 0 .. s.len:
            check firstFrom(s, fast, start) == firstFrom(s, slow, start)

suite "a lead chain":
  # Where every match consumes runs of known bytes from its start
  # ([LeadChain]), the scan reads them before entering the matcher and
  # passes over a start they rule out; the same ``Regex`` without the chain
  # enters the matcher there, so its answers are the reference.
  proc withoutLead(r: Regex): Regex =
    result = r
    result.leadChain = nil

  proc shape(pattern: string, flags: RegexFlags = {}): string =
    let ch = re(pattern, flags).leadChain
    if ch == nil:
      return "nil"
    for j in 0 ..< ch.len:
      let e = ch.elems[j]
      if j > 0:
        result.add ' '
      result.add $e.min & ".." & (if e.max < 0: "" else: $e.max)

  test "which patterns read a chain":
    check shape("[a-z]+[0-9]+[a-z]+") == "1.. 1.. 1.."
    check shape("[0-9]+[a-z]+") == "1.. 1.."
    check shape("[a-z]+[0-9]") == "1.. 1..1"
    check shape("[a-z]*[0-9]") == "0.. 1..1"
    check shape("\\w+\\s*=\\s*\\d+") == "1.. 0.. 1..1 0.. 1.."
    check shape("(\\d+)[a-z]+") == "1.. 1.." # a capture consumes as its body
    check shape("\\b\\d+(?=x)[a-z]+") == "1.. 1.." # zero-width items add nothing
    check shape("x\\d{2,4}y") == "1..1 2..4 1..1"
    check shape("(?:\\d+-){2}x") == "1.. 1..1 1.. 1..1 1..1"
    check shape("[a-z]+\\d+\\w") == "1.. 1.." # \\w after \\d+ shares the digits
    check shape("\\d+(?i)x") == "1.. 1..1" # the rest is the flag group's body
    check shape("\\d+(?i:x)") == "1.. 1..1"
    check shape("(?i)[a-z]+\\d") == "1.. 1..1" # the case closure, ſ and K past ASCII
    check shape("[a-z]+|\\d+") == "nil" # an alternation ends it
    check shape("[a-z]+[0-9]?") == "nil" # a last part that may be empty decides nothing
    # Nothing past what the region chain from = has read.
    check shape("\\w+\\s*=") == "nil"
    check shape("\\w+=") == "nil"
    check shape("(\\w+\\s+){3}\\w+\\(") == "nil"
    # Fixed bytes only: the prefix scan's and the lead string's.
    check shape("proc ") == "nil"
    check shape("(?i)foo\\d") == "nil"
    check shape("\\bfn\\b") == "nil"
    check shape("\\w+_\\w+\\(") == "nil" # _ is in \\w: one element
    check shape("^[a-z]+\\d") == "1.. 1..1" # ^ holds after every newline
    check shape("\\A[a-z]+\\d") == "nil" # only one start to try
    check shape("[a-z]+\\1()") == "nil"

  test "leadChainAt reads the bytes from a start":
    let ch = re("[a-z]+[0-9]+[a-z]").leadChain
    # The one read.  The search reads this chain so only under its required
    # set's region, which needs the block scan ([setRegionScan]); under
    # ``-d:reniNoBlockScan`` it has none and [runsScan] goes on past refused
    # starts, as tested below.
    ch.scanRuns = false
    proc at(s: string, p = 0): int =
      leadChainAt(bytesOf(s), p, s.len, ch)

    check at("ab1c") == -2 - 4 # the whole match, read to its end
    check at("abc d") == 3 # past the run of [a-z]
    check at("abc") == 3 # the end of the subject
    check at("ab12") == 2 # the second run is followed by no [a-z]
    check at("1ab") == 0 # no [a-z] at all: the start itself
    check at("x abc1d", 2) == -2 - 7
    check at("ab\xC3\xA91c") == -1 # a run that may go on past ASCII
    check at("ab1\xC3\xA9") == -1 # the last part may begin past ASCII
    check at("\xC3\xA9") == -1
    # Fixed-width parts before the first run: starts inside the run read
    # the same run end, up to as many bytes before it as those parts take.
    let ident = re("[a-z][a-z0-9]*\\s*=").leadChain
    check leadChainAt(bytesOf("abc1 x"), 0, 6, ident) == 3
    check leadChainAt(bytesOf("abc1 ="), 0, 6, ident) == -2 - 6
    check leadChainAt(bytesOf("1bc"), 0, 3, ident) == 0
    let fixed = re("x\\d{2,4}y").leadChain
    check leadChainAt(bytesOf("x12345y"), 0, 7, fixed) == 0 # no run to pass
    # One that may be empty and took nothing stands aside: the run after it
    # is the one to pass.
    for pat in ["[0-9]*[a-z]+[0-9]", "\\s*[a-z]+\\d", "[0-9]?[a-z]+[0-9]"]:
      check leadChainAt(bytesOf("abc d"), 0, 5, re(pat).leadChain) == 3
    check leadChainAt(bytesOf("1abc d"), 0, 6, re("[0-9]*[a-z]+[0-9]").leadChain) == 1
      # past its own run
    # Not past a fixed part after it: from 1, \w* takes "ab" and - holds.
    check leadChainAt(bytesOf("-ab-c="), 0, 6, re("\\w*-\\w+=").leadChain) == 0

  test "which chains are runs only, and where a refusal stops":
    proc stops(pattern: string): string =
      let ch = re(pattern).leadChain
      if ch == nil:
        return "nil"
      for k in 0 ..< ch.len:
        result.add(if ((ch.farStops shr k) and 1) != 0: '1' else: '.')

    check re("(?:\\w+\\s+){3,}").leadChain.scanRuns
    # A required byte's region passes refused starts faster.
    check chainRunsOnly(re("[a-z]+=+[0-9]+").leadChain[])
    check not re("[a-z]+=+[0-9]+").leadChain.scanRuns
    check stops("(?:\\w+\\s+){3,}") == ".11111"
    check stops("[a-z]+[0-9]+[a-z]+") == ".11"
    # [a-f] shares bytes with [a-z] and is not it: from c, cd-ee= matches.
    check stops("[a-z]+-+[a-f]+=+") == ".11."
    check runsRead(bytesOf("ab-cd-ee="), 0, 9, re("[a-z]+-+[a-f]+=+").leadChain) == 2
    # From a start in the second [a-z] run, [0-9] meets the run of [-.] and
    # refuses it there; but a refusal at [-.] itself meets [0-9] at ``q``,
    # which may take it: a1b2.. reads on from b.
    check stops("[a-z]+[0-9]+[a-z]+[-.]+[0-9]+[=:]+") == ".11.11"
    # [0-9] meets the run of [0-5], which it may read differently.
    check stops("[a-z]+[0-9]+[a-z]+[0-5]+[.:]+") == ".11.."
    check runsRead(
      bytesOf("a7b3c9.:"), 0, 8, re("[a-z]+[0-9]+[a-z]+[0-5]+[.:]+").leadChain
    ) == 1
    # Runs only: every element takes one or more bytes, any number, but the
    # last, which may take one.  ``x`` and \\d{2,4} are bounded; \\s in the
    # middle takes one byte.
    check not chainRunsOnly(re("x\\d{2,4}y").leadChain[])
    check chainRunsOnly(re("\\w++\\s").leadChain[]) # a last element of one byte
    check not chainRunsOnly(re("\\w+\\s\\d+").leadChain[])
    # [a-z] here takes one byte, so a refusal at it stops no further than
    # the first run.
    check stops("[a-z]+[0-9]+[a-z]") == ".1."

  test "leadChainAt goes on past refused starts":
    let ch = re("(?:\\w+\\s+){3,}").leadChain
    proc at(s: string, p = 0): int =
      leadChainAt(bytesOf(s), p, s.len, ch)

    check at("let x = foo(1)") == 14 # every start refused, to the end
    check at("a( b c d ") == 3 # the first start the chain reads through
    check at("a( \xC3\xA9 b c d ") == 3 # a byte past ASCII
    check at("a(" & "(".repeat(30) & "b c d ") == 2 + 15 # the gap left to the search
    check at("a b c ") == -1
    # The chain the test above reads once, as a search without a region reads
    # it: on past every start whose byte [a-z] refuses.
    let runs = re("[a-z]+[0-9]+[a-z]").leadChain
    runs.scanRuns = true
    check leadChainAt(bytesOf("abc d"), 0, 5, runs) == 5 # d is refused too
    check leadChainAt(bytesOf("ab12"), 0, 4, runs) == 4 # 1 and 2 by [a-z]
    check leadChainAt(bytesOf("1ab"), 0, 3, runs) == 3
    check leadChainAt(bytesOf("ab1c"), 0, 4, runs) == -2 - 4
    # Under a region, or with an element that is not a run: one read.
    check leadChainAt(bytesOf("a( b c=1"), 0, 8, re("[a-z]+ +[a-z]+=+").leadChain) == 1
    check leadChainAt(bytesOf("a( b c 1"), 0, 8, re("[a-z]+ +[a-z]+ ").leadChain) == 1

  test "agree with entering the matcher at every start":
    var r = initRand(20261206)
    const
      atoms = [
        "[a-z]", "[0-9]", "\\d", "\\w", "\\s", "[ \\t]", "=", "x", "-", "[^a-z]",
        "[a-zé]", "\\h", "[[:alpha:]]", "\\p{L}", "(?:ab)", "(\\d)", "\\b", "(?=\\d)",
        "(?<=a)", "(?i:k)", "ss", "(?:x|y)", "\\K", "$", ".", "\\1", "(?:\\w+\\s+)",
        "(?:[a-z]+-+)", "(?:\\d+[a-z]+)",
      ]
      quants = ["", "", "+", "+", "*", "?", "{2}", "{1,3}", "+?", "++", "{2,}"]
      pieces = [
        "a", "bc", "k", "K", "s", "1", "23", " ", "\t", "=", "-", "x", "_", "\n", "é",
        "日", "\xC5\xBF", "\xE2\x84\xAA", "\xC2\xA0", "\xE0", "\xF0", "\x80", "\r\n",
      ]
    var tested = 0
    for round in 0 ..< 4000:
      var p = ""
      for _ in 0 .. 1 + r.rand(3):
        p.add r.sample(atoms)
        p.add r.sample(quants)
      var flags: RegexFlags
      if r.rand(3) == 0:
        flags.incl rfIgnoreCase
      if r.rand(3) == 0:
        flags.incl rfLineMode
      if r.rand(5) == 0:
        flags.incl rfFindLongest
      if r.rand(5) == 0:
        flags.incl rfAsciiWord
      var fast: Regex
      try:
        fast = re(p, flags)
      except RegexError:
        continue
      if fast.leadChain == nil:
        continue
      inc tested
      let slow = withoutLead(fast)
      for _ in 0 ..< 6:
        var s = ""
        let size = r.rand(40)
        while s.len < size:
          s.add r.sample(pieces)
        checkpoint p & " " & $flags & " " & s.escape
        for start in 0 .. s.len:
          check firstFrom(s, fast, start) == firstFrom(s, slow, start)
        let ctx = newMatchContext()
        check spansOf(ctx, s, fast) == spansOf(ctx, s, slow)
    check tested > 500

  test "far stops agree with entering the matcher at every start":
    # Chains of runs only, from sets that are equal, disjoint or overlap,
    # over subjects of their bytes: where [chainFarStops] is wrong, a start
    # the scan passes over matches.
    var r = initRand(20261208)
    const
      sets =
        ["[a-c]", "[a-c]", "[b-d]", "[0-2]", "[0-2]", "[1-3]", "[-.]", "\\s", "[x]"]
      pieces = ["a", "b", "c", "d", "0", "1", "2", "3", "-", ".", " ", "x", "\xC3\xA9"]
    var tested, deep = 0
    for round in 0 ..< 3000:
      var p = ""
      if r.rand(2) == 0:
        var g = ""
        for _ in 0 .. r.rand(2):
          g.add r.sample(sets) & "+"
        p = "(?:" & g & "){" & $(2 + r.rand(2)) & (if r.rand(1) == 0: ",}" else: "}")
      else:
        for _ in 0 .. 1 + r.rand(5):
          p.add r.sample(sets) & "+"
        if r.rand(2) == 0:
          p.add r.sample(sets) # a last element of one byte
      var fast: Regex
      try:
        fast = re(p)
      except RegexError:
        continue
      if fast.leadChain == nil or not chainRunsOnly(fast.leadChain[]):
        continue
      inc tested
      if (fast.leadChain.farStops shr 2) != 0:
        inc deep
      let slow = withoutLead(fast)
      for _ in 0 ..< 8:
        var s = ""
        let size = r.rand(30)
        while s.len < size:
          s.add r.sample(pieces)
        checkpoint p & " " & s.escape
        for start in 0 .. s.len:
          check firstFrom(s, fast, start) == firstFrom(s, slow, start)
        let ctx = newMatchContext()
        check spansOf(ctx, s, fast) == spansOf(ctx, s, slow)
    check tested > 1000
    check deep > 300

suite "a run every match begins with":
  # Where the first thing a match consumes is a run of at least
  # ``MinRunProbe`` characters ([MinRun]), the scan reads that many bytes
  # from the last one back and passes over every start a refused one among
  # them rules out.
  const Pieces = [
    "a", "bc", "abcd", "deadbeef", "Ab", "K", "s", "1", "234", "56789", " ", " ", "-",
    "_", "\n", "é", "日本", "ж", "\xC5\xBF", "\xE2\x84\xAA", "\xC1\xB3", "\xC1",
    "\xE0", "\xE3", "\xF0", "\x80", "\x80\x80", "\u3000", "\xC2\x85", "\x85", "\u0663",
    "\xC0\xA0", "\xE3\xC0\x80",
  ]

  proc subject(r: var Rand, size: int): string =
    while result.len < size:
      let piece = r.sample(Pieces)
      for _ in 0 .. (if r.rand(3) == 0: r.rand(5) else: 0):
        result.add piece

  test "minRunStart agrees with a walk over the starts":
    var r = initRand(20261219)
    const sets = [
      {uint8('a') .. uint8('f'), uint8('0') .. uint8('9')},
      {uint8('a') .. uint8('z'), uint8('A') .. uint8('Z')},
      {uint8('0') .. uint8('9')},
      {uint8(' ')},
    ]
    let highs = [
      {},
      {0x80'u8 .. 0xFF'u8},
      re("\\s{4,}").leadChain.minRun.high,
      re("\\d{4,}").leadChain.minRun.high,
    ]
    var full, wides, ends = 0
    for round in 0 ..< 20000:
      let s = r.subject(r.rand(60))
      let run = MinRun(
        n: 4 + r.rand(5), accept: r.sample(sets), high: r.sample(highs), goOn: true
      )
      run.gapSet = run.accept
      if run.high != {}:
        run.gapSet = run.gapSet + {0x80'u8 .. 0xFF'u8}
      if r.rand(1) == 0:
        run.gap = initByteSetScan(run.gapSet)
      # Whether ``run.n`` characters from ``p`` are each one the run may take.
      proc holds(p: int): bool =
        var q = p
        for _ in 1 .. run.n:
          if q >= s.len:
            return false
          let b = s[q].uint8
          if b < 0x80'u8:
            if b notin run.accept:
              return false
          elif b notin run.high or q + encLen(b) > s.len:
            return false
          q += encLen(b)
        true

      var p = 0
      for _ in 0 .. r.rand(3):
        if p < s.len:
          p += encLen(s[p].uint8)
      if s.len == 0 or p > s.len:
        continue
      checkpoint s.escape & " " & $(run.n, run.accept, run.high, run.gap.runs) & " from " &
        $p
      run.goOn = r.rand(3) != 0
      var wide: bool
      let got = minRunStart(bytesOf(s), p, s.len, s.len, run, wide)
      var q = p
      while q < got:
        check not holds(q)
        q += encLen(s[q].uint8)
      check got >= p
      if got == s.len:
        inc ends
      else:
        check q == got # a start of the walk's own
        if wide:
          inc wides
        elif run.goOn:
          inc full
          check holds(got)
          for i in got ..< got + run.n:
            check s[i].uint8 in run.accept
      # Bounded: no start before ``bound`` is lost, and the answer is the same
      # unless the bytes leave one undecided.
      let bound = p + r.rand(s.len - p)
      var wideTo: bool
      let to = minRunStart(bytesOf(s), p, s.len, bound, run, wideTo)
      q = p
      while q < min(to, bound):
        check not holds(q)
        q += encLen(s[q].uint8)
      if to < bound and run.goOn:
        check (to, wideTo) == (got, wide)
      elif to >= bound and run.goOn and not wide:
        check got >= bound
    check full > 1000
    check wides > 1000
    check ends > 1000

  test "counts characters past ASCII":
    proc start(s: string, n: int, goOn = true): (int, bool) =
      var run = MinRun(
        n: n, accept: {uint8('a') .. uint8('z')}, high: {0x80'u8 .. 0xFF'u8}, goOn: goOn
      )
      var wide: bool
      let p = minRunStart(bytesOf(s), 0, s.len, s.len, run, wide)
      (p, wide)

    check start("ééé abcdef", 6) == (7, false)
    check start("ééé abcdef", 6, goOn = false) == (7, false)
    check start("日本語 éééééé", 6) == (10, true)
    check start("éééééa.", 6) == (0, true)
    check start("ééééé", 6) == (10, false) # the subject's end
    check start("😀😀 abcdef", 6) == (9, false)
    check start("😀😀😀😀😀😀", 6) == (0, true)
    # Not told by the bytes: malformed.
    check start("é\xF0\x9F\x98 abcdef", 6) == (0, true)
    check start("\xF5\xF5\xF5 abcdef", 6) == (0, true)
    check start("ééé\xC3 abcdef", 6) == (0, true)
    check start("éé abcdef", 4) == (0, true) # below ``MinRunCount``

  test "which patterns look for a run":
    proc shape(pattern: string, flags: RegexFlags = {}): string =
      let x = re(pattern, flags)
      if x.leadChain == nil or x.leadChain.minRun == nil:
        return "nil"
      let run = x.leadChain.minRun
      result = $run.n
      if run.high == {}:
        result.add " ascii"
      if run.goOn:
        result.add " on"
      if x.soleScan != nil and x.soleScan.minRun != nil:
        result.add " sole"

    check shape("[a-z]{4,}") == "4 ascii on"
    check shape("[a-z]{5,}") == "5 ascii on sole"
    check shape("[a-z]{8,13}") == "8 ascii on sole"
    check shape("\\w{5,}") == "5 on" # no characters counted: not the sole scan's
    check shape("\\S{8,}") == "8 on sole"
    check shape("[0-9]{6,}") == "6 ascii on" # digits are looked for in blocks
    check shape("[0-9]{8,}") == "8 ascii on sole"
    check shape("\\b[0-9a-f]{40}\\b") == "40 ascii on"
    check shape("(\\w{12,})") == "12 on" # past ASCII too
    check shape("\\w{12,}", {rfAsciiWord}) == "12 on sole" # the family, flags unread
    check shape("(?i)[a-z]{8,}\\b") == "8 on" # ſ and K
    check shape("[a-z]{3,}") == "nil"
    check shape("[a-z]+") == "nil"
    check shape("a{8,}") == "nil" # a literal scan steps by bytes
    # Nor a chain of that one element, which would be read to its run's end
    # at every start: ``a{4,}?`` took quadratic time.
    check re("a{4,}?").leadChain == nil
    # Fixed elements after it do not matter.
    check shape("[0-9a-f]{40}\\s") == "40 ascii on"
    check shape("[a-z]{3}\\s") == "nil"
    check shape("[a-z]?[0-9]{8}") == "nil" # not the first element
    # The search has a faster way to the next start: one stride a call.
    check shape("(?<=x)[a-z]{8,}") == "8 ascii"
    # So has the prefix scan, which a build without the block or the bucket
    # scan lays out for fewer patterns.
    for pattern in ["(?i)a{4,}b", "(?i)x{4,}[a-z]"]:
      checkpoint pattern
      let x = re(pattern)
      # Without the block scan ``memchr`` looks for the pair, as below.
      check x.leadChain.minRun.goOn == (BlockScan and x.prefixScan == nil)
    when BlockScan:
      check re("(?i)a{4,}b").prefixScan != nil
    # Bytes the search has ``memchr`` for are looked for in blocks here too,
    # not in strides up to the subject's end.
    for pattern in ["[=]{4,}\\b", "[<>]{4,}\\b", "[0-9]{4,}\\b"]:
      checkpoint pattern
      let run = re(pattern).leadChain.minRun
      # Without the block scan the search's ``memchr`` goes on from a refused
      # start, and strides where it has none: ``[QZ]{4,}\b`` took strides to
      # the subject's end, 48x slower.
      check run.goOn == (BlockScan or pattern[1] == '0')
      check (run.gap.runs > 0) == BlockScan
    check re("[a-z]{4,}\\b").leadChain.minRun.gap.runs == 0
    when BlockScan:
      # So where a look-ahead leaves it few bytes to stop at, and it looks
      # for those fast.
      for pattern in [
        "(?=[A-Z])\\w{8,}\\b", "(?=[QZ])[A-Za-z]{6,}\\b", "(?=[0-9])\\h{8,}\\b",
        "(?=[xyz])\\w{4,}\\b",
      ]:
        checkpoint pattern
        check not re(pattern).leadChain.minRun.goOn
    # Not where most words hold one of them.
    for pattern in ["(?=[a-m])\\w{8,}\\b", "(?=[a-z])\\w{8,}\\b", "(?!_)\\w{8,}\\b"]:
      checkpoint pattern
      check re(pattern).leadChain.minRun.goOn

  test "a family's bytes past ASCII hold every character of it":
    for (pattern, one, narrow) in [
      ("\\s{4,}", "\\s", true),
      ("\\d{4,}", "\\d", true),
      ("[\\s\\d]{4,}", "[\\s\\d]", true),
      ("[[:space:]]{4,}", "[[:space:]]", true),
      ("\\w{4,}", "\\w", false),
      ("\\S{4,}", "\\S", false),
      ("[\\sé]{4,}", "[\\sé]", false),
    ]:
      checkpoint pattern
      let high = re(pattern).leadChain.minRun.high
      check {0x80'u8 .. 0xBF'u8} <= high
      check (high == {0x80'u8 .. 0xFF'u8}) != narrow
      let x = re(one)
      var missed = 0
      for cp in 0x80 .. 0x10FFFF:
        if cp in 0xD800 .. 0xDFFF:
          continue
        let c = $Rune(cp)
        if c[0].uint8 notin high and search(c, x).found:
          inc missed
      check missed == 0
    # Overlong forms are decoded as what they encode, stray bytes as
    # themselves: the answers stay the matcher's.
    for c in ["\xC0\xA0", "\xE0\x82\x85", "\xF0\x80\x80\xA0", "\x85", "\xE3\xC0\x80"]:
      for lead in ["", "д", " д\x85", "\xD0", "\xE3"]:
        let s = lead & c.repeat(6) & "д"
        let fast = re("\\s{6}")
        var slow = fast
        slow.leadChain = nil
        slow.setSoleScan(nil)
        checkpoint s.escape
        check search(s, fast).found == search(s, slow).found

  test "passes another script by its first bytes":
    proc start(s, pattern: string): (int, bool) =
      var wide: bool
      let run = re(pattern).leadChain.minRun
      let p = minRunStart(bytesOf(s), 0, s.len, s.len, run, wide)
      (p, wide)

    let cyr = "слово ".repeat(50)
    check start(cyr, "\\s{12}\\b") == (cyr.len, false)
    check start(cyr, "\\d{12}\\b") == (cyr.len, false)
    check start(cyr & " ".repeat(12), "\\s{12}\\b") == (cyr.len - 1, false)
    # The character that ends a count is refused by its first byte too.
    check start("\u3000\u3000字" & " ".repeat(6), "\\s{6}\\b") == (9, false)

  test "a run the chain does not refuse turns it off, anchors or not":
    # ``\\b`` refuses most starts: counted as the chain's, they kept it on.
    let x = re("\\b[^\\n]{20}$")
    var slow = x
    slow.leadChain = nil
    let ctx = newMatchContext()
    let s = "abcdefg ".repeat(500) & "\n" & "ab\n".repeat(2000) & "x".repeat(30)
    discard ctxFrom(ctx, "abcdefg ".repeat(100), x, 0)
    check ctx.leadChainWaste < 0
    check spansOf(ctx, s, x) == spansOf(ctx, s, slow)
    # Refusals of its own keep it on.
    let keep = newMatchContext()
    discard ctxFrom(keep, "abcdefg\n".repeat(5000), x, 0)
    check keep.leadChainWaste >= 0

  test "starts past ASCII the bytes do not decide turn it off":
    # Short words and spaces refuse enough to keep the chain on, if each
    # undecided start counts for less than a refusal.
    let s = "слово дело и ещё ".repeat(200)
    for pattern in ["\\w{4}\\b", "\\w{5,}\\b", "\\S{4,}\\b"]:
      checkpoint pattern
      let x = re(pattern)
      var slow = x
      slow.leadChain = nil
      let ctx = newMatchContext()
      var m: Match
      var sc = initMatchScanner(s)
      var off = false
      while scanNext(sc, ctx, s, x, m):
        off = off or ctx.leadChainWaste < 0
      check off
      check spansOf(ctx, s, x) == spansOf(ctx, s, slow)
    # Counted characters refuse nearly every word.
    let ctx = newMatchContext()
    check not ctxFrom(ctx, s, re("\\b\\w{12,}\\b"), 0)[0]
    check ctx.leadChainWaste >= 0

  test "undecided starts that alternate with refusals turn it off":
    for (s, pattern) in [
      ("a 日本語 b 日本 ", "\\S{5,}"),
      ("я дело и ещё ", "\\w{5,}\\b"),
      ("a 𝟘𝟙𝟚 b 𝟘𝟙 ", "\\S{5,}\\b"),
    ]:
      checkpoint pattern
      let ctx = newMatchContext()
      check not ctxFrom(ctx, s.repeat(100), re(pattern), 0)[0]
      check ctx.leadChainWaste < 0
    # Four-byte characters are counted as the others are.
    let ctx = newMatchContext()
    check not ctxFrom(ctx, "a 𝟘𝟙𝟚 b 𝟘𝟙 ".repeat(100), re("\\S{8,}"), 0)[
      0
    ]
    check ctx.leadChainWaste >= 0

  test "a read past many refused starts counts as many":
    # As one refusal each they turned off the read, and then the prefilter,
    # which passes most of the text.
    const words =
      ["слово", "дело", "и", "ещё", "а", "международный"]
    var r = initRand(20261222)
    var s = ""
    for _ in 0 ..< 20_000:
      s.add r.sample(words)
      s.add ' '
    for pattern in ["(?<![a-z])\\w{8,}", "(?!a)\\w{8,}"]:
      checkpoint pattern
      let x = re(pattern)
      check x.leadChain.minRun.goOn
      var slow = x
      slow.leadChain = nil
      let ctx = newMatchContext()
      var m: Match
      var sc = initMatchScanner(s)
      var off = false
      while scanNext(sc, ctx, s, x, m):
        off = off or ctx.leadChainWaste < 0 or ctx.leadLeafOff
      check not off
      check spansOf(ctx, s, x) == spansOf(ctx, s, slow)

  test "a bounded walk stops at its bound":
    let s = "Ab1 " & "Cd2 ".repeat(1000) & "ABCDEFGH"
    let ch = re("[A-Z]{8}[0-9]").leadChain
    check leadChainAt(bytesOf(s), 0, s.len, ch) == s.len - 8
    let to = leadChainBefore(bytesOf(s), 0, s.len, 100, ch)
    check to in 100 .. 108

  test "a minimum's read comes back on with the prefilter":
    # Nothing else keeps the prefilter on here, so it goes off soon after the
    # read does, and the starts it sits out count for both.
    let x = re("[a-z]{12}\\b")
    let ctx = newMatchContext()
    check not ctxFrom(ctx, "a".repeat(6_000) & "1", x, 0)[0]
    check ctx.leadChainWaste < 0 and ctx.leadLeafOff
    check not ctxFrom(ctx, "ab cd 1 ".repeat(2_000), x, 0)[0]
    check ctx.leadChainWaste >= 0 and not ctx.leadLeafOff

  test "a long count leaves the step limit its say":
    # The chain reads at most ``LeadChainMost`` counted bytes a start
    # uncharged, and keeps every count whole: cut short, it lost what follows
    # the count, and the matcher ran out of steps.
    check re("[a-f]{1000}[a-z]").leadChain.len == 2
    check re("[a-f]{1000}[a-z]").leadChain.minRun.n == LeadChainCounted
    check re("(?!a)[a-f]{1000,}").leadChain.minRun.n == LeadChainCounted
    check re("[a-f]{511}[e-z][0-9]").leadChain.len == 3
    check re("[a-f]{256}[g-z]+").leadChain.len == 2
    for (pattern, elems, passes) in [
      ("[ab]{4}[a-c]{1000}[g-z]+", 3, false),
      ("[ab]{4}[a-c]{1020}[g-z]+", 3, false),
      ("[ab]{4}[a-c]{1021}[g-z]+", 3, true),
      ("[a-f]{600}[a-c]{600}[g-z]+", 3, true),
      ("[ab][a-f]{600}\\d+", 3, false),
      ("-?[a-z]{5000}", 2, true),
    ]:
      checkpoint pattern
      let ch = re(pattern).leadChain
      check ch.len == elems and ch.mayPassCount == passes
    check re("[a-z]{1,255}\\d+").leadChain.len == 2
    check re("\\w{2,200}\\s\\d").leadChain.len == 3
    check not re("[a-z]{1,255}\\d+").leadChain.mayPassCount
    check not re("[ab][a-z]{1,1000}\\d{1,22}x").leadChain.mayPassCount
    check re("[ab][a-z]{1,1000}\\d{1,23}x").leadChain.mayPassCount
    # Of a last one only the minimum refuses a start, so no more is read.
    block:
      let ch = re("-?[a-z]{3,5000}\\b").leadChain
      check ch.len == 2 and ch.elems[1].min == 3 and ch.elems[1].max == 3
      check not ch.mayPassCount
    # Only the elements the chain keeps count: one at its end that may be
    # empty is dropped.
    block:
      let ch = re("[a-z]{2,}\\d[x]{0,2000}").leadChain
      check ch.len == 2 and not ch.mayPassCount and not ch.detour
    for pattern in [
      "[ab][a-f]{1,5000}[g-z]+", "[ab]{2}[a-f]{0,5000}[g-z]+", "[ab][a-f]{1,5000}[g-z]"
    ]:
      checkpoint pattern
      let ch = re(pattern).leadChain
      for n in [1, 4, 100, 101, 1022, 1023, 1024, 1025, 1500]:
        # A digit past the run refuses every start the read decides.
        let t = "a".repeat(n) & "1"
        let got = leadChainAt(bytesOf(t), 0, t.len, ch)
        check (got == LeadChainLong) == (n >= LeadChainMost)
        var total = 0
        check leadChainLong(bytesOf(t), 0, t.len, ch, total) == 0
        check total == n
    for n in [98, 99, 100, 101, 254, 255, 256]:
      let t = "-" & "a".repeat(n) & "7"
      let m = search(t, re("[a-z]{1,255}\\d+"))
      check m.found and m.boundaries[0].a == max(1, n - 254)
    # The sole scan runs no attempt, and looks for the whole minimum.
    check re("[a-z]{300,}").soleScan.minRun.n == 300
    let s = "a".repeat(20_000) & ".g"
    for pattern in [
      "[a-f]{10000}[a-z]\\d", "[ab]{4}[a-c]{10000}[g-z]", "[ab][a-f]{10000}[g-z]+",
      "[ab][a-f]{1,10000}[g-z]+",
    ]:
      checkpoint pattern
      expect RegexLimitError:
        discard search(s, re(pattern), stepLimit = 100_000)
    # These raised at the default limit, the count cut to 512 bytes.
    for (pattern, text) in [
      ("[ab][a-z]{600}\\d+", "a".repeat(100_000) & ". 1 gz"),
      ("[ab]{4}[a-c]{1000}[g-z]+", s),
      ("-?[a-z]{5000}", ("a".repeat(4_999) & " ").repeat(20)),
      # These at eight bytes a step.
      ("[ab]{2}[a-c]{1,5000}\\d+", "a".repeat(100_000)),
      ("[ab][a-z]{1,3000}\\d", "a".repeat(70_000)),
    ]:
      checkpoint pattern
      check not search(text, re(pattern)).found
    # One whose maximum alone is long answers at the default limit, where the
    # matcher would run out of steps: it is read, not handed over.
    for (pattern, tail) in [
      ("[a-z]{1,255}\\d+", "abcd12"),
      ("[a-z]{4,255}\\d", "abcd1"),
      ("[a-z]{1,1000}\\d+", "abcd12"),
      ("[A-Za-z]{2,200}\\s*\\d+", "abcd 12"),
      ("\\w{1,255}\\s+\\d+", "abcd 12"),
      ("[a-z]{1,1100}\\d+", "abcd12"),
      ("[a-z]{1,2000}\\d+", "abcd12"),
      ("[a-z]{4,2000}\\d+", "abcd12"),
      ("[a-f]{128}\\s+", "a".repeat(128) & "  "),
      ("[a-f]{256}\\s+", "a".repeat(256) & "  "),
      ("[a-f]{511}\\s+", "a".repeat(511) & "  "),
    ]:
      checkpoint pattern
      for run in ["a".repeat(100_000), ("a".repeat(1000) & ".").repeat(100)]:
        let t = run & "; " & tail
        let m = search(t, re(pattern))
        check m.found and m.boundaries[0] == Span(a: run.len + 2, b: t.len)
    # What the charged read takes counts, and draws on the limit in the end.
    block:
      let ctx = newMatchContext()
      let t = "a".repeat(2_000) & ". 1"
      check not ctxFrom(ctx, t, re("[ab][a-z]{1,2000}\\d+"), 0)[0]
      var want = 0
      for n in LeadChainMost .. 2_000:
        want += (n - LeadChainMost) div LeadChainBytesPerStep
      # The search may pass the first few starts by other means.
      check ctx.stepsUsed <= want and ctx.stepsUsed > want - want div 20
    # Where the start is let through, its attempt alone pays for them.
    for (pattern, text, limit) in [
      ("[ab][a-z]{1,3000}\\d", "a".repeat(3_000) & "1", 3_100),
      ("[a-z]+\\d{1,5000}[xy]", "a" & "1".repeat(3_000) & "x", 3_100),
    ]:
      checkpoint pattern
      let m = search(text, re(pattern), stepLimit = limit)
      check m.found and m.boundaries[0] == Span(a: 0, b: text.len)
    expect RegexLimitError:
      discard search("a".repeat(300_000) & ".1", re("[ab][a-z]{1,30000}\\d+"))
    # What the minimum's read leaves unread is still asked for.
    for n in [511, 512, 513, 600, 601, 602]:
      let t = "-" & "a".repeat(n) & "g "
      check search(t, re("[a-f]{600}[g-z]")).found == (n >= 600)
      check search(t, re("[a-f]{100}[g-z]")).found == (n >= 100)
      check search(t, re("[a-f]{60}[a-c]{60}g")).found == (n >= 120)
      check search(t, re("[a-g]{151,}")).found == (n >= 150)

  test "a counted first element that takes its whole run is read once":
    var literal = 0
    proc whole(pattern: string): bool =
      let ch = re(pattern).leadChain
      ch != nil and ch.wholeRuns > 0

    for pattern in [
      "[a-z]{600}\\d+", "[a-z]{1,5000}\\d+", "[a-z]{0,9}\\d", "\\b([a-z]{4})\\d",
      "[a-z]{2,9}-?\\d+",
    ]:
      checkpoint pattern
      check whole(pattern)
    for pattern in [
      "[a-z]{600}[a-f]", "[a-z]{600}", "[a-z]{600}\\d*", "[a-z]+\\d+", "[a-z]\\d+",
      "[a-z]{4}-?[a-f]", "-?[a-z]{600}[a-f]", "-?[a-z]+\\d+", "x[a-z]{600}\\d+",
    ]:
      checkpoint pattern
      check not whole(pattern)
    # A literal scan steps one byte past a refusal whatever the read returns.
    for pattern in ["a{2,9}b", "a{4,}b{2,9}c", "a{2,5000}\\d"]:
      let x = re(pattern)
      if x.literalScan and x.leadChain != nil:
        inc literal
        check x.leadChain.wholeRuns == 0
    check literal > 0
    # Its counts are not among those the read has to count.
    let long = re("[a-z]{600,9000}\\d{1000}x").leadChain
    check long.len == 3 and long.elems[0].min == 600 and long.elems[0].max == 9000
    check long.elems[1].min == 1000 and not long.mayPassCount
    check re("[a-z]{1,9}\\d{1,5000}x").leadChain.mayPassCount
    # A run too long, too short, refused past its end, and left open.
    let ch = re("[a-z]{2,5}\\d").leadChain
    proc at(ch: LeadChain, t: string, p: int, bound = -1): int =
      if bound < 0:
        leadChainAt(bytesOf(t), p, t.len, ch)
      else:
        leadChainBefore(bytesOf(t), p, t.len, bound, ch)

    check ch.at("abcdefgh1", 0) == 3
    check ch.at("abcdefgh1", 3) == -1
    check ch.at("abcdefgh1", 7) == 8
    check ch.at("abcde-", 0) == 5
    check ch.at("abcde", 0) == 5
    check ch.at("a\u00e91", 0) == -1
    check ch.at("abc\u00e91", 0) == -1
    check ch.at("abcdefgh\u00e91", 0) == 3
    # No start at or past the bound is asked for, and none before it refused
    # without its bytes.
    check ch.at("a".repeat(50) & "1", 0, 10) == 10
    check ch.at("a".repeat(13) & "1", 0, 10) == 8
    check ch.at("a".repeat(15) & "1", 10, 11) == -1
    # Both lengths of count answer over runs that are longer, with no step
    # charged for the starts refused.
    for (pattern, tail) in [
      ("[a-z]{513}\\d+", "a".repeat(513) & "12"),
      ("[a-z]{600}\\d+", "a".repeat(600) & "12"),
      ("[a-f]{1000}[g-z]+", "a".repeat(1000) & "gz"),
      ("[a-z]{1,3000}\\d+", "ab12"),
      ("[a-z]{1,5000}\\d+", "ab12"),
      ("[a-z]{1,9000}\\d+", "ab12"),
    ]:
      checkpoint pattern
      let t = "a".repeat(300_000) & "; " & tail
      let m = search(t, re(pattern))
      check m.found and m.boundaries[0] == Span(a: 300_002, b: t.len)
      let ctx = newMatchContext()
      check not ctxFrom(ctx, "a".repeat(300_000) & "; ", re(pattern), 0)[0]
      check ctx.stepsUsed == 0

  test "a refusal past a whole run goes past the unbounded one after it":
    proc at(pattern, t: string): int =
      leadChainAt(bytesOf(t), 0, t.len, re(pattern).leadChain)

    check at("[a-z]{2}\\s+\\d", "ab    x") == 6
    check at("[a-z]{2}\\s*\\d", "ab    x") == 6
    check at("[a-z]{2}\\s+\\d", "abx") == 1 # the first run is too long
    check at("[a-z]{2}\\s+\\d", "ab-") == 2
    # Not where a start inside the later run may match.
    check at("[a-z]{2}:[a-z]+\\d", "ab:cdxy:z1") == 2
    check at("\\s?[a-z]{2}\\s+\\d", "ab   cd 1") == 2
    const
      letters = "aab  :1-"
      patterns = [
        "[ab]{2}\\s+\\d", "[ab]{1,2}\\s*\\d", "[ab]{2}:[ab]+\\d", "\\s?[ab]{2}\\s+\\d",
        "[ab]{0,2}\\s+\\d", "-{0,2}[ab]+\\d", "[ab]{2}\\s*:+\\d",
        "[ab]{2,3}\\s+[ab]{2}\\d",
      ]
    var rng = initRand(20261220)
    var met = 0
    for pattern in patterns:
      let x = re(pattern)
      check x.leadChain.wholeRuns > 0
      for _ in 1 .. 2_000:
        var t = ""
        for _ in 1 .. rng.rand(1 .. 14):
          t.add letters[rng.rand(letters.high)]
        let next = leadChainAt(bytesOf(t), 0, t.len, x.leadChain)
        if next >= 0:
          # No start it passed matches.
          for p in 0 ..< max(1, next):
            if matchAt(t, x, p).found:
              checkpoint pattern & " on " & t.escape & " at " & $p
              fail()
        else:
          inc met
    check met > 0

  test "starts a whole run's read passes keep the prefilter on":
    # Counted as one refusal a run, they turned it off, and the matcher ran
    # out of steps over the next runs.
    for (pattern, text, found) in [
      ("\\w{1,255}\\s\\p{Lu}", ("a".repeat(1000) & " ").repeat(300) & "Xyz", true),
      ("\\w{1,200}\\s\\p{Lu}", ("a".repeat(3000) & "\n").repeat(200), false),
    ]:
      checkpoint pattern
      let ctx = newMatchContext()
      check ctxFrom(ctx, text, re(pattern), 0)[0] == found
      check not ctx.leadLeafOff

  test "elements that may be empty before a whole run are read with it":
    for (pattern, runs) in [
      ("-?[a-z]{600}\\d+", 2),
      ("[A-Z]{0,3}[a-z]{600,700}\\d+", 2),
      ("-?[+]?([a-z]{1,5000})\\d+", 3),
      ("-*[a-z]{600}\\d+", 2),
      ("-{0,9}[a-z]+\\d", 1), # not a counted one past it
    ]:
      checkpoint pattern
      check re(pattern).leadChain.wholeRuns == runs
    let long = re("-?[a-z]{600}\\d{1000}x").leadChain
    check long.len == 4 and long.elems[1].min == 600
    check long.elems[2].min == 1000
    let ch = re("-{0,2}[a-z]{2,5}\\d").leadChain
    proc at(t: string, p: int, bound = -1): int =
      leadChainBefore(bytesOf(t), p, t.len, (if bound < 0: t.len else: bound), ch)

    check at("--abc1", 0) == -1
    check at("---abc1", 0) == 1 # one too many: the next start may do
    check at("--abcdefg1", 0) == 4 # a run too long: past the dashes too
    check at("--abc.", 0) == 5
    check at("--a1", 0) == 3
    check at("--.", 0) == 2
    check at(".abc1", 0) == 0
    check at("--abc\u00e9", 0) == -1
    check at("--\u00e9", 0) == -1
    check at("--" & "a".repeat(50) & "1", 0, 1) == 3 # past the bound already
    check at("--" & "a".repeat(50) & "1", 0, 10) == 10
    # These raised ``RegexLimitError``: the count was cut to 512, and what
    # follows it dropped, or its bytes charged again at every start.
    for (pattern, tail) in [
      ("-?[a-z]{513}\\d+", "-" & "a".repeat(513) & "12"),
      ("-?[a-z]{600}\\d+", "a".repeat(600) & "12"),
      ("[A-Z]?[a-z]{600,700}\\d+", "Q" & "a".repeat(650) & "12"),
      ("-*[a-z]{600}\\d+", "--" & "a".repeat(600) & "12"),
      ("-?[a-z]{1,5000}\\d+", "-ab12"),
      ("-?[a-z]{1,9000}\\d+", "ab12"),
    ]:
      checkpoint pattern
      let t = "a".repeat(300_000) & "; " & tail
      let m = search(t, re(pattern))
      check m.found and m.boundaries[0] == Span(a: 300_002, b: t.len)
      let ctx = newMatchContext()
      check not ctxFrom(ctx, "a".repeat(300_000) & "; ", re(pattern), 0)[0]
      check ctx.stepsUsed == 0

  test "a whole-run read refuses only starts the chain refuses one by one":
    proc holds(ch: LeadChain, t: string, p: int): bool =
      ## Whether the elements read in turn from ``p`` all take enough.
      var q = p
      for j in 0 ..< ch.len:
        var c = 0
        while q < t.len and uint8(t[q]) in ch.elems[j].accept and
            (ch.elems[j].max < 0 or c < int(ch.elems[j].max)):
          inc q
          inc c
        if c < int(ch.elems[j].min):
          return false
      true

    var r = initRand(20261222)
    const
      optional = ["", "-?", "-{0,2}", "-*", "-?[+]?", "[+]{0,3}-{0,2}", "[-+]?"]
      counted = ["[ab]{2}", "[ab]{1,3}", "[ab]{2,5}", "[ab]{0,2}", "[ab]{1,20}"]
      nexts = ["1", "1+", "-", "[-1]", "c?1", "1{2}", "[-+]+1"]
    var refused, tested = 0
    for o in optional:
      for c in counted:
        for n in nexts:
          let ch = re(o & c & n).leadChain
          if ch == nil or ch.wholeRuns == 0:
            continue
          inc tested
          checkpoint o & c & n
          for _ in 0 ..< 40:
            var t = ""
            for _ in 0 .. r.rand(20):
              t.add r.sample(["a", "b", "a", "ab", "-", "--", "+", "1", "c"])
            for p in 0 ..< t.len:
              let bound = p + 1 + r.rand(t.len - p - 1)
              let to = leadChainBefore(bytesOf(t), p, t.len, bound, ch)
              if to >= 0:
                inc refused
                for s in p ..< min(bound, max(to, p + 1)):
                  if holds(ch, t, s):
                    checkpoint t.escape & " " & $(p, bound, to, s)
                    fail()
              else:
                check holds(ch, t, p)
    check tested > 100
    check refused > 10_000

  test "a first element that takes nothing leaves the read to the rest":
    # The read went back to the next start, and over the rest of the run from
    # there, quadratic and with no step charged.
    for pattern in [
      "[-+]{0,2}\\d+[.]\\d+", "\\s{0,3}\\w+\\s+\\d", "\\s{0,3}[0-9]+[A-Z]"
    ]:
      checkpoint pattern
      let x = re(pattern)
      check x.leadChain.wholeRuns == 1
      let t = "1".repeat(500) & ". ;"
      let to = leadChainAt(bytesOf(t), 0, t.len, x.leadChain)
      check to == 500
      check not search(t, x).found
    let ch = re("-{0,2}\\d+[.]").leadChain
    let t = "--123;"
    check leadChainAt(bytesOf(t), 0, t.len, ch) == 5 # past the digits' run too
    check leadChainAt(bytesOf(t), 2, t.len, ch) == 5

  test "a far refusal counts for the region it leaves":
    let code = "f(x) + foo(y); ".repeat(40)
    for (pattern, lead) in [
      ("[a-z]{5,9}\\S+\\(", code),
      ("\\w{8,}\\S*\\(", code),
      ("[a-z]{8,40}\\S*\\(", code),
      ("[^ ]{6,}\\h*=", "a = b; ".repeat(80)),
    ]:
      checkpoint pattern
      let ctx = newMatchContext()
      let t = lead & "a".repeat(5_000) & "; go"
      check not ctxFrom(ctx, t, re(pattern), 0)[0]
      check ctx.stepsUsed < 1_000

  test "an off minimum's read leaves the rest of the chain on":
    for (pattern, word) in [
      ("\\w{4,5000}\\s+\\d", "in дело at ещё "),
      ("\\w{4,4000}\\s+\\d", "in дело at ещё "),
      ("\\S{4,10000}\\s+\\d", "in дело at ещё "),
    ]:
      checkpoint pattern
      let x = re(pattern)
      let lead = word.repeat(5)
      let ctx = newMatchContext()
      check not ctxFrom(ctx, lead, x, 0)[0]
      check ctx.leadChainWaste < 0
      let run = lead & "a".repeat(20_000) & ". "
      let m = search(run & "abcd 1", x)
      check m.found and m.boundaries[0] == Span(a: run.len, b: run.len + 6)

  test "a whole first run agrees with entering the matcher at every start":
    var r = initRand(20261221)
    const
      firsts = ["[a-c]", "[a-cé]", "\\w", "[^1 ]", "\\S", "\\d", "[ab]", "\\s", "\\h"]
      counts =
        ["{2}", "{3}", "{0,2}", "{1,3}", "{2,4}", "{4}", "{4,6}", "{1,3}?", "{2,3}+"]
      nexts =
        ["1", "\\d+", " ", "-", "\\s{1,2}", "-?1", " ?-", "1{2}", "[^a-c]", "(1|-)"]
      ends = ["", "", "\\b", "a", "$", "[a-c]{2}", "\\1", "(?=a)"]
      before = [
        "", "", "", "\\b", "(?<=a)", "(?<!a)", "\\G", "x?", "-?", "-{0,2}", "-*",
        "-? ?", "[-é]?",
      ]
      atoms =
        ["a", "b", "c", "a", "b", "1", "1", " ", "-", "é", "日", "\xC3", "\xE3", "\n"]
    var tested, found = 0
    for round in 0 ..< 3000:
      let p =
        r.sample(before) & "(" & r.sample(firsts) & r.sample(counts) & ")" &
        r.sample(nexts) & r.sample(ends)
      var flags: RegexFlags = {rfCaptureGroup}
      for (f, odds) in {rfIgnoreCase: 3, rfLineMode: 3, rfFindLongest: 7, rfCrlf: 7}:
        if r.rand(odds) == 0:
          flags.incl f
      if rfLineMode notin flags:
        flags.excl rfCrlf
      let fast = re(p, flags)
      if fast.leadChain == nil or fast.leadChain.wholeRuns == 0:
        continue
      inc tested
      var slow = fast
      slow.leadChain = nil
      let ctx = newMatchContext()
      for _ in 0 ..< 8:
        var s = ""
        for _ in 0 .. r.rand(30):
          s.add r.sample(atoms)
        checkpoint p & " " & $flags & " " & s.escape
        for start in 0 .. s.len:
          let want = firstFrom(s, slow, start)
          check firstFrom(s, fast, start) == want
          if want[0]:
            inc found
            let cand = nextCandidateIntoCtx(ctx, s, fast, start)
            check cand >= 0 and cand <= want[1].a
        check spansOf(ctx, s, fast) == spansOf(ctx, s, slow)
    check tested > 500
    check found > 5000

  test "agree with entering the matcher at every start":
    var r = initRand(20261220)
    const
      sets = [
        "[a-z]", "[0-9a-f]", "\\w", "\\d", "[A-Z]", "[a-zé]", "[^ ]", "\\S",
        "[[:alpha:]]", "\\h", "\\s", "[\\s\\d]", "\\p{L}", ".", "[a-j]", "[ß-ü]", "k",
        "[-]", "[-_]",
      ]
      counts = ["{4,}", "{4}", "{5,}", "{5,9}", "{6,6}", "{8,}", "{4,}?", "{12,}"]
      before =
        ["", "", "", "\\b", "(?<=a)", "^", "(?<!a)", "(?=\\w)", "\\K", "\\G", "x?"]
      after = ["", "", "\\b", "\\d", "[0-9]+", " ", "-\\w+", "$", "(?!1)", "\\1", "|b1"]
    var tested, soles, found = 0
    for round in 0 ..< 3000:
      let body = r.sample(sets) & r.sample(counts)
      let p =
        if r.rand(3) == 0:
          body
        else:
          r.sample(before) & (if r.rand(1) == 0: "(" & body & ")"
          else: body) & r.sample(after)
      var flags: RegexFlags = {rfCaptureGroup}
      for (f, odds) in {
        rfIgnoreCase: 3, rfLineMode: 3, rfFindLongest: 7, rfAsciiPosix: 2, rfCrlf: 7
      }:
        if r.rand(odds) == 0:
          flags.incl f
      var fast: Regex
      try:
        fast = re(p, flags)
      except RegexError:
        continue
      if fast.leadChain == nil or fast.leadChain.minRun == nil:
        continue
      inc tested
      if fast.soleScan != nil and fast.soleScan.minRun != nil:
        inc soles
      var slow = fast
      slow.leadChain = nil
      slow.setSoleScan(nil)
      let ctx = newMatchContext()
      for _ in 0 ..< 8:
        let s = r.subject(r.rand(70))
        checkpoint p & " " & $flags & " " & s.escape
        for start in 0 .. s.len:
          let want = firstFrom(s, slow, start)
          check firstFrom(s, fast, start) == want
          if fast.leadChain.len > 1 and start < s.len and (
            start == 0 or uint8(s[start]) < 0x80'u8 and uint8(s[start - 1]) < 0x80'u8
          ):
            # The read left where the minimum's is off refuses no match.
            let to = leadChainPlain(bytesOf(s), start, s.len, s.len, fast.leadChain)
            if to >= 0 and want[0] and rfFindLongest notin flags and "\\K" notin p:
              check want[1].a >= to
          if want[0]:
            inc found
            # A candidate scan may stop short of the match, not past it.
            let cand = nextCandidateIntoCtx(ctx, s, fast, start)
            check cand >= 0 and cand <= want[1].a
        check spansOf(ctx, s, fast) == spansOf(ctx, s, slow)
    check tested > 500
    check soles > 50
    check found > 5000

suite "a lead chain that reads the whole match":
  # Where the chain is the whole pattern ([chainWholeSteps]), a read that
  # ends on an ASCII byte is the match, answered without the matcher.  The
  # same ``Regex`` with the chain but not ``wholeSteps`` enters the matcher
  # there, so its answers, its steps and where a step limit raises are the
  # reference.
  proc withoutWhole(r: Regex): Regex =
    result = r
    let ch = LeadChain()
    ch[] = r.leadChain[]
    ch.wholeSteps = 0
    result.leadChain = ch

  proc wholeSteps(pattern: string, flags: RegexFlags = {}): int =
    let ch = re(pattern, flags).leadChain
    if ch == nil: -1 else: ch.wholeSteps

  proc attempt(
      ctx: MatchContext, s: string, r: Regex, start, limit: int
  ): (bool, Span, int, bool) =
    # The prefilter's off switch starts fresh: an answered position pays off
    # where the matcher's match does not, so across searches the two
    # contexts' switches part, and a refused position charges no steps.
    # Within one search they keep step, as the answer ends it.
    ctx.leadLeafTried = 0
    ctx.leadLeafSkips = 0
    ctx.leadLeafSpared = 0
    ctx.leadLeafOff = false
    var m: Match
    try:
      let found = searchIntoCtx(ctx, s, r, m, start, stepLimit = limit)
      (found, (if found: m.matchSpan else: Span()), ctx.stepsUsed, false)
    except RegexLimitError:
      (false, Span(), ctx.stepsUsed, true)

  proc agree(s: string, fast: Regex): bool =
    let slow = withoutWhole(fast)
    # A context each: the leading-leaf prefilter's off switch lives in it.
    let (ca, cb) = (newMatchContext(), newMatchContext())
    result = true
    for limit in [DefaultStepLimit, 0, 1, 2, 3, 4, 5, 7, 9, 13, 21]:
      for start in 0 .. s.len:
        let a = attempt(ca, s, fast, start, limit)
        let b = attempt(cb, s, slow, start, limit)
        if a != b:
          checkpoint s.escape & " from " & $start & " limit " & $limit & ": " & $a &
            " vs " & $b
          result = false

  test "which patterns the chain answers whole":
    check wholeSteps("\\w++\\s") == 3 # one for the sequence, two for the repeat
    check wholeSteps("\\w+\\s") == 3
    check wholeSteps("[a-z]+[0-9]+[a-z]+") == 7
    check wholeSteps("[A-Za-z_][A-Za-z0-9_]*\\s*=") == 5
    check wholeSteps("[a-z]*[0-9]") == 3
    check wholeSteps("x[0-9]+y") == 3
    check wholeSteps("[0-9]+[a-z]+", {rfAsciiWord}) == 5
    check wholeSteps("[a-z]+\\d{2,}") == 5 # unbounded, whatever its least
    # Bounded, lazy, a string, an anchor, a group, folding: the machine's.
    check wholeSteps("x\\d{2,4}y") == 0
    check wholeSteps("[a-z]+?\\d") == 0
    check wholeSteps("[a-z]+\\d+(?:ab)") == 0
    check wholeSteps("\\b[a-z]+\\d") == 0 # zero-width items add no element
    check wholeSteps("([a-z]+)\\d") == 0
    check wholeSteps("(?i)[a-z]+\\d") == 0
    check wholeSteps("[a-z]+\\d", {rfIgnoreCase}) == 0
    check wholeSteps("[a-z]+\\d", {rfFindLongest}) == 0
    check wholeSteps("[a-z]+[0-9]+\\s*") == 0 # a last part that may be empty: dropped
    check wholeSteps("\\p{L}+\\d") == -1 # no chain: \\p{L} decides no byte set

  test "the answer, the steps and the raise agree with the matcher's":
    const
      patterns = [
        "\\w++\\s", "\\w+\\s", "[a-z]+[0-9]+[a-z]+", "[A-Za-z_][A-Za-z0-9_]*\\s*=",
        "[a-z]*[0-9]", "x[0-9]+y", "[a-z]+[0-9]", "\\d+\\.\\d+", "\\s+[a-z]+",
      ]
      subjects = [
        "", "abc def\nghi ", "ab1c xy23z 9", "foo = 1; bar_2=x", "x123y x1 xy x9y",
        "1.5 22.75 .5 3.", "abc\xC3\xA9 d", "ab1\xC3\xA9", "\xC3\xA9t\xC3\xA9 x", "abc",
        "a b c d e f g h i j k l m n o p", "   \t x  y\n",
      ]
    for p in patterns:
      let fast = re(p)
      check fast.leadChain != nil and fast.leadChain.wholeSteps > 0
      for s in subjects:
        if not agree(s, fast):
          checkpoint p
          fail()

  test "a long subject: the budget per byte and a lagging limit":
    # Many matches in one search raise the limit by the bytes passed, so the
    # answer is taken under a lagging limit too.
    var s = ""
    for i in 0 ..< 400:
      s.add "word" & $(i mod 10) & " x "
    for p in ["\\w++\\s", "[a-z]+[0-9]+\\s"]:
      let fast = re(p)
      let slow = withoutWhole(fast)
      let (ca, cb) = (newMatchContext(), newMatchContext())
      for limit in [DefaultStepLimit, 3, 8, 50]:
        var start = 0
        while start <= s.len:
          let a = attempt(ca, s, fast, start, limit)
          let b = attempt(cb, s, slow, start, limit)
          check a == b
          if not a[0] or a[3]:
            break
          start = a[1].b

  test "back-to-back matches keep the answers on":
    # An answered position pays off as a refused one does: counted as
    # wasted, the prefilter's off switch, which outlives a search, would stop
    # the answers after ``LeadLeafTrial`` searches that each match at once.
    var s = ""
    for i in 0 ..< 2000:
      s.add "word" & $(i mod 10) & " "
    for p in ["\\w++\\s", "[a-z]+[0-9]+\\s"]:
      let r = re(p)
      let ctx = newMatchContext()
      var m: Match
      var start = 0
      var n = 0
      while searchIntoCtx(ctx, s, r, m, start, sameSubject = true):
        if ctx.leadLeafOff:
          checkpoint p & " off after " & $n & " matches"
          fail()
          break
        inc n
        start = m.matchSpan.b
      check n == 2000

  test "random sequences agree with the matcher":
    var r = initRand(20261208)
    const
      atoms = [
        "[a-z]", "[0-9]", "\\d", "\\w", "\\s", "[ \\t]", "=", "x", "-", "[^a-z]", "\\h",
        "[[:alpha:]]", "\\W", ".", "[^ \\n]",
      ]
      quants = ["", "", "+", "+", "*", "++", "*+", "{2,}"]
      pieces = [
        "a", "bc", "k", "K", "s", "1", "23", " ", "\t", "=", "-", "x", "_", "\n", "é",
        "\xC5\xBF", "\xE2\x84\xAA", "\xC2\xA0", "\xE0", "\xF0", "\x80", "\r\n",
      ]
    var tested = 0
    for round in 0 ..< 3000:
      var p = ""
      for _ in 0 .. 1 + r.rand(3):
        p.add r.sample(atoms)
        p.add r.sample(quants)
      var flags: RegexFlags
      if r.rand(3) == 0:
        flags.incl rfLineMode
      if r.rand(5) == 0:
        flags.incl rfAsciiWord
      if r.rand(5) == 0:
        flags.incl rfMultiLine
      var fast: Regex
      try:
        fast = re(p, flags)
      except RegexError:
        continue
      if fast.leadChain == nil or fast.leadChain.wholeSteps == 0:
        continue
      inc tested
      for _ in 0 ..< 4:
        var s = ""
        let size = r.rand(30)
        while s.len < size:
          s.add r.sample(pieces)
        if not agree(s, fast):
          checkpoint p & " " & $flags
          fail()
    check tested > 300

suite "a required byte under (?i)":
  # A literal no other character folds to is still compared byte for byte
  # under (?i), so it is a required byte with a region and a chain before it
  # (notes/GREP_WORKLOAD.md §3.24); the same ``Regex`` without the byte is
  # the reference.
  proc withoutByte(r: Regex): Regex =
    result = r
    result.requiredByte = RequiredByteInfo(valid: false)
    result.regionChain = nil

  test "CaselessAscii is the ASCII no other character stands for":
    for c in 0 .. 127:
      check (uint8(c) in CaselessAscii) == (FoldedLeadBytes[c] == {uint8(c)})

  test "which patterns take a byte and a region":
    for pattern in ["(?i)[a-z_]\\(", "(?i:[a-z_])\\(", "(?i)\\w+\\s*="]:
      let r = re(pattern)
      check r.requiredByte.valid
      check r.requiredByte.regionOk
    # A region that reads no leaf under folding is never dropped, prefix or
    # not, and a fold after the byte is not read.
    for pattern in [
      "[tT][oO][dD][oO]:",
      "[ab]\\s+x?=",
      "[jq]ux\\w*=",
      "[kq]u\\w*\\(",
      "[tT][oO][dD][oO]:(?i:z)",
      "[tT][oO][dD][oO]:(?i:\\w)",
      # (?I) alone folds nothing ([regionFolds]).
      "(?I)[tT][oO][dD][oO]:",
      "(?I)[ab]\\s+x?=",
      "(?I)[jq]ux\\w*=",
    ]:
      let r = re(pattern)
      check r.requiredByte.regionOk
      check r.regionChain != nil
    # One that does is dropped only where the scan reads a prefix (the block
    # scan with runs) rarer than the byte.  On every build:
    for pattern in [
      "(?i)foo\\(", "(?i)import ", "(?i)todo:", "[tT][oO][dD][oO](?i::)",
      "[ab](?i:\\s+)x?=", "[jq]ux(?i:[a-z])*=",
    ]:
      let r = re(pattern)
      check r.requiredByte.valid
      check r.requiredByte.regionOk == withRegion(r).requiredByte.regionOk or
        r.prefixScan != nil and r.leadScan.runs > 0
      if not r.requiredByte.regionOk:
        check r.regionChain == nil
    when BlockScan:
      # [matchPrefix] builds no prefix without the block scan.  The shapes
      # below are the ones it builds where buckets are on.
      if shuffleWidth() > 0:
        # Under a prefix scan the region is dropped, the byte kept.
        for pattern in ["(?i)foo\\(", "(?i)import ", "[tT][oO][dD][oO](?i::)"]:
          let r = re(pattern)
          check r.prefixScan != nil
          check not r.requiredByte.regionOk
          check withRegion(r).requiredByte.regionOk
        # A prefix no rarer than the byte leaves the region and chain on: a
        # common lead set and a space.
        let common = re("[ab](?i:\\s+)x?=")
        check common.prefixScan != nil
        check common.leadScan.runs > 0
        check common.requiredByte.regionOk
        check common.regionChain != nil
        # A prefix the scan does not read (a rare pair, no buckets:
        # [findEither] runs) leaves the region on.
        let unread = re("[jq]ux(?i:[a-z])*=")
        check unread.prefixScan != nil
        check unread.leadScan.runs == 0
        check unread.requiredByte.regionOk
    else:
      check re("(?i)foo\\(").prefixScan == nil
    # (?I) alone folds nothing: its leaves read as without it.
    check withRegion(re("(?I)[a-z]+=")).requiredByte.regionOk
    for pattern in ["[a-z]+=", "\\w+\\s*=", "x[a-z]=", "[a-z]é=", "é="]:
      let r = withRegion(re("(?I)" & pattern))
      let plain = withRegion(re(pattern))
      check r.requiredByte.regionOk == plain.requiredByte.regionOk
      check r.requiredByte.prefix == plain.requiredByte.prefix
      check (r.regionChain != nil) == (plain.regionChain != nil)
    # A letter, or a string that begins past ASCII, is no byte.
    for pattern in ["(?i)ab", "(?i)ß\\(", "(?i)é=", "(?i)k"]:
      check not re(pattern).requiredByte.valid
    # A leaf that may consume ASCII past its case closure keeps the byte but
    # gives no region.
    for pattern in ["(?i)[a-zß]\\(", "(?i)ß?\\(", "(?i)[[:alpha:]]=", "(?i)\\p{L}="]:
      let r = withRegion(re(pattern))
      check r.requiredByte.valid
      check not r.requiredByte.regionOk
    # The fold equivalents and the overlong forms of the byte.
    let r = re("(?i)[a-z_]+\\(")
    check search("\xC5\xBF(", r).matchSpan == Span(a: 0, b: 3)
    check search("x\xE2\x84\xAA(", r).matchSpan == Span(a: 0, b: 5)
    check not search("ab\xC0\xA8", r).found
    check search("ab\xC0\xA8a(", r).matchSpan == Span(a: 4, b: 6)
    check search("\xC3\x9F(", re("(?i)ss\\(")).matchSpan == Span(a: 0, b: 3)

  test "agree with the search without the byte":
    var r = initRand(20261203)
    # Each with a piece it matches, mixed in with the rest so that real
    # matches stand next to the fold characters.
    const patterns = [
      ("(?i)[a-z_]\\(", "a("),
      ("(?i)[a-z_]+\\(", "a("),
      ("(?i)\\w+\\s*=", "a ="),
      ("(?i)foo\\(", "foo("),
      ("(?i)ss\\(", "ss("),
      ("(?i)(\\w+\\s+){2}k\\(", "a b k("),
      ("(?i:[a-z]+)_s", "a_s"),
      ("(?iI)[a-z]+k=", "ak="),
      ("(?i)[ab]\\s+x?=", "b ="),
      ("(?i)[^a]+=", "x="),
      ("(?i)\\bst=", " st="),
      ("(?i)[sk]{2}\\(", "sk("),
      ("(?i)x(?-i:[a-z]+)=", "xa="),
      ("(?I)[a-z]+=", "a="),
      ("(?I)x[a-z]=", "xa="),
      ("(?i)import ", "import "),
      ("(?i)todo:", "todo:"),
      ("[tT][oO][dD][oO](?i::)", "todo:"),
      ("[ab](?i:\\s+)x?=", "b ="),
      ("[tT][oO][dD][oO]:(?i:z)", "todo:z"),
    ]
    for (pattern, hit) in patterns:
      for flags in [{}, {rfLineMode}]:
        # As ``re`` builds it, its region perhaps dropped, and with the region
        # the byte allows.
        let built = re(pattern, flags)
        let fast = withRegion(built)
        check fast.requiredByte.regionOk
        let slow = withoutByte(fast)
        var hits = 0
        for round in 0 ..< 200:
          var s = ""
          let size = r.rand(60)
          while s.len < size:
            s.add sample(
              r,
              [
                hit, "a", "fo", "S", "k", "K", "ss", " ", "\t", "=", "(", "_", "\n",
                "x", "o", "t", "O", "oo", "todo", ":", "z", "\xC5\xBFt", "\xC5\xBF",
                "\xE2\x84\xAA", "\xC3\x9F", "\xEF\xAC\x86", "\xC0\xA8", "\xC1\xA1",
                "\xE0", "\xF0", "\x80",
              ],
            )
          for start in 0 .. s.len:
            let want = firstFrom(s, slow, start)
            check firstFrom(s, fast, start) == want
            check firstFrom(s, built, start) == want
            if want[0]:
              inc hits
        check hits > 0

suite "a class past ASCII":
  # A class leads with its members' lead bytes and those of their overlong
  # forms, which the decode reads as the same characters, and not with every
  # lead byte (notes/GREP_WORKLOAD.md §3.18).
  const
    Overlong = {0xE0'u8, 0xF0}
    patterns = [
      "[α-ω]+", "[αβγ]", "[а-я]+x", "[à-ÿ]+", "[😀-🙏]",
      "[\\x{800}-\\x{FFFF}]", "[[α-ω]x]", "[α-ω&&[^ο]]", "[a-zé]+", "x[α-ω]",
      "[α-ω]|é", "(?:[α-ω]\\s)+", "[ä]", "[\\x{7FF}-\\x{801}]",
      "[\\x{FFFF}-\\x{10000}]", "[\\x{10FFFF}]",
    ]
    pieces = [
      "a", "x", " ", "\n", "α", "ω", "ο", "π", "я", "а", "é", "ÿ", "😀",
      "🙏", "日", "\xE0\x8E\xB1", "\xF0\x80\x8E\xB1", "\xCE1", "\xCF\xC9",
      "\xE0\x0E\xF1", "\xD0\x30", "\xF0\x9F\x98", "\xCE", "\xE0", "\xF0", "\x80",
      "\xFF", "\xC1\xB1", "\xDF\xBF", "\xE0\xA0\x80", "\xEF\xBF\xBF",
      "\xF0\x90\x80\x80", "\xF4\x8F\xBF\xBF", "abcdefghijklmnopqrstuvwxyz0123456789",
    ]

  proc hint(pattern: string): set[uint8] =
    let fc = re(pattern).firstCharInfo
    case fc.kind
    of fcByteSet:
      fc.bytes
    of fcByte:
      {fc.byte}
    else:
      {}

  test "the lead bytes a class's members and their overlong forms begin with":
    check hint("[α-ω]+") == {0xCE'u8, 0xCF} + Overlong
    check hint("[αβγ]") == {0xCE'u8} + Overlong
    check hint("[а-я]+") == {0xD0'u8, 0xD1} + Overlong
    check hint("[à-ÿ]+") == {0xC3'u8} + Overlong
    check hint("[😀-🙏]") == {0xF0'u8} # past U+FFFF: no overlong form
    check hint("[\\x{800}-\\x{FFFF}]") == {0xE0'u8 .. 0xEF'u8, 0xF0}
    check hint("[[α-ω]x]") == {uint8('x'), 0xCE, 0xCF} + Overlong
    check hint("[α-ω&&[^ο]]") == {0xCE'u8, 0xCF} + Overlong
    check hint("[a-zé]") == {uint8('a') .. uint8('z'), 0xC3} + Overlong
    # A range across the ASCII boundary takes stray bytes up to its end, and
    # an atom that is no literal or range every lead byte.
    check hint("[a-ÿ]") >= {0x80'u8 .. 0xFF'u8}
    for pattern in ["[α\\w]", "[\\p{Greek}]", "[α[:alpha:]]", "[α[^x]]"]:
      check hint(pattern) >= ClassLeadBytes
    check re("[α-ω]+", {rfLineMode}).lineLit.set == {0xCE'u8, 0xCF} + Overlong
    # One lead byte is still a set, marked as the rest.
    check re("[😀]").firstCharInfo.kind == fcByteSet
    check re("[😀]|[😁]").firstCharInfo.bytes == {0xF0'u8}

  test "weighed as every lead byte, which a class's script is full of":
    # Marked through an alternation and a look-ahead's narrowing.
    for pattern in ["[α-ω]+", "[😀]", "x|[α-ω]", "(?=[α-ω])\\w"]:
      check re(pattern).firstCharInfo.classLeads
    for pattern in ["[a-z]+", "é", "x|é", "\\w", "[^α-ω]", "[a-ÿ]"]:
      let fc = re(pattern).firstCharInfo
      check fc.kind != fcByteSet or not fc.classLeads
    # The required set is not dropped for the first-byte scan's set, nor
    # replaced by a class's leads: over German text each took a try at every
    # accented letter.
    check re("foo|[äöü]q").requiredLit.set == {uint8('f'), uint8('q')}
    check re("[äöüß]x|yz").requiredLit.set == {uint8('x'), uint8('z')}
    check re("\\w+[äöü]q", {rfLineMode}).lineLit.str == "q"
    # Where it is the only set, the narrowed one is kept.
    check re("\\d[äöü]").requiredLit.set == {0xC3'u8} + Overlong
    # A literal's leads are weighed as they are.
    check re("foo|äq").requiredLit.kind == rlNone

  test "agree with the search that reads no hint":
    var r = initRand(20261203)
    for pattern in patterns:
      for flags in [RegexFlags({}), {rfLineMode}]:
        let fast = re(pattern, flags)
        let slow = byteAtATime(fast)
        var bare = slow
        bare.firstCharInfo = FirstCharInfo(kind: fcNone)
        bare.requiredLit = RequiredLiteral()
        bare.lineLit = RequiredLiteral()
        for _ in 0 ..< 300:
          var s = ""
          for _ in 0 ..< r.rand(30):
            s.add pieces[r.rand(pieces.high)]
          let want = spans(s, bare)
          check spans(s, fast) == want
          check spans(s, slow) == want

suite "a (?i) letter's folds past ASCII and their continuation bytes":
  proc mask(bits: int): set[uint8] =
    for x in 0 .. 255:
      if (x and 0x3F) == bits:
        result.incl uint8(x)

  test "each lead byte's next bytes, by their low six bits":
    # ``K`` is ``\xE2\x84\xAA``, and its overlong form ``\xF0\x82\x84\xAA``;
    # ``k`` has no fold past ASCII besides.
    var leads: set[uint8]
    for f in FoldFollows[int('k')]:
      leads.incl f.lead
      if f.lead == 0xE2:
        check f.next == [mask(0x04), mask(0x2A), {0'u8 .. 0xFF'u8}]
      elif f.lead == 0xF0:
        check f.next == [mask(0x02), mask(0x04), mask(0x2A)]
    check leads == {0xE2'u8, 0xF0}
    # ``ſ`` (``\xC5\xBF``) ends after one: every byte follows.
    for f in FoldFollows[int('s')]:
      if f.lead == 0xC5:
        check f.next[0] == mask(0x3F) and f.next[1] == {0'u8 .. 0xFF'u8}

  when BlockScan:
    test "a word led by k is laid out by buckets":
      if shuffleWidth() > 0:
        for pattern in ["(?i)kind", "(?i)kick", "(?i)key"]:
          let ps = re(pattern).prefixScan
          check ps != nil and ps.shuffle > 0
      var p = MatchPrefix(whole: true, early: true, bits: WaysBit)
      p.addPrefix(re("(?i)kind|key").ast, {rfIgnoreCase})
      check p.alts.len == 2
      check p.foldedAt(0, p.alts[0][0]) == int('k')
      # Where some way's bytes past ASCII lead a character no fold of an
      # ASCII letter is (``℀``, ``\xE2\x84\x80``), every byte follows them
      # at that position, in every way.
      p = MatchPrefix(whole: true, early: true, bits: WaysBit)
      p.addPrefix(re("(?i)(?:k|(?-i:\u2100))ind").ast, {rfIgnoreCase})
      check p.alts.len == 2
      check p.foldedAt(0, p.alts[0][0]) == -1
      check p.foldedAt(0, p.alts[1][0]) == -1
      # The union of ways not kept apart is no one letter's folds: ``k``'s
      # and ``s``'s overlong forms share ``\xF0``.
      var u = MatchPrefix(whole: true, early: true)
      u.addPrefix(re("(?i)k|s").ast, {rfIgnoreCase})
      check u.alts.len == 0 and (u.unfolded and 1) != 0

    test "agree with a byte at a time over the folds and their misspellings":
      const pieces = [
        "kind", "KIND", "ind", "k", "K", "\u212A", "\xE2\x84\xAA", "\xE2\x04\x2A",
        "\xE2\xC4\xEA", "\xE2\x84", "\xF0\x82\x84\xAA", "\xF0\x42\x44\x6A", "\xF0",
        "\u2100", "\u017F", "\xC5\x3F", "\xC5", "elect", "s", "x", " ", "\n", "é",
        "\u0130", "ı", "ﬁ", "ey", "ick", "\xEF\xAC\x81",
      ]
      var rnd = initRand(20261203)
      for pattern in [
        "(?i)kind", "(?i)kick", "(?i)key", "(?i)select", "(?i)k\\w", "(?i)fixme",
        "(?i)(?:k|(?-i:\u2100))ind", "(?i)kind|select|fixme|key",
        "(?i)final|abstract|public|private|protected|static", "(?i)[k\u2100]ind",
      ]:
        for flags in [RegexFlags({}), {rfLineMode}]:
          let fast = re(pattern, flags)
          let slow = byteAtATime(fast)
          for _ in 0 ..< 400:
            var s = ""
            for _ in 0 ..< rnd.rand(40):
              s.add pieces[rnd.rand(pieces.high)]
            check spans(s, fast) == spans(s, slow)
            for start in 0 .. s.len:
              check search(s, fast, start).matchSpan == search(s, slow, start).matchSpan

suite "a (?i) character past ASCII by its fold class":
  # A ``(?i)`` character past ASCII whose case variants are all past ASCII,
  # fold one for one and stand in no multi-character fold leads with every
  # byte the decode reads as one of them, and the prefix reads its
  # continuation bytes by their low six bits (rebar's sherlock-casei-ru).
  const Overlong = {0xE0'u8, 0xF0}

  test "which characters fold plainly":
    for s in ["ш", "Ш", "д", "ᲁ", "é", "Ω", "ω", "日"]:
      check foldsPlainly(s.runeAt(0))
    # An ASCII variant, a fold to several characters, a character of an
    # expansion, ASCII itself.
    for s in ["K", "ſ", "ß", "ẞ", "ι", "Ι", "ͅ", "̈", "ﬁ", "k"]:
      check not foldsPlainly(s.runeAt(0))

  test "the lead bytes of the fold class and its overlong forms":
    check re("(?i)ш").firstCharInfo.bytes == {0xD0'u8, 0xD1} + Overlong
    # ``ᲁ`` (U+1C81) folds as ``д``.
    check re("(?i)д").firstCharInfo.bytes == {0xD0'u8, 0xE1} + Overlong
    check re("(?i)Шерлок|Джон").firstCharInfo.bytes ==
      {0xD0'u8, 0xD1, 0xE1} + Overlong
    # No hint where the fold reaches ASCII or spans characters, nor where
    # ``(?iI)`` keeps the folds to ASCII.
    for pattern in ["(?i)K", "(?i)ß", "(?i)ι"]:
      check re(pattern).firstCharInfo.kind == fcNone
    check re("ш", {rfIgnoreCase, rfIgnoreCaseAscii}).firstCharInfo.kind != fcByteSet

  when BlockScan:
    test "the prefix reads the continuation bytes and goes on after the character":
      var p = MatchPrefix(whole: true, bits: WaysBit)
      p.addPrefix(re("(?i)ш").ast, {rfIgnoreCase})
      check p.len == 2 and p.whole
      # ``ш``, ``Ш``, and the overlong forms of both, which share ``\xF0``'s
      # way, taken once.  The overlong ways end: every byte follows them.
      check p.alts.len == 5
      check p.sets[0] == {0xD0'u8, 0xD1} + Overlong
      check {0x28'u8, 0x68, 0xA8, 0xE8, 0x08, 0x48, 0x88, 0xC8} <= p.sets[1]
      var ended = 0
      for a in p.alts:
        if a[MaxPrefixLen - 1] == AllBytes:
          inc ended
          check a[0] <= Overlong
        else:
          check a[0] <= {0xD0'u8, 0xD1}
      check ended == 3
      # ``е`` after it: one way after each of the two that go on, and a copy
      # of each led by ``е``'s overlong forms, which ends.
      p.addPrefix(re("(?i)е").ast, {rfIgnoreCase})
      check p.len == 4 and not p.whole
      check p.alts.len == 7
      for a in p.alts:
        if a[MaxPrefixLen - 1] != AllBytes:
          check a[2] == {0xD0'u8}
          check a[3] == {0x15'u8, 0x55, 0x95, 0xD5, 0x35, 0x75, 0xB5, 0xF5}
      if shuffleWidth() > 0:
        let ps = re("(?i)Шерлок Холмс").prefixScan
        check ps != nil and ps.shuffle > 0 and ps.len == 4
        # Two two-byte characters, case-sensitive too; not a fourth position
        # that only begins a character, nor one after three ASCII ones.
        check re("Шерлок|Джон").prefixScan.len == 4
        check re("夏洛克·福尔摩斯|约翰华生|阿德勒").prefixScan.len == 3
        check re("abcШ|bcdЖ").prefixScan.len == 3
        check re("(?i)abcш|bcdж").prefixScan.len <= 3
        # ``Ш``'s lead byte third, alone there: its continuation byte fourth.
        check re("abШ|cdЖ").prefixScan.len == 4

    test "a way that ended keeps every byte where ways are dropped":
      # Past [MaxPrefixAlts] ways the union cannot tell an ended way from
      # the rest, so the prefix ends there.
      var p = MatchPrefix(whole: true, bits: WaysBit)
      var pattern = "(?i)(?:"
      for i in 0 ..< 20:
        if i > 0:
          pattern.add '|'
        pattern.add "ш" & $char(ord('a') + i)
      pattern.add ")"
      p.addPrefix(re(pattern).ast, {rfIgnoreCase})
      check not p.whole or p.ways
      # Ways dropped by earlier branches, none ended: a later fold class
      # brings ended ways into the union all the same.
      var digits = "(?i)(?:"
      for i in 0 .. MaxPrefixAlts:
        digits.add align($i, 2, '0') & '|'
      var q = MatchPrefix(whole: true, bits: WaysBit)
      q.addPrefix(re(digits & "ш)").ast, {rfIgnoreCase})
      check not q.whole
      # ``ш`` overlong, then ``5``: the search finds what matchAt does.
      let fast = re(digits & "ш)5")
      var bare = byteAtATime(fast)
      bare.firstCharInfo = FirstCharInfo(kind: fcNone)
      bare.requiredLit = RequiredLiteral()
      bare.lineLit = RequiredLiteral()
      for s in ["\xE0\x81\x885", "xx\xE0\x81\x885", "ш5", "x\xF0\x80\x91\x885"]:
        check search(s, fast).matchSpan == search(s, bare).matchSpan

  when BlockScan:
    test "ways equal after MaxPrefixLen's cut are taken once":
      # After ``xz`` each way keeps two bytes: ``ш``'s and ``Ш``'s own, and
      # their ``\xE0`` forms, but their ``\xF0`` forms share both bytes' sets.
      var p = MatchPrefix(whole: true, bits: WaysBit)
      p.addPrefix(re("(?i)xzш").ast, {rfIgnoreCase})
      check p.len == MaxPrefixLen
      check p.alts.len == 5
      # Three ASCII positions take no fourth ([limit]): ``ш`` adds none.
      var q = MatchPrefix(whole: true, bits: WaysBit)
      q.addPrefix(re("(?i)xzxш").ast, {rfIgnoreCase})
      check q.len == MaxSetPrefixLen and not q.whole

  test "line mode weighs the fold class's lead bytes":
    # The prefix leaves [prefixPicksLines] a set to weigh against it.
    check re("(?i)ш", {rfLineMode}).lineLit.set == {0xD0'u8, 0xD1} + Overlong
    # ``е`` leads with ``\xD0`` alone, lighter than ``ш``'s.
    check re("(?i)шер", {rfLineMode}).lineLit.set == {0xD0'u8} + Overlong
    check re("(?i)Шерлок|Джон|Ирен", {rfLineMode}).lineLit.kind == rlSet
    check re("(?i)ạ", {rfLineMode}).lineLit.set == {0xE1'u8, 0xF0}

  test "a fold class of two lead bytes reads them as a pair":
    let fc = re("(?i)ạb").firstCharInfo
    check fc.kind == fcByteSet and fc.bytes == {0xE1'u8, 0xF0}
    check fc.pairOk and fc.pair == [0xE1'u8, 0xF0]

  test "agree with the search that reads no hint":
    const
      patterns = [
        "(?i)Шерлок Холмс",
        "(?i)шер",
        "(?i)x(?:ш|д)",
        "(?i)д[а-я]",
        "(?i)Шерлок|Джон|Ирен",
        "Шерлок|Джон|Ирен|инспектор",
        "(?i)ω+x",
        "(?i)(?:é|ш)e",
        "(?i)日本",
        "(?i)ạb",
        "(?i)ш",
        # A class of mixed widths (ω is two bytes, Ω U+2126 three; å two,
        # Å U+212B three), one of four-byte characters past MaxPrefixLen,
        # and a prefix cut by it after the lead byte.
        "(?i)ωx",
        "(?i)åx",
        "(?i)\u{10400}x",
        "(?i)\u{10428}",
        "(?i)xzш",
        "(?i)xz(?:ш|д)",
        "(?i)xzxш",
        # The prefix goes on past a fold class.
        "(?i)Шерлок Холмс|Джон Уотсон|Ирен Адлер|инспектор Лестрейд|профессор Мориарти",
        "(?i)шш",
        "(?i)ш{2}",
        "(?i)(?:ш|x)y",
        "(?i)шx",
        "(?i)ш(?:е|ж)",
        "(?i)ш[а-я]",
        "(?i)(?:шер|дж|x)",
        "(?i)ш(?:a|b|c|d|e|f|g|h|i|j|k|l|m|n|o|p|q|r|s|t|u|v|w|y|z)",
        "(?i)(?:ш|ᲁ)е",
        "(?i)дω",
        # A longer branch's bytes past the join.
        "(?i)(?:шx(?m:.)|ж)е",
        "(?i)(?:ш[\\s\\S]{2}|ж)ел",
      ]
      pieces = [
        "ш", "Ш", "е", "Е", "р", "д", "Д", "ᲁ", "Шерлок", "ШЕРЛОК",
        "Джон", "Ирен", "инспектор", "x", "e", " ", "\n", "é", "É",
        "ω", "Ω", "日", "本", "\xD0(", "\xD1\x08", "\xD0\xE8", "\xE0\x90\xA8",
        "\xE0\x10\x28", "\xE0\x91\x88", "\xF0\x80\x90\xA8", "\xF0\xC0\x11\xC8",
        "\xE1\xB2\x81", "\xE1\x32\x41", "ạ", "Ạ", "b", "\xF0\x81\xBA\xA1", "\xD0",
        "\xE0", "\xF0", "\x80", "\xC3\x29", "\u2126", "\u212B", "å", "Å", "\u{10400}",
        "\u{10428}", "xz", "\xE0\x8F\x89", "\xE0\x83\xA5", "\xF0\x80\x8F\x89",
        "\xF8\x90\x90\x80", "\xF0\x90\x50\xA8", "\xF0\x90\x90", "\xE0\x90\xB5",
        "\xF0\x80\x90\x95", "\xD0\x35", "\xD0\xF6", "ж", "Ж", "шш", "ШШ", "y",
        "Y", "a", "z", "шел", "жел", "шxЖе",
      ]
    # The pieces after ``\xF0\x90\x90``: ``е`` and ``ж`` overlong and by
    # their continuation bytes' low bits, then the prefix past a fold class.
    var r = initRand(20261211)
    for pattern in patterns:
      for flags in [RegexFlags({}), {rfLineMode}]:
        let fast = re(pattern, flags)
        let slow = byteAtATime(fast)
        var bare = slow
        bare.firstCharInfo = FirstCharInfo(kind: fcNone)
        bare.requiredLit = RequiredLiteral()
        bare.lineLit = RequiredLiteral()
        for _ in 0 ..< 300:
          var s = ""
          for _ in 0 ..< r.rand(30):
            s.add pieces[r.rand(pieces.high)]
          let want = spans(s, bare)
          check spans(s, fast) == want
          check spans(s, slow) == want
          for start in 0 .. s.len:
            check search(s, fast, start).matchSpan == search(s, bare, start).matchSpan

suite "a lead byte past ASCII looked for by memchr before the buckets":
  test "which patterns take it":
    when ShuffleScan:
      if shuffleWidth() != 0:
        let ps = re("Шерлок|Джон").prefixScan
        check ps != nil and ps.shuffle != 0
        check ps.leadSkip and ps.lead == 0xD0'u8
        check re("é[a-z]|ü[a-z]").prefixScan.lead == 0xC3'u8
    # A fold class begins with a set of bytes, not one.
    let fold = re("(?i)Шерлок Холмс").prefixScan
    check fold == nil or not fold.leadSkip
    # An ASCII lead byte keeps the buckets alone.
    let ascii = re("(?i):todo").prefixScan
    check ascii == nil or not ascii.leadSkip

  test "agree with the search that reads no hint, past a window":
    const
      patterns = [
        "Шерлок|Джон", "é[a-z]|ü[a-z]", "über|ändern",
        "Шерлок Холмс|Джон Уотсон",
      ]
      pieces = [
        "Шерлок", "Джон", "Холмс", "éa", "üb", "über", "ändern",
        "д", "\xD0", "\xC3", "é",
      ]
    var r = initRand(20261211)
    for pattern in patterns:
      let fast = re(pattern)
      when ShuffleScan:
        if shuffleWidth() != 0:
          check fast.prefixScan != nil and fast.prefixScan.leadSkip
      var bare = byteAtATime(fast)
      bare.firstCharInfo = FirstCharInfo(kind: fcNone)
      bare.requiredLit = RequiredLiteral()
      for round in 0 ..< 40:
        # Filler without the lead byte, pieces sparse or dense, some at the
        # window's edges from the previous lead byte.
        var s = ""
        let dense = round mod 2 == 1
        for _ in 0 ..< r.rand(1 .. 6):
          let gap =
            if dense:
              r.rand(8)
            else:
              [LeadWindow - 1, LeadWindow, LeadWindow + 1, r.rand(3 * LeadWindow)][
                r.rand(3)
              ]
          s.add repeat('x', gap)
          s.add pieces[r.rand(pieces.high)]
        let want = spans(s, bare)
        check spans(s, fast) == want
        for start in [0, 1, s.len div 2, max(0, s.len - 7)]:
          check search(s, fast, start).matchSpan == search(s, bare, start).matchSpan

suite "a required run outside line mode":
  # rebar's ``09-aws-keys/full``, translated as its runner has it.
  const awsFull =
    """(('|")((?:ASIA|AKIA|AROA|AIDA)([A-Z0-7]{16}))('|").*?(\n\A.*?){0,4}(('|")[a-zA-Z0-9+/]{40}('|"))+|('|")[a-zA-Z0-9+/]{40}('|").*?(\n\A.*?){0,3}('|")((?:ASIA|AKIA|AROA|AIDA)([A-Z0-7]{16}))('|"))+"""
  const patterns = [
    awsFull, "('|\")(?:ASIA|AKIA)x|('|\")[a-z]{3}(?:ASIA|AKIA)",
    "(?:\\w+|\\s)(?:qzx|jqk)", "\"\\w*(?:e\\nt|a\\no)", "(?:x|y)(?:é|ü)k",
    "(?:[ab]q|zj)\\d", "(?:(?=qz)\\w+|jj)k", "\"(?:.|\\n)*(?:e\\nt|a\\no)",
  ]
  const pieces = [
    "'", "\"", "ASIA", "AKIA", "AIDA", "A", "AS", "x", "abc", "ASIAABCDEFGHIJKLMNOP",
    "\n", "q", "z", "j", "qzx", "jqk", " ", "a", "b", "c", "d", "é", "ü", "k", "\xC3",
    "\x80", "7", "jj", "ab", "/", "+", "e", "t", "o", "e\nt", "a\no",
  ]

  proc bare(r: Regex): Regex =
    result = byteAtATime(r)
    result.requiredLit = RequiredLiteral()
    result.requiredRun = nil

  test "which patterns take it":
    when BlockScan:
      check re(awsFull, {rfCaptureGroup, rfAsciiPosix, rfIgnoreCaseAscii}).requiredLit.kind ==
        rlRun
      check re("(?:(?=qz)\\w+|jj)k").requiredLit.kind == rlRun
      # ``\n`` stays in its set outside line mode: ``[ae]\n[ot]``.
      let nl = re("\"\\w*(?:e\\nt|a\\no)")
      check nl.requiredLit.kind == rlRun
      check nl.requiredRun.sets[1] == {uint8('\n')}
    # A string, a set, a line mode run, an anchor at the start: none.
    check re("foo|bar").requiredRun == nil
    check re("\\w+qzx").requiredRun == nil
    check re("(?:\\w+|\\s)(?:qzx|jqk)").requiredRun == nil
    check re("(?:(?=qz)\\w+|jj)k", {rfLineMode}).requiredRun == nil
    check re("\\A(?:(?=qz)\\w+|jj)k").requiredRun == nil

  test "agree with the search that reads no hint":
    var rnd = initRand(20261214)
    for pattern in patterns:
      let fast = re(pattern, {rfCaptureGroup})
      let slow = bare(fast)
      for _ in 0 ..< 400:
        var s = ""
        for _ in 0 ..< rnd.rand(0 .. 12):
          s.add pieces[rnd.rand(pieces.high)]
        check spans(s, fast) == spans(s, slow)
        for start in [0, min(1, s.len), s.len div 2]:
          check search(s, fast, start).matchSpan == search(s, slow, start).matchSpan

  test "a buffer reused for each subject is read again":
    # The runner's ``grep`` loop: one string, one context, the bytes changed
    # under the same buffer between searches.
    var rnd = initRand(7)
    for pattern in patterns:
      let fast = re(pattern, {rfCaptureGroup})
      let slow = bare(fast)
      var ctx = newMatchContext()
      var line = newStringOfCap(256)
      for _ in 0 ..< 400:
        var s = ""
        for _ in 0 ..< rnd.rand(0 .. 10):
          s.add pieces[rnd.rand(pieces.high)]
        line.setLen(s.len)
        if s.len > 0:
          copyMem(addr line[0], addr s[0], s.len)
        var got, want: seq[Span]
        var sc = initMatchScanner(line)
        var m: Match
        while scanNext(sc, ctx, line, fast, m):
          got.add m.matchSpan
        want = spans(s, slow)
        check got == want
