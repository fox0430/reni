## ``rfLineMode``: each line of the subject, without its ``\n``, is searched
## as a subject of its own, and the answers come back in the subject's
## offsets.  Every case below states what the line searched alone answers;
## the rule is notes/LINE_MODE.md §1.

import std/[algorithm, importutils, random, sequtils, strutils, unittest]

import reni
import reni/engine {.all.}
import reni/line_mode {.all.}
import reni/byte_scan
from reni/types import LineEndFloor, `==`

proc lm(pattern: string): Regex =
  re(pattern, {rfLineMode})

proc spanOf(m: Match): Span =
  if m.found: m.matchSpan else: UnsetSpan

suite "rfLineMode: a line is a subject of its own":
  test "a stray lead byte before a newline does not hide the next line":
    # Over the whole buffer the lead byte 0xE9 declares three bytes and the
    # character walk steps over the ``\n`` and the ``f``.  Its line ends
    # first, so it is a truncated sequence there, and ``foo`` starts a line.
    let s = "caf\xE9\nfoo"
    check spanOf(search(s, lm("[a-z]oo"))) == 5 .. 8
    check spanOf(search(s, lm("f.o"))) == 5 .. 8
    check spanOf(search(s, lm("foo"))) == 5 .. 8
    check not search(s, lm("caf.")).found
    check spanOf(search("x\xE9\nABC_DEF", lm("[A-Z]{3,}_[A-Z]+"))) == 3 .. 10

  test "no match holds a newline":
    check not search("foo\nbar", lm("o\\sb")).found
    check not search("foo\nbar", lm("(?m)o.b")).found
    check not search("foo\nbar", lm("o\\Ob")).found
    check spanOf(search("ab\ncd", lm("b[^x]*"))) == 1 .. 2
    check spanOf(search("a\nb", lm("[^a]"))) == 2 .. 3
    check spanOf(search("a\n\vb", lm("\\R"))) == 2 .. 3

  test "the string anchors hold at a line's edges":
    let s = "foo\nbar\nfoo bar\n"
    check spanOf(search(s, lm("\\Abar"))) == 4 .. 7
    check spanOf(search(s, lm("bar\\z"))) == 4 .. 7
    check spanOf(search(s, lm("bar\\Z"))) == 4 .. 7
    check spanOf(search("foo\nbar x\nfoo bar", lm("bar\\z"))) == 14 .. 17
    check spanOf(search("ab\nb", lm("\\Ab"))) == 3 .. 4

  test "a look-around stops at a line's edges":
    check spanOf(search("foo\nbar", lm("foo(?!\\s)"))) == 0 .. 3
    check not search("foo\nbar", lm("foo(?=\\s)")).found
    check not search("a\nb", lm("(?<=a)b")).found
    check spanOf(search("x\nab", lm("(?<=a)b"))) == 3 .. 4
    check spanOf(search("a\nb", lm("(?<!\\s)b"))) == 2 .. 3

  test "a CR LF's CR ends its line":
    check spanOf(search("\r\nx", lm("\\X"))) == 0 .. 1
    check spanOf(search("a\r\nx", lm("\\r\\y"))) == 1 .. 2

  test "\\G holds at start, then at the start of each later line":
    check spanOf(search("ab\nbc", lm("\\Gb"), start = 1)) == 1 .. 2
    check spanOf(search("ax\nbc", lm("\\Gb"), start = 1)) == 3 .. 4

  test "an anchor option holds in the line that has the place it denies":
    # ``moNotBeginString`` says the buffer does not begin a string: the line
    # at offset 0 loses its ``\A``, searched in either direction, and every
    # later line keeps it.
    let notString = {moNotBeginString}
    check spanOf(search("ab\nb", lm("\\Ab"), options = notString)) == 3 .. 4
    check spanOf(search("x\nab", lm("\\Aa"), start = 2, options = notString)) == 2 .. 3
    check not searchBackward("b\nab", lm("\\Ab"), options = notString).found
    check spanOf(searchBackward("b\nab", lm("\\Aa"), options = notString)) == 2 .. 3
    check not matchAt("b\nb", lm("\\Ab"), options = notString).found
    check spanOf(matchAt("ab\nb", lm("\\Ab"), pos = 3, options = notString)) == 3 .. 4
    # ``moNotBeginPosition`` says the search did not begin at ``start``: the
    # line holding ``start`` loses its ``\G``.
    check spanOf(search("ab\nb", lm("\\Gb"), start = 1, options = {moNotBeginPosition})) ==
      3 .. 4

  test "a final newline ends the last line rather than beginning one":
    check not search("a\n", lm("^$")).found
    check spanOf(search("a\n\n", lm("^$"))) == 2 .. 2
    check not search("", lm("")).found
    check not search("", lm("^")).found
    check not search("a\n", lm(""), start = 2).found
    check spanOf(search("a", lm("$"), start = 1)) == 1 .. 1

  test "groups move to the subject's offsets, an unset one stays unset":
    let m = search("x\nb", lm("(a)|(b)"))
    check m.found
    check m.boundaries == @[span(2, 3), UnsetSpan, span(2, 3)]
    check m.startChar == 2
    check not m.captured(1)

  test "(?L) takes the longest match of the first line that has one":
    check spanOf(search("b\naab\naaab", lm("(?L)a+|a+b"))) == 2 .. 5

  test "matchAt reads the line holding the position":
    check spanOf(matchAt("a\nb", lm("$"), pos = 1)) == 1 .. 1
    check spanOf(matchAt("a\nb", lm("^b"), pos = 2)) == 2 .. 3
    check not matchAt("a\nb", lm("\\s"), pos = 1).found
    check not matchAt("a\n", lm(""), pos = 2).found
    check not matchAt("ab\nb", lm("(?<=b)b"), pos = 3).found

  test "searchBackward walks the lines back from start":
    check spanOf(searchBackward("ab\nab\nx", lm("a\\w"))) == 3 .. 5
    check spanOf(searchBackward("ab\nab\nx", lm("a\\w"), start = 2)) == 0 .. 2
    check spanOf(searchBackward("ab\n", lm("b$"))) == 1 .. 2
    check not searchBackward("", lm("")).found

  test "a scan steps from line to line":
    proc spans(s: string, r: Regex): seq[Span] =
      for m in findAll(s, r):
        result.add m.matchSpan

    check spans("ab\n\ncd", lm("x*")) == (0 .. 6).toSeq.mapIt(span(it, it))
    # The stray lead byte is matched by nothing and stays in its line, so the
    # empty match after it is the line's end, not a position inside the next
    # line.
    check spans("\xE9\nx", lm("")) == (0 .. 3).toSeq.mapIt(span(it, it))
    check spans("a b\nc d\n", lm("\\w\\s*\\w")) == @[span(0, 3), span(4, 7)]
    check replace("a b\nc d", lm("\\s"), "_") == "a_b\nc_d"
    check split("a b\nc", lm("\\s+")) == @["a", "b\nc"]

  test "a scan keeps its line's memos from match to match":
    # A bounded repeat walks the run it starts in to the run's end, and the
    # region memo spares the walk on the run's later matches.  The memo is
    # keyed on the address of the view, which is the subject's only for the
    # first line: dropped on every other line, a scan of one long line went
    # quadratic, as did one reading to the line's end on every match.
    privateAccess(MatchContext)
    let rx = lm("(?:[a-z][0-9]){1,3}")
    let s = "z\n" & repeat("a1", 30)
    let ctx = newMatchContext()
    var sc = initMatchScanner(s)
    var m: Match
    check scanNext(sc, ctx, s, rx, m)
    check m.matchSpan == 2 .. 8
    check scanNext(sc, ctx, s, rx, m)
    check m.matchSpan == 8 .. 14
    # The second search walked on from the stretch the first one began at
    # the line's start, in the view's offsets; a new walk begins at 6.
    check ctx.seqRegionFrom == 0
    check ctx.seqRegionEnd == 60
    check ctx.lineMemoStart == 2
    check ctx.lineMemoEnd == s.len

  test "the step budget covers the whole call, not each line":
    # Each line alone stays under the limit; 2,000 of them do not, as the
    # same buffer searched without the flag does not.  The capture keeps the
    # two ``a*`` from merging into one (``mergeRepeatInto``).
    let line = repeat('a', 12)
    let pat = "a+(a*)a*(?<!a)"
    discard search(line, re(pat), stepLimit = 20_000)
    expect RegexLimitError:
      discard search(repeat(line & "\n", 2000), lm(pat), stepLimit = 20_000)

suite "rfLineMode: a byte that is not UTF-8 is matched by nothing":
  # Well-formed is RFC 3629's.  Each stretch between malformed bytes is
  # searched as a view of its own, so the matcher never reads one, and no
  # match holds one, as in rg (notes/LINE_MODE.md).
  proc spans(s: string, r: Regex): seq[Span] =
    for m in findAll(s, r):
      result.add m.matchSpan

  test "a stray lead byte does not take the bytes after it":
    # Read the Oniguruma way, 0xE9 declares three bytes and swallows " a".
    check spanOf(search("caf\xE9 alpha", lm("(?i)alpha"))) == 5 .. 10
    check spanOf(search("\xE9xx", lm("(?i)x"))) == 1 .. 2
    check spanOf(search("\xC3 ", lm("\\s"))) == 1 .. 2
    check spanOf(search("caf\xE9 alpha", lm("\\w+$"))) == 5 .. 10
    check not search("bad \xC3 byte", lm("\\b\\w{5}\\b")).found

  test "no character, class or escape matches it":
    check spanOf(search("\xE9a", lm("."))) == 1 .. 2
    check spanOf(search("\xE9a", lm("(?m)."))) == 1 .. 2
    check spanOf(search("\xE9 ", lm("[^a]"))) == 1 .. 2
    check spanOf(search("\xE9 ", lm("\\W"))) == 1 .. 2
    check spanOf(search("\xE9a", lm("\\S"))) == 1 .. 2
    check spanOf(search("\xE9a", lm("\\X"))) == 1 .. 2
    check spanOf(search("\xE9a", lm("\\O"))) == 1 .. 2
    check not search("caf\xE9", lm("caf.")).found

  test "the forms RFC 3629 refuses are malformed, well-formed ones are not":
    check not search("\xE0\x83\xA9", lm("é")).found # overlong
    check spanOf(search("\xC0\xAFa", lm("."))) == 2 .. 3 # overlong
    check spanOf(search("\xED\xA0\x80a", lm("."))) == 3 .. 4 # surrogate
    check spanOf(search("\xF4\x90\x80\x80a", lm("."))) == 4 .. 5 # past U+10FFFF
    check spanOf(search("\xF5a", lm("."))) == 1 .. 2
    check spanOf(search("\x80a", lm("."))) == 1 .. 2
    check spanOf(search("\xE6\x97\nb", lm("."))) == 3 .. 4 # cut by its line
    check spanOf(search("é", lm("."))) == 0 .. 2
    check spanOf(search("\xF0\x9F\x98\x80", lm("."))) == 0 .. 4
    check spanOf(search("\xF4\x8F\xBF\xBF", lm("."))) == 0 .. 4

  test "the scans that find a line read its bytes past ASCII as a walk does":
    # A candidate line is checked for malformed bytes by the scans that find
    # its start and end, and by a DFA where it holds a byte past ASCII; each
    # against a byte at a time, over pieces that put a hit anywhere in a word
    # or a block.
    const pieces = [
      "a", "b", "\n", "\r", "é", "日", "😀", "\xE9", "\xC3", "\x80", "\xBF",
      "\xE0\xA0", "\xE0\x9F\xBF", "\xED\x9F\xBF", "\xED\xA0\x80", "\xF0\x8F",
      "\xF0\x90\x80\x80", "\xF4\x8F\xBF\xBF", "\xF4\x90\x80\x80", "\xF5", "\xC1\xBF",
      "\xC2\x80", "aaaaaaaaaaaaaaa", "\x7F",
    ]
    var r = initRand(20261124)
    for _ in 0 ..< 3000:
      var s = ""
      for _ in 0 ..< r.rand(12):
        s.add pieces[r.rand(pieces.high)]
      for lo in 0 .. s.len:
        for hi in lo .. s.len:
          var high: bool
          let nl = line_mode.lastNewlineIn(s, lo, hi, high)
          var want = -1
          for i in lo ..< hi:
            if s[i] == '\n':
              want = i
          check nl == want
          let ls =
            if nl >= 0:
              nl + 1
            else:
              lo
          check high == s[ls ..< hi].anyIt(it.uint8 >= 0x80'u8)
          check line_mode.wellFormed(s, lo, hi) ==
            (line_mode.nextMalformed(s, lo, hi) >= hi)
        var high: bool
        let le = line_mode.lineEndAt(s, lo, high)
        check le == (let q = s.find('\n', lo); if q < 0: s.len else: q)
        check high == s[lo ..< le].anyIt(it.uint8 >= 0x80'u8)

  test "a stretch found backward is the one the forward walk finds":
    const pieces = [
      "a", "bcdefghijk", "é", "日", "😀", "\xE9", "\xC3", "\x80",
      "\x80\x80\x80\x80", "\xE0\xA0", "\xE0\x9F\xBF", "\xED\xA0\x80", "\xF0\x90\x80",
      "\xF4\x90\x80\x80", "\xFF", "aaaaaaaaaaaaaaaa",
    ]
    var r = initRand(20261125)
    for _ in 0 ..< 3000:
      var s = ""
      for _ in 0 ..< r.rand(12):
        s.add pieces[r.rand(pieces.high)]
      for first in [0, s.len div 2]:
        # A walk may not begin inside a well-formed sequence.
        if first > 0 and line_mode.nextMalformed(s, first, s.len) == first and
            line_mode.prevMalformed(s, 0, first + 1, s.len) != first:
          continue
        for last in [s.len, max(first, s.len - 1)]:
          var cuts: seq[int]
          var i = line_mode.nextMalformed(s, first, last)
          while i < last:
            cuts.add i
            i = line_mode.nextMalformed(s, i + 1, last)
          for p in first .. last:
            var want = first - 1
            for c in cuts:
              if c < p:
                want = c
            check line_mode.prevMalformed(s, first, p, last) == want

  test "\\b reads back over three continuation bytes at most":
    check not search("a\x97\x97\x97b", lm("\\bb")).found
    check spanOf(search("a\x97\x97\x97\x97b", lm("\\bb"))) == 5 .. 6

  test "^, \\A, $, \\z and \\Z hold only at the line's own edges":
    check not search("\xE9a", lm("^a")).found
    check not search("\xE9a", lm("\\Aa")).found
    check not search("a\xE9", lm("a$")).found
    check not search("a\xE9", lm("a\\z")).found
    check not search("a\xE9", lm("a\\Z")).found
    check not search("\xE9", lm("^$")).found
    check spanOf(search("\xE9abc", lm("^"))) == 0 .. 0
    check spanOf(search("abc\xE9", lm("$"))) == 4 .. 4
    check spanOf(search("a\xE9", lm("^a"))) == 0 .. 1
    check spanOf(search("\xE9b", lm("b$"))) == 1 .. 2

  test "\\B does not hold beside it, and \\b reads it as a non-word side":
    check not search("\x97\x97", lm("\\B")).found
    check spanOf(search("\xE9 ", lm("\\B"))) == 2 .. 2
    check spanOf(search(" \xE9", lm("\\B"))) == 0 .. 0
    check spanOf(search("\x97a", lm("\\b"))) == 1 .. 1
    check spanOf(search("\xE9a", lm("\\ba"))) == 1 .. 2
    check spanOf(search("a\xE9", lm("a\\b"))) == 0 .. 1
    check spanOf(search("\xE9a", re("\\<a", {rfLineMode, rfWordBeginEnd}))) == 1 .. 2

  test "empty matches fall on every side of it":
    check spans("\x97\x97", lm("x*")) == @[span(0, 0), span(1, 1), span(2, 2)]
    check spans("a\xE9\nb", lm("")) == (0 .. 4).toSeq.mapIt(span(it, it))
    # A scan steps one byte past a malformed byte, not the three its lead
    # declares, and a well-formed character whole.
    check spans("\xE9ab", lm("x*")) == (0 .. 3).toSeq.mapIt(span(it, it))
    check spans("\xF0ab\r\n", re("x*", {rfLineMode, rfCrlf})) ==
      (0 .. 3).toSeq.mapIt(span(it, it))
    check spans("é\xE9", lm("")) == @[span(0, 0), span(2, 2), span(3, 3)]

  test "a scan goes on across the stretches and the lines":
    check spans("ab\xE9cd\xE9\nef", lm("\\w+")) == @[span(0, 2), span(3, 5), span(7, 9)]
    check spans("caf\xE9 \xE9x", lm("(?i)X")) == @[span(6, 7)]

  test "a scan keeps the stretch it is in from match to match":
    # Walking the stretches from the line's start on every match would cost
    # a long line a pass per match.
    privateAccess(MatchContext)
    let rx = lm("b")
    let s = "a\xE9b b\xE9b"
    let ctx = newMatchContext()
    var sc = initMatchScanner(s)
    var m: Match
    check scanNext(sc, ctx, s, rx, m)
    check m.matchSpan == 2 .. 3
    check ctx.lineMemoStretch == 2
    check scanNext(sc, ctx, s, rx, m)
    check m.matchSpan == 4 .. 5
    check ctx.lineMemoStretch == 2
    check scanNext(sc, ctx, s, rx, m)
    check m.matchSpan == 6 .. 7
    check ctx.lineMemoStretch == 6
    check not scanNext(sc, ctx, s, rx, m)

  test "a scan keeps its stretch's end and the region walked in it":
    privateAccess(MatchContext)
    let rx = lm("(?:[a-c][0-9]){3}")
    let s = "z\xE9" & repeat("a1", 30) & "\xE9b"
    let ctx = newMatchContext()
    var sc = initMatchScanner(s)
    var m: Match
    check scanNext(sc, ctx, s, rx, m)
    check m.matchSpan == 2 .. 8
    check ctx.lineMemoStretch == 2
    check ctx.lineMemoStretchEnd == 62
    check scanNext(sc, ctx, s, rx, m)
    check m.matchSpan == 8 .. 14
    # In the view's offsets; a new walk begins at 6.
    check ctx.seqRegionFrom == 0
    check ctx.seqRegionEnd == 60

  test "a CR put before the line's end between two calls moves the stretch's":
    let rx = re("\\w", {rfLineMode, rfCrlf})
    for (before, after, want) in [
      ("\xE9ab\r\n", "\xE9abc\n", 3 .. 4), ("\xE9abc\n", "\xE9ab\r\n", -1 .. -1)
    ]:
      var s = before
      let ctx = newMatchContext()
      var sc = initMatchScanner(s)
      var m: Match
      check scanNext(sc, ctx, s, rx, m)
      check scanNext(sc, ctx, s, rx, m)
      check m.matchSpan == 2 .. 3
      prepareMutation(s)
      copyMem(addr s[0], unsafeAddr after[0], s.len)
      let found = scanNext(sc, ctx, s, rx, m)
      check found == (want.a >= 0)
      if found:
        check spanOf(m) == want

  test "find-longest takes the longest match of all the line's stretches":
    check spans("ab\xE9abcd", lm("(?L)\\w+")) == @[span(3, 7)]
    check spans("abcd\xE9ab", lm("(?L)\\w+")) == @[span(0, 4), span(5, 7)]
    check spans("ab\xE9cd\xE9e", lm("(?L)\\w+")) == @[
      span(0, 2), span(3, 5), span(6, 7)
    ]
    check spans("a\xE9\nabc", lm("(?L)\\w+")) == @[span(0, 1), span(3, 6)]
    check search("ab\xE9xcd", lm("(?L)(x)?(\\w)\\w+")).boundaries ==
      @[span(3, 6), span(3, 4), span(4, 5)]
    check search("ab\xE9abcd", re("\\w+", {rfLineMode, rfFindLongest})).matchSpan ==
      3 .. 7

  test "a cut at the far end leaves \\b at the line's start as it is":
    for pat in ["(?<=\\bx?)a", "(?<=\\b(?~z))a"]:
      check not search("a", lm(pat)).found
      check not search("a\xE9", lm(pat)).found
      check not search("a\x97b", lm(pat)).found
    # A cut start is not the line's.
    check spanOf(search("\xE9a", lm("(?<=\\bx?)a"))) == 1 .. 2
    check spanOf(search(" a", lm("(?<=\\bx?)a"))) == 1 .. 2

  test "an anchor at a cut reads the word flags in force where it is":
    proc lw(p: string): Regex =
      re(p, {rfLineMode, rfWordBeginEnd})

    let s = "é\x97b"
    check not search(s, lm("\\bb")).found
    for pat in ["(?W)\\bb", "(?W:\\bb)", "(?P:\\bb)", "(?W:\\<b)"]:
      check spanOf(search(s, lw(pat))) == 3 .. 4
    check spanOf(search(s, lm("\\Bb"))) == 3 .. 4
    check not search(s, lm("(?W:\\Bb)")).found
    check not search(s, lw("\\<b")).found
    check spanOf(search(s, re("\\bb", {rfLineMode, rfAsciiWord}))) == 3 .. 4

  test "under an ASCII word flag a malformed byte is a non-word one":
    # rg's (?-u:\b) and (?-u:\B), which read one byte on each side.
    proc lw(p: string): Regex =
      re(p, {rfLineMode, rfWordBeginEnd, rfAsciiWord})

    for s in ["a\x97b", "a\xE9b"]:
      for pat in ["\\bb", "\\<b"]:
        check spanOf(search(s, lw(pat))) == 2 .. 3
      for pat in ["(?W)\\bb", "(?P:\\bb)"]:
        check spanOf(search(s, lm(pat))) == 2 .. 3
      check not search(s, lw("\\Bb")).found
      check spanOf(search(s, lw("a\\b"))) == 0 .. 1
      check not search(s, lw("a\\B")).found
    check not search("a\x97b", lm("\\bb")).found
    check spanOf(search("a\x97-", lw("\\B-"))) == 2 .. 3
    check spanOf(search("a\xE9-", lw("\\B-"))) == 2 .. 3
    check spanOf(search("é\xE9a", lw("é\\B"))) == 0 .. 2
    check not search("é\xE9a", lm("é\\B")).found

  test "groups come back in the subject's offsets":
    let m = search("\xE9ab", lm("(a)(b)"))
    check m.boundaries == @[span(1, 3), span(1, 2), span(2, 3)]

  test "searchBackward and matchAt read the stretch holding the position":
    check spanOf(searchBackward("a\xE9b", lm("[ab]"))) == 2 .. 3
    check spanOf(searchBackward("a\xE9b", lm("^."))) == 0 .. 1
    check spanOf(searchBackward("a\xE9b", lm("[ab]"), start = 1)) == 0 .. 1
    check spanOf(matchAt("a\xE9b", lm("b"), pos = 2)) == 2 .. 3
    check not matchAt("a\xE9b", lm("^b"), pos = 2).found
    check not matchAt("a\xE9b", lm("\\Bb"), pos = 2).found
    check not matchAt("a\xE9b", lm("$"), pos = 1).found
    check spanOf(matchAt("a\xE9", lm("$"), pos = 2)) == 2 .. 2
    check spanOf(matchAt("日\xE9é", lm("\\w"), pos = 4)) == 4 .. 6
    check spanOf(matchAt("日é", lm("\\w"), pos = 3)) == 3 .. 5
    check spanOf(searchBackward("日\xE9é日\nab", lm("[日é]"), start = 8)) == 6 .. 9

  test "a pattern that begins at the line's start is tried there alone":
    for p in ["^", "^a", "\\A", "\\Aa", "(?:^a|^b)", "(^)a?", "^(?=a)", "(?:^a?)+"]:
      checkpoint p
      let r = lm(p)
      for s in [
        "a\xE9a", "\xE9a", "a\xE9a\na\xE9\n\xE9a", "b\xE9a\n\xE9", "\xC3\xA9\xE9a"
      ]:
        checkpoint s.escape
        # Each position's own answer, by ``matchAt``.
        var starts: seq[int]
        for i in 0 .. s.len:
          if s.len > 1 and i == 1 and s.startsWith("\xC3\xA9"):
            continue
          if matchAt(s, r, pos = i).found:
            starts.add i
        check spans(s, r).mapIt(it.a) == starts
        for start in 0 .. s.len:
          if s.startsWith("\xC3\xA9") and start == 1:
            continue
          let ahead = starts.filterIt(it >= start)
          let back = starts.filterIt(it <= start)
          check spanOf(search(s, r, start = start)).a ==
            (if ahead.len > 0: ahead[0] else: UnsetSpan.a)
          check spanOf(searchBackward(s, r, start = start)).a ==
            (if back.len > 0: back[^1] else: UnsetSpan.a)
    # A branch that is not so anchored is tried in every stretch.
    check spans("a\xE9b", lm("^a|b")) == @[span(0, 1), span(2, 3)]
    check spans("\xE9b", lm("(?:^a)?b")) == @[span(1, 2)]
    check spans("\xE9b", lm("(?!^)b")) == @[span(1, 2)]
    check spanOf(searchBackward("a\xE9b", lm("^a|b"))) == 2 .. 3
    check spanOf(search("a\xE9aa", re("^a|^aa", {rfLineMode, rfFindLongest}))) == 0 .. 1

  test "searchBackward reads every stretch at or before start, and no other":
    let ctx = newMatchContext()
    var m: Match
    let s = "a\xE9\xE9b\xE9c"
    for (start, want) in [
      (0, 0 .. 1),
      (1, 0 .. 1),
      (2, 0 .. 1),
      (3, 3 .. 4),
      (4, 3 .. 4),
      (5, 5 .. 6),
      (6, 5 .. 6),
    ]:
      searchBackwardIntoCtx(ctx, s, lm("\\w"), m, start = start)
      check spanOf(m) == want
    check spanOf(searchBackward(s, lm("a"))) == 0 .. 1
    check spanOf(searchBackward(s, lm("$"))) == 6 .. 6
    check not searchBackward(s, lm("$"), start = 5).found

  test "\\y holds on both sides of it, and \\Y on neither":
    for mode in ["", "(?y{w})"]:
      checkpoint mode
      check spans("\xE9", lm(mode & "\\y")) == @[span(0, 0), span(1, 1)]
      check spans("a\xE9b", lm(mode & "\\y")) == (0 .. 3).mapIt(span(it, it))
      check spans("a\xE9b", lm(mode & "\\Y")).len == 0
      check spans("\xE9", lm(mode & "\\Y")).len == 0
    check spans("ab\xE9cd", lm("\\X\\y")) ==
      @[span(0, 1), span(1, 2), span(3, 4), span(4, 5)]
    check spans("ab\xE9cd", lm("(?y{w})\\y\\w+\\y")) == @[span(0, 2), span(3, 5)]

  test "\\G holds only in the stretch the search starts in":
    check not search("\xE9b", lm("\\Gb")).found
    check spanOf(search("x\xE9b", lm("\\Gb"), start = 2)) == 2 .. 3
    check spanOf(search("\xE9\nb", lm("\\Gb"))) == 2 .. 3
    check spanOf(search("a\xE9\xE9\nx\xE9b", lm("\\G(?:x|b)"))) == 4 .. 5
    # Not every way through these begins with it.
    check spanOf(search("a\xE9b", lm("\\Gb|b"))) == 2 .. 3
    check spanOf(search("a\xE9b", lm("(?:\\G|)b"))) == 2 .. 3
    # Find-longest keeps what the one stretch gave.
    check spanOf(search("ab\xE9abc", re("\\Ga(?:|bc?)", {rfLineMode, rfFindLongest}))) ==
      0 .. 2

  test "backward, \\G is the line's end and no cut":
    # As on a clean line.
    for s in ["abXcd", "ab\xE9cd"]:
      for start in 0 .. 4:
        check not searchBackward(s, lm("b\\G"), start = start).found
        check not searchBackward(s, lm("\\G"), start = start).found
    check spanOf(searchBackward("ab\xE9cd", lm("d\\G"))) == 4 .. 5
    check spanOf(searchBackward("ab\xE9cd", lm("\\G"))) == 5 .. 5
    check spanOf(searchBackward("a\xE9", lm("\\G"))) == 2 .. 2
    # Nothing in the last line: on to the line before it.
    check spanOf(searchBackward("ab\nc\xE9d", lm("\\G(?<=b)"))) ==
      spanOf(searchBackward("ab\ncXd", lm("\\G(?<=b)")))

  test "under rfCrlf the CR still ends the line after it":
    check not search("a\xE9\r\n", re("a$", {rfLineMode, rfCrlf})).found
    check spanOf(search("a\xE9\r\n", re("$", {rfLineMode, rfCrlf}))) == 2 .. 2
    check spanOf(search("\xE9a\r\n", re("^a|a$", {rfLineMode, rfCrlf}))) == 1 .. 2

  test "the walk goes straight to the stretch of the next candidate":
    # Stretches that lack what every match holds are skipped; the one a
    # candidate begins, ends or lies inside is not.
    check spans("ab\xE9b\xE9\xE9ab", lm("(?<=a)b")) == @[span(1, 2), span(7, 8)]
    check spans("z\xE9az\xE9z", lm("(?=.*z)a")) == @[span(2, 3)]
    check spans("a\xE9z", lm("(?=.*z)a")).len == 0
    check spans("é\xE9日\xC3é\xC3", lm("é")) == @[span(0, 2), span(7, 9)]
    check spans("\xC3\xE9\xC3é", lm("[éè]")) == @[span(3, 5)]
    check spans("q\xE9q\xE9Q\xE9q", lm("(?i)q")) ==
      @[span(0, 1), span(2, 3), span(4, 5), span(6, 7)]
    check spans("fo\xE9foo\xE9oof\xE9foo", lm("foo")) == @[span(3, 6), span(11, 14)]
    check spans("a\xE9\xE9", lm("b*")) ==
      @[span(0, 0), span(1, 1), span(2, 2), span(3, 3)]
    let longest = re("a+b", {rfLineMode, rfFindLongest})
    check spanOf(search("ab\xE9a\xE9aab\xE9ab", longest)) == 5 .. 8
    check spanOf(search("z\xE9z", lm("z"), start = 1)) == 2 .. 3

  test "a pattern that begins with an end anchor matches in the last stretch alone":
    for p in ["$", "\\z", "\\Z"]:
      check spans("a\xE9b\xE9cd", lm(p)) == @[span(6, 6)]
      check spans("a\xE9", lm(p)) == @[span(2, 2)]
      check spans("a\xE9b\n\xE9c\xE9", lm(p)) == @[span(3, 3), span(7, 7)]
      check spanOf(search("a\xE9b", lm(p), start = 1)) == 3 .. 3
      check spanOf(searchBackward("a\xE9b", lm(p))) == 3 .. 3
      check not searchBackward("a\xE9b", lm(p), start = 1).found
    check not search("a\xE9b", lm("^$")).found
    check not search("a\xE9b", lm("\\G$")).found

  test "the leading-assertion prefilter stays on beside a cut":
    check spans("\xE9a\xE9", lm("\\Ba")).len == 0
    check spans("\xE9 \xE9", lm("\\B ")).len == 0
    check spans("\xE9a\xE9", lm("\\ba")) == @[span(1, 2)]
    check spans("a\x97b", lm("\\Bb")) == @[span(2, 3)]
    check spans("a\x97b", lm("\\bb")).len == 0

suite "rfLineMode: a pattern may not spell a newline":
  test "every spelling of a literal newline is refused":
    for p in [
      "\\n", "a\\nb", "\\x0a", "\\x0A", "\\x{a}", "\\x{61 0a}", "\\012", "\\o{12}",
      "\\cJ", "\\C-j", "\\u000a", "a\nb", "[\\n]", "[\\n\\n]", "[\\n-\\n]", "[[\\n]]",
      "\\Q\n\\E", "(?:a|\\n)", "(?=\\n)", "(?~\\n)",
    ]:
      checkpoint p.escape
      expect RegexError:
        discard lm(p)
      # Without the flag each one compiles.
      discard re(p)

  test "a class or escape with other members is taken, and never meets one":
    for p in ["[\\na]", "[^a]", "\\s", "\\R", "\\p{Cc}", "(?m).", "\\O", "(?x)a\nb"]:
      checkpoint p.escape
      discard lm(p)

  test "the error says where":
    try:
      discard lm("ab\\n")
      fail()
    except RegexError as e:
      check "line mode" in e.msg
      check e.msg.endsWith("at position 2")

proc cr(pattern: string): Regex =
  re(pattern, {rfLineMode, rfCrlf})

proc crSpans(s: string, r: Regex): seq[Span] =
  for m in findAll(s, r):
    result.add m.matchSpan

suite "rfCrlf: a CR that ends a line lies outside it":
  test "the line ends before the CR of a CR LF":
    check spanOf(search("foo\r\n", cr("foo$"))) == 0 .. 3
    check spanOf(search("foo\r\n", cr("foo\\z"))) == 0 .. 3
    check spanOf(search("foo\r\n", cr("foo\\Z"))) == 0 .. 3
    for p in ["a.", "a\\s", "a[^x]", "a\\W", "a\\p{Cc}", "(?m)a.", "a\\R", "a\\X"]:
      checkpoint p.escape
      check not search("a\r\nb", cr(p)).found
    check spanOf(search("a\r\n\r\nb\r\n", cr("^$"))) == 3 .. 3
    check spanOf(search("x\r\nab\r\n", cr("(?<=a)b$"))) == 4 .. 5
    # Without the flag the CR stays in the line.
    check not search("foo\r\n", lm("foo$")).found
    check spanOf(search("a\r\nb", lm("a."))) == 0 .. 2

  test "a final CR with no newline after it lies outside the line too":
    check spanOf(search("x\na\r", cr("a$"))) == 2 .. 3
    check not search("a\r", cr("a.")).found
    check spanOf(search("\r", cr("^$"))) == 0 .. 0

  test "a CR inside a line is an ordinary character":
    check spanOf(search("b\rc\r\n", cr("b.c"))) == 0 .. 3
    check spanOf(search("b\rc\r\n", cr("b\\sc$"))) == 0 .. 3
    check not search("a\rb\r\n", cr("a$")).found
    check not search("a\rb\r\n", cr("^b")).found
    check spanOf(search("a\r\r\n", cr("a\\s$"))) == 0 .. 2

  test "the newline of a CR LF, and the end after a final CR, hold no line":
    let s = "a\r\nb\r"
    # A search from there begins with the next line; there is none after
    # the final CR.
    check spanOf(search(s, cr("$"), start = 2)) == 4 .. 4
    check spanOf(search(s, cr("^"), start = 2)) == 3 .. 3
    check not search(s, cr(""), start = 5).found
    # A backward search begins at the end of the line before.
    check spanOf(searchBackward(s, cr("$"), start = 2)) == 1 .. 1
    check spanOf(searchBackward(s, cr("$"), start = 5)) == 4 .. 4
    check spanOf(searchBackward(s, cr("\\w$"))) == 3 .. 4
    # matchAt finds nothing there, and the line's end before the CR is the
    # end it has.
    check not matchAt(s, cr(""), pos = 2).found
    check not matchAt(s, cr(""), pos = 5).found
    check spanOf(matchAt(s, cr("$"), pos = 1)) == 1 .. 1
    check spanOf(matchAt(s, cr("$"), pos = 4)) == 4 .. 4

  test "a scan steps from a line's end over the CR LF to the next line":
    check crSpans("a\r\n\r\nb\r\nc\r", cr("")) ==
      @[0, 1, 3, 5, 6, 8, 9].mapIt(span(it, it))
    # A lead byte cut short by the CR is the last character of its line, so
    # the step from it stops at the CR, where the line ends.
    check crSpans("\xE9\r\nx", cr("")) == @[0, 1, 3, 4].mapIt(span(it, it))
    check crSpans("a b\r\nc d\r\n", cr("\\w\\s*\\w")) == @[span(0, 3), span(5, 8)]
    check replace("a\r\nb\r\n", cr("$"), ";") == "a;\r\nb;\r\n"
    check split("a b\r\nc", cr("\\s+")) == @["a", "b\r\nc"]

suite "rfCrlf: a pattern may not spell a CR":
  test "every spelling of a literal CR is refused":
    for p in [
      "\\r", "a\\rb", "a\\r?", "\\x0d", "\\x0D", "\\x{d}", "\\x{61 0d}", "\\015",
      "\\o{15}", "\\cM", "\\C-m", "\\u000d", "a\rb", "[\\r]", "[\\r\\r]", "[\\r-\\r]",
      "[[\\r]]", "[\\r\\n]", "[\\n\\r]", "[[\\r][\\n]]", "\\Q\r\\E", "(?:a|\\r)",
      "(?=\\r)", "(?~\\r)",
    ]:
      checkpoint p.escape
      expect RegexError:
        discard cr(p)
      # Under rfLineMode alone each one compiles.
      discard lm(p)

  test "a class or escape with other members is taken":
    for p in [
      "[\\ra]", "[\\r\\na]", "[^a]", "\\s", "\\R", "\\p{Cc}", "(?m).", "\\O", "(?x)a\rb"
    ]:
      checkpoint p.escape
      discard cr(p)

  test "the error names the flag, and a newline keeps its own":
    try:
      discard cr("ab\\r")
      fail()
    except RegexError as e:
      check "rfCrlf" in e.msg
      check e.msg.endsWith("at position 2")
    try:
      discard cr("ab\\n")
      fail()
    except RegexError as e:
      check "line mode" in e.msg

  test "a spelling of both a CR and a newline names the CR":
    for p in ["\\x{d a}", "\\x{a d}", "[\\r\\n]", "[\\n\\r]", "[[\\n][\\r]]"]:
      checkpoint p.escape
      try:
        discard cr(p)
        fail()
      except RegexError as e:
        check "rfCrlf" in e.msg
    for p in ["\\n", "\\x{61 a}", "[\\n]", "[[\\n]]"]:
      checkpoint p.escape
      try:
        discard cr(p)
        fail()
      except RegexError as e:
        check "line mode" in e.msg

  test "rfCrlf without rfLineMode is refused":
    expect RegexError:
      discard re("a", {rfCrlf})

privateAccess(Regex)

proc tailOf(pattern: string, flags: RegexFlags = {}): set[uint8] =
  re(pattern, flags + {rfLineMode}).lineTail

suite "rfLineMode: a line that ends as no match does is not searched":
  const high = {0x80'u8 .. 0xFF'u8}

  test "the bytes a match ends its line with":
    check tailOf("\\t$") == {9'u8}
    check tailOf("foo\\z") == {uint8('o')}
    check tailOf("foo\\Z") == {uint8('o')}
    check tailOf("(?:a|b)(?=.|$)\\b$") == {uint8('a'), uint8('b')}
    check tailOf("[ab]c?$") == {uint8('a'), uint8('b'), uint8('c')}
    check tailOf("(?:ab$)+") == {uint8('b')}
    check tailOf("a(?:b$|c*$)") == {uint8('a'), uint8('b'), uint8('c')}
    check tailOf("日本$") == high
    check tailOf("a(?i)b$") * {0'u8 .. 0x7F'u8} == {uint8('B'), uint8('b')}
    check tailOf("(?i)s$") == {uint8('S'), uint8('s')} + high
    check tailOf("(?i)[0-9]+$") * {0'u8 .. 0x7F'u8} ==
      {uint8('0') .. uint8('9')} + {uint8('S'), uint8('s'), uint8('K'), uint8('k')}
    check tailOf("(?i)[a-c]$") >= {uint8('A') .. uint8('C'), uint8('a') .. uint8('c')}
    check uint8('x') notin tailOf("(?i)[a-c]$")
    check tailOf("(?i)[a-z]+$") >= high
    check tailOf("\\s+$") * {0'u8 .. 0x7F'u8} == {9'u8 .. 13'u8, 32'u8}

  test "none where a match may end elsewhere, be empty, or end with anything":
    for p in [
      "a", "a$|b", "a(?:$|b)", "a(?:b$)?", "a(?:$|\\b)", "$", "\\s*$", "^$", "a$b?",
      "a(?=$)", ".$", "\\R$", "\\X$", "(a)\\1$", "(?<n>a)\\g<n>$", "(?~a)$", "(?i)ß$",
      "(?i)[ß]$", "(?i)[aß]$", "(?i)[^a]$", "(a)?(?(1)b|c)$",
    ]:
      checkpoint p
      check tailOf(p) == {}
    check re("a$").lineTail == {}

  test "no attempt is made in such a line":
    # Each attempt would run into the step limit.
    let r = lm("(a+)+$")
    let s = repeat('a', 40) & "b"
    check not search(s, r).found
    check not searchBackward(s, r).found
    check spanOf(search(s & "\na", r)) == 42 .. 43
    check spanOf(searchBackward("a\n" & s, r)) == 0 .. 1
    # ``matchAt`` makes the one attempt it is asked for.
    expect RegexLimitError:
      discard matchAt(s, r, 0)

  test "only the last stretch of a line is searched":
    let r = lm("(a+)+$")
    let s = "\xE9" & repeat('a', 40) & "b\xE9"
    check spanOf(search(s & "a", r)) == 43 .. 44
    check spanOf(searchBackward(s & "a", r)) == 43 .. 44
    check not searchBackward(s & "a", r, 41).found

  test "the answers are those of a search of every line":
    const
      atoms = [
        "a", "b", "s", "S", "\\s", "\\w", "\\S", "\\d", "[ab]", "[^a]", "[ßs]", "ß",
        "[s]", "[a-z]", "[0-9]", "[[ab]s]", "[a-z&&[^b]]", "(?iI:[as])", "(?I:[as])",
        "é", "日", "ﬆ", "st", "ss", ".", "\\R", "\\X", "\\h", "(?:a|é)",
        "(?:ss|ß|b)", "(a|b)", "(?i:s)", "(?-i:s)", "(?i)", "(?=a)", "(?!b)", "(?<=a)",
        "\\b", "\\B", "\\K", "^", "(?>a+)", "(?:a$|b)", "(?:b$|\\s$)", "(?:$)", "\\xE9",
        "K", "\\1",
      ]
      quants = ["", "", "", "?", "*", "+", "{2}", "+?", "*+", "{0}", "{0,2}", "??"]
      ends =
        ["$", "$", "$", "\\z", "\\Z", "$\\b", "(?:$|b$)", "$(?!a)", "$?", "($)", ""]
      pieces = [
        "a", "b", "s", "S", " ", "\t", "ß", "é", "日", "ﬆ", "ſ", "K", "1", "\r",
        "\n", "\n", "\r\n", "\xE9", "\x80", "\xC3", "ss", "st", "\f",
      ]
    var rng = initRand(20261125)
    var tested, hits = 0
    for _ in 0 ..< 6000:
      var p = ""
      for _ in 0 .. rng.rand(3):
        let atom = rng.sample(atoms)
        p.add atom
        if atom notin ["(?i)", "^", "\\K", "\\b", "\\B"]:
          p.add rng.sample(quants)
      p.add rng.sample(ends)
      if rng.rand(4) == 0:
        p = p & "|" & rng.sample(atoms) & rng.sample(ends)
      var flags = {rfLineMode}
      if rng.rand(2) == 0:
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
      if r.lineTail == {}:
        continue
      inc tested
      var plain = r
      plain.lineTail = {}
      plain.lineTailScan = nil
      for _ in 0 ..< 12:
        var s = ""
        for _ in 0 .. rng.rand(14):
          s.add rng.sample(pieces)
        checkpoint p & " " & $flags & " " & s.escape
        let spans = toSeq(s.findAll(r)).mapIt(it.matchSpan)
        hits += spans.len
        check spans == toSeq(s.findAll(plain)).mapIt(it.matchSpan)
        let at = rng.rand(s.len)
        check spanOf(search(s, r, start = at)) == spanOf(search(s, plain, start = at))
        check spanOf(searchBackward(s, r, at)) == spanOf(searchBackward(s, plain, at))
    check tested > 500
    check hits > 1000

proc floorOf(pattern: string, flags: RegexFlags = {}): LineEndFloor =
  re(pattern, flags + {rfLineMode}).lineEnd

suite "rfLineMode: a match that ends its line starts no further left than it can":
  const space = {9'u8 .. 13'u8, 32'u8}

  proc runFloor(dx: int, ascii: bool, accept: set[uint8]): LineEndFloor =
    LineEndFloor(
      valid: true,
      dx: dx,
      run: true,
      runAscii: ascii,
      stopSet: ({0'u8 .. 0x7F'u8} - accept) + {0x80'u8 .. 0xFF'u8},
    )

  proc shape(f: LineEndFloor): LineEndFloor =
    ## ``f`` without its scan, which ``==`` compares by address; the scan
    ## checked to be the set's.
    if f.run:
      check f.stopScan != nil
      check f.stopScan[] == initByteSetScan(f.stopSet)
    result = f
    result.stopScan = nil

  test "the floor's shape":
    check floorOf(" $") == LineEndFloor(valid: true, dx: 1)
    # ``maxByteLen`` reads any class or type as up to 4 bytes.
    check floorOf("\\s$") == LineEndFloor(valid: true, dx: 4)
    check floorOf("\\bend\\z") == LineEndFloor(valid: true, dx: 3)
    check floorOf("\\s+$").shape == runFloor(0, false, space)
    check floorOf("[ \\t]+$").runAscii
    check not floorOf("\\w+$").runAscii
    check floorOf("\\bend(\\s*)\\b$").shape == runFloor(3, false, space)
    check floorOf("(?:x[ \\t]*?)\\Z").shape == runFloor(1, true, {9'u8, 32'u8})
    check floorOf("a(?:\\s)++$").run

  test "none where a match may end elsewhere or start anywhere":
    for p in [
      "a",
      "a$|b",
      "a(?:$|b)",
      ".*\\s+$",
      "(a)\\1$",
      "(?~a)$",
      "\\X+$",
      "\\R+$",
      "(?:a|\\s)+$",
      "\\s+(?:$|x)",
      "(?:\\s+$)?",
      # The run takes every ASCII byte of a view and goes past ASCII: its
      # walk could only answer 0.
      "=.+$",
      "x[^\\n]+$",
      "(?s)x.+$",
    ]:
      checkpoint p
      check not floorOf(p).valid
    check not re(" $").lineEnd.valid
    # A class under ``(?i)`` may take a character past ASCII by its fold:
    # bounded only.
    check floorOf("(?i)[k]+$") == LineEndFloor()
    check floorOf("(?i)x[k]$").valid
    check not floorOf("(?i)x[k]$").run
    # Short of one ASCII byte, or ASCII only, the run still walks.
    check floorOf("=[^;]+$").run
    check floorOf("=[\\x00-\\x7F]+$").run

  test "a run through U+3000 or NBSP is not cut at its first byte past ASCII":
    let r = lm("x\\s+$")
    check spanOf(search("ax \xE3\x80\x80 ", r)) == 1 .. 7
    check spanOf(search("ax\xC2\xA0", r)) == 1 .. 4
    check spanOf(search("ax\xC2\xA0 \nb", r)) == 1 .. 5
    check not search("ax\xC3\xA9 ", r).found
    let a = re("x\\s+$", {rfLineMode, rfAsciiSpace})
    check not search("ax\xC2\xA0 ", a).found
    check spanOf(search("ax  ", a)) == 1 .. 4
    check spanOf(search("é x \r\n", lm("x\\s+$"))) == 3 .. 6
    check spanOf(search("é x \r\n", re("x\\s+$", {rfLineMode, rfCrlf}))) == 3 .. 5

  test "the answers are those of a search without the floor":
    const
      heads = [
        "", "a", "\\b", "x", "\\w", "[ab]", "é", "日", "(a)", "(?<=a)", "\\K", "^",
        "\\G", "(?i)k", "(?i:s)", "ab?", "\\d{2}", "(?:a|bc)", ".", "\\S", "\\h",
      ]
      tails = [
        "\\s", "[ \\t]", "\\w", "[a-z]", "\\S", ".", "[^a]", "a", "\\d", "\\h",
        "(?i)[k]", "[[:space:]]", "(?:\\s)", "\\p{Zs}", " ",
      ]
      quants = ["+", "*", "+?", "*?", "++", "{2,}", "", "?", "{1,3}"]
      ends = ["$", "$", "\\z", "\\Z", "$\\b", "\\b$", "$(?!a)", "(?<= )$", "($)"]
      pieces = [
        "a", "b", "x", " ", " ", "  ", "\t", "k", "K", "1", "é", "日", "\xC2\xA0",
        "\xE3\x80\x80", "\r", "\n", "\r\n", "\xE9", "\x80", "end", "s", "ſ",
      ]
    var rng = initRand(20261206)
    var tested, hits = 0
    for _ in 0 ..< 5000:
      var p = rng.sample(heads)
      if rng.rand(2) == 0:
        p.add rng.sample(heads)
      p.add rng.sample(tails) & rng.sample(quants) & rng.sample(ends)
      var flags = {rfLineMode}
      if rng.rand(2) == 0:
        flags.incl rfIgnoreCase
      if rng.rand(2) == 0:
        flags.incl rfCrlf
      if rng.rand(5) == 0:
        flags.incl rfFindLongest
      if rng.rand(5) == 0:
        flags.incl rfAsciiSpace
      var r: Regex
      try:
        r = re(p, flags)
      except RegexError:
        continue
      if not r.lineEnd.valid:
        continue
      inc tested
      var plain = r
      plain.lineEnd = LineEndFloor()
      for _ in 0 ..< 12:
        var s = ""
        for _ in 0 .. rng.rand(16):
          s.add rng.sample(pieces)
        checkpoint p & " " & $flags & " " & s.escape
        let got = toSeq(s.findAll(r)).mapIt(it.boundaries)
        hits += got.len
        check got == toSeq(s.findAll(plain)).mapIt(it.boundaries)
        let at = rng.rand(s.len)
        check search(s, r, start = at).boundaries ==
          search(s, plain, start = at).boundaries
        check spanOf(searchBackward(s, r, at)) == spanOf(searchBackward(s, plain, at))
    check tested > 1500
    check hits > 3000

proc withTailScan(r: Regex, on: bool): Regex =
  ## ``r`` searched by the tail-led walk or not, whatever ``re`` picked.
  result = r
  if on:
    let tail = r.lineTail - {uint8('\n')}
    let sc = initByteSetScan(tail)
    if tail == {} or sc.runs == 0 or rfCrlf in r.flags:
      return r
    var sr = new ByteSetScan
    sr[] = sc
    result.lineTailScan = sr
  else:
    result.lineTailScan = nil

proc limitedSearch(s: string, r: Regex, at, limit: int): string =
  try:
    let m = search(s, r, start = at, stepLimit = limit)
    if m.found:
      $m.boundaries
    else:
      "none"
  except RegexLimitError:
    "limit"

suite "rfLineMode: the lines found by how they end":
  test "the walk re picks":
    for p in [" $", "\\s+$", "\\s$", "[ \\t]+$", "\\t$", "\\)\\s*\\{$", "\\w+$"]:
      checkpoint p
      let r = lm(p)
      # Without AVX2 the scan costs twice as much a byte, and ``)``, in 29%
      # of lines against ``{`` ending 9%, no longer wins by the margin.
      let picked = BlockScan and (shuffleWidth() == 32 or p != "\\)\\s*\\{$")
      check (r.lineTailScan != nil) == picked
      if r.lineTailScan != nil:
        check r.lineTailScan[] == initByteSetScan(r.lineTail - {uint8('\n')})
      check re(p, {rfLineMode, rfCrlf}).lineTailScan == nil
      check re(p).lineTailScan == nil
    # A lead more common than the end, or rarer than any byte (a string).
    for p in [";\\s*$", "\\{\\s*$", "\\bend\\s*$", "=[^;]+$", "^\\s*$", "a"]:
      checkpoint p
      check lm(p).lineTailScan == nil

  test "a string the branches share leaves the walk the byte's rate picks":
    # Weighed by ``th``, whose rate is not known, the ends were not read:
    # 20x slower over lines that hold ``th`` and ``)`` but do not end in ``)``.
    let r = lm("(?:the|thy).*\\)$")
    check r.lineLit.str == "th"
    check r.lineByte == int16(')')
    # As for ``\)\s*\{$`` above, the margin needs AVX2.
    check (r.lineTailScan != nil) == (BlockScan and shuffleWidth() == 32)
    check spanOf(search("the ) x\n) the\nthe\n)\nthy a)\n", r)) == 20 .. 26
    check not search("the ) x\n) the\nthe\n)", r).found

  test "a string that looks rare leaves the walk too":
    # Its rate is a guess: led by ``self.``, 20x slower over lines that all
    # hold it and do not end in ``)``.
    for p in [
      "(?:proc is|proc as).*=$", "(?:self\\.a|self\\.b).*\\)$",
      "(?:return a|return b).*\\)$",
    ]:
      checkpoint p
      # ``)`` ends too many lines for the margin without AVX2, ``=`` does not.
      let picked = BlockScan and (shuffleWidth() == 32 or p.endsWith("=$"))
      check (lm(p).lineTailScan != nil) == picked
    let r = withTailScan(lm("(?:proc is|proc as).*=$"), true)
    check r.lineLit.str == "proc "
    check spanOf(search("proc is = x\n= proc as\nproc\n=\nx proc as =\n", r)) == 31 .. 40
    check not search("proc is = x\n= proc as\nproc is\n=", r).found

  test "the scan for an end goes on from the lead found past a line":
    let r = withTailScan(lm("(?:proc is|proc as).*=$"), true)
    # The lead in the next line, many lines on, in the last one, in none.
    for (gap, ending) in [(0, "\n"), (40, "\n"), (40, ""), (0, "")]:
      let s = "x =\n" & repeat("a =\n", gap) & "proc is =" & ending
      let at = 4 + 4 * gap
      check spanOf(search(s, r)) == at .. at + 9
      check spanOf(search("é =\n" & s, r)) == at + 5 .. at + 14
    # The lead's own line does not end in the set, or is the last and does not.
    check spanOf(search("x =\nproc is\ny =\nproc as=\n", r)) == 16 .. 24
    check not search("x =\nb =\nproc is", r).found
    # A lead that is itself the byte the line ends in.
    let t = lm("\\s+$")
    check spanOf(search("a\nb\nc \n", t)) == 5 .. 6

  test "a last line without a newline, empty lines, a start inside a line":
    let r = lm("\\s+$")
    check r.lineTailScan != nil or not BlockScan
    check spanOf(search("a\n\nb \n", r)) == 4 .. 5
    check spanOf(search("a\n\nb  ", r)) == 4 .. 6
    check spanOf(search("a \nb  ", r, start = 2)) == 4 .. 6
    check spanOf(search("a  \nb", r, start = 2)) == 2 .. 3
    check not search("a  \nb", r, start = 3).found
    check not search("\n\n\n", r).found
    check not search("", r).found
    # NBSP and U+3000 end a ``\s`` line past ASCII; a stray byte does not.
    check spanOf(search("ab\nx\xC2\xA0\n", r)) == 4 .. 6
    check spanOf(search("x\xE3\x80\x80", r)) == 1 .. 4
    check not search("x\xA0\nx\xE9", r).found
    # A lead far past a line that ends in the set.
    let t = lm("x\\s$")
    check spanOf(search(repeat("a \n", 40) & "x \n", t)) == 120 .. 122

  test "the answers are those of the lead-led walk":
    const
      heads = [
        "", "a", "x", "\\b", "\\w", "[ab]", "é", "日", "(a)", "(?<=a)", "\\K", "^",
        "\\G", "(?i)k", "(?i:s)", "ab", "\\d{2}", "(?:a|bc)", ".", "\\S", "foo|bar",
        "(?:the|and) ", "a\\w*b", "  ", "\\)", "=", "(a+)+", "(?:foo|fob).*",
      ]
      tails = [
        "\\s", "[ \\t]", "\\w", "[a-z]", "\\S", "[^a]", "a", "\\d", "\\h", "(?i)[k]",
        "\\p{Zs}", " ", "\\{", ";", "(?:a|\\s)",
      ]
      quants = ["+", "*", "+?", "++", "{2,}", "", "?", "{1,3}"]
      ends = ["$", "$", "\\z", "\\Z", "$\\b", "\\b$", "$(?!a)", "(?<= )$", "($)"]
      pieces = [
        "a", "b", "x", " ", " ", "  ", "\t", "k", "K", "1", "é", "日", "\xC2\xA0",
        "\xE3\x80\x80", "\r", "\n", "\n", "\n\n", "\xE9", "\x80", "foo", "the ", "s",
        "{", ";", ")", "=", "aab",
      ]
    var rng = initRand(20261207)
    var tested, hits, limits = 0
    for _ in 0 ..< 5000:
      var p = rng.sample(heads)
      if rng.rand(2) == 0:
        p.add rng.sample(heads)
      p.add rng.sample(tails) & rng.sample(quants) & rng.sample(ends)
      var flags = {rfLineMode}
      if rng.rand(2) == 0:
        flags.incl rfIgnoreCase
      if rng.rand(5) == 0:
        flags.incl rfFindLongest
      if rng.rand(5) == 0:
        flags.incl rfAsciiSpace
      var r0: Regex
      try:
        r0 = re(p, flags)
      except RegexError:
        continue
      let r = withTailScan(r0, true)
      if r.lineTailScan == nil:
        continue
      inc tested
      let plain = withTailScan(r0, false)
      for _ in 0 ..< 12:
        var s = ""
        for _ in 0 .. rng.rand(24):
          s.add rng.sample(pieces)
        checkpoint p & " " & $flags & " " & s.escape
        let got = toSeq(s.findAll(r)).mapIt(it.boundaries)
        hits += got.len
        check got == toSeq(s.findAll(plain)).mapIt(it.boundaries)
        let at = rng.rand(s.len)
        check search(s, r, start = at).boundaries ==
          search(s, plain, start = at).boundaries
        # The limit lands on the same call: the same lines, the same steps.
        let limit = rng.rand(1 .. 40)
        let a = limitedSearch(s, r, at, limit)
        check a == limitedSearch(s, plain, at, limit)
        if a == "limit":
          inc limits
    check tested > 1500
    check hits > 3000
    check limits > 100

suite "rfLineMode: matchAtIntoCtx under sameSubject":
  proc fullSpans(m: Match): seq[Span] =
    if m.found:
      m.boundaries
    else:
      @[]

  test "a walk on one context answers as a fresh context does":
    var rng = initRand(20261126)
    let pieces = [
      "a", "b", "_", " ", "\n", "\r\n", "\r", "日", "é", "\xE9", "\xC3", "\x80",
      "\xF0\x9F", "foo", "ß",
    ]
    let patterns = [
      "\\w+", "\\w", "^\\w", "\\b\\w+\\b", "(?<=a)b", "$", "\\s*", "b|$", "(a)|(\\W)",
      "\\Bé", "(?=\\w\\w)", "",
    ]
    var regexes: seq[Regex]
    for p in patterns:
      regexes.add re(p, {rfLineMode})
      regexes.add re(p, {rfLineMode, rfCrlf})
    var tested, hits = 0
    for round in 0 ..< 300:
      var s = ""
      for _ in 0 ..< rng.rand(1 .. 30):
        s.add pieces[rng.rand(pieces.high)]
      var order = toSeq(0 .. s.len)
      case round mod 3
      of 0:
        discard
      of 1:
        order.reverse()
      else:
        rng.shuffle(order)
      let ctx = newMatchContext(2)
      var m: Match
      var started = false
      for pos in order:
        # One pattern or several over the same walk.
        let r = regexes[
          if round mod 2 == 0:
            round mod regexes.len
          else:
            rng.rand(regexes.high)
        ]
        checkpoint s.escape & " at " & $pos
        let want = matchAt(s, r, pos = pos)
        discard matchAtIntoCtx(ctx, s, r, m, pos = pos, sameSubject = started)
        started = true
        check m.found == want.found
        check fullSpans(m) == fullSpans(want)
        inc tested
        if want.found:
          inc hits
    check tested > 3000
    check hits > 1000

  test "a call without the promise forgets the line":
    # Built on the heap, so an edit keeps the buffer's address and length,
    # which is all the memo is keyed on.
    var s = newStringOfCap(8)
    s.add "axb\nc"
    let r = lm(".+")
    let ctx = newMatchContext(0)
    var m: Match
    check matchAtIntoCtx(ctx, s, r, m, pos = 0)
    check m.matchSpan == 0 .. 3
    let data = cast[pointer](addr s[0])
    s[3] = 'y'
    check cast[pointer](addr s[0]) == data
    # Calls that write no memo, each reading the edited string, then a
    # promised call: the memo of the old line must not answer it.
    for between in 0 .. 6:
      checkpoint $between
      s[3] = '\n'
      check matchAtIntoCtx(ctx, s, r, m, pos = 0)
      s[3] = 'y'
      case between
      of 0:
        check not searchIntoCtx(ctx, s, lm("q"), m)
      of 1:
        check matchAtIntoCtx(ctx, s, re(".+"), m, pos = 0)
      of 2:
        check not searchBackwardIntoCtx(ctx, s, lm("q"), m)
      # A call that raises forgets the line too.
      of 4:
        expect ValueError:
          discard matchAtIntoCtx(ctx, s, r, m, pos = s.len + 1)
      of 5:
        expect ValueError:
          discard searchIntoCtx(ctx, s, r, m, start = s.len + 1)
      of 6:
        expect ValueError:
          discard searchBackwardIntoCtx(ctx, s, r, m, start = s.len + 1)
      else:
        var sc = initMatchScanner(s)
        check not scanNext(sc, ctx, s, lm("q"), m)
      check matchAtIntoCtx(ctx, s, r, m, pos = 0, sameSubject = true)
      check m.matchSpan == 0 .. 5

  test "a search's memo serves matchAt":
    let s = "foo \xE9 bar\nbaz qux"
    let r = lm("\\w+")
    let ctx = newMatchContext(0)
    var m: Match
    check searchIntoCtx(ctx, s, r, m, start = 5)
    for pos in 0 .. s.len:
      let want = matchAt(s, r, pos = pos)
      check matchAtIntoCtx(ctx, s, r, m, pos = pos, sameSubject = true) == want.found
      if want.found:
        check m.matchSpan == want.matchSpan

  test "searchIntoCtx keeps the promise as matchAtIntoCtx does":
    # Promised searches and attempts mixed on one context, under line mode
    # and not, over the leading-string, fold and distance scans as well.
    var rng = initRand(20261207)
    let pieces = [
      "a", "b", "_", " ", "\n", "\r\n", "\r", "日", "é", "\xE9", "\xC3", "\x80",
      "\xF0\x9F", "foo", "bar", "ß",
    ]
    let patterns = [
      "\\w+",
      "^\\w",
      "\\b\\w+\\b",
      "(?<=a)b",
      "$",
      "\\s*",
      "b|$",
      "(a)|(\\W)",
      "foo|bar",
      "(?i)foo",
      "a.b",
      "foo.*bar",
      "",
      # Bounded sequence repeats: their region memo is kept across promised
      # searches with or without line mode.
      "(?:[a-z][0-9]){1,3}",
      "(?:\\w+\\s+){2,}",
    ]
    var regexes: seq[Regex]
    for p in patterns:
      regexes.add re(p)
      regexes.add re(p, {rfLineMode})
      regexes.add re(p, {rfLineMode, rfCrlf})
    var tested, hits = 0
    for round in 0 ..< 300:
      var s = ""
      for _ in 0 ..< rng.rand(1 .. 30):
        s.add pieces[rng.rand(pieces.high)]
      let ctx = newMatchContext(2)
      var m: Match
      var started = false
      for _ in 0 .. s.len:
        let r = regexes[rng.rand(regexes.high)]
        let pos = rng.rand(s.len)
        let attempt = rng.rand(2) == 0
        checkpoint s.escape & " at " & $pos & " attempt " & $attempt & " " & r.pattern
        let want =
          if attempt:
            matchAt(s, r, pos = pos)
          else:
            search(s, r, start = pos)
        if attempt:
          discard matchAtIntoCtx(ctx, s, r, m, pos = pos, sameSubject = started)
        else:
          discard searchIntoCtx(ctx, s, r, m, start = pos, sameSubject = started)
        started = true
        check m.found == want.found
        check fullSpans(m) == fullSpans(want)
        inc tested
        if want.found:
          inc hits
    check tested > 3000
    check hits > 1000

  test "a promised search reads the memo a matchAt left":
    privateAccess(MatchContext)
    let s = "axb\nc\ndd"
    let r = lm(".+")
    let ctx = newMatchContext(0)
    var m: Match
    check matchAtIntoCtx(ctx, s, r, m, pos = 0)
    check m.matchSpan == 0 .. 3
    check ctx.lineMemoStart == 0
    check ctx.lineMemoEnd == 3
    # White box: shorten the kept line.  The promised search takes its end
    # from the memo; one without the promise forgets it and reads the line.
    ctx.lineMemoEnd = 2
    check searchIntoCtx(ctx, s, r, m, start = 1, sameSubject = true)
    check m.matchSpan == 1 .. 2
    ctx.lineMemoEnd = 2
    check searchIntoCtx(ctx, s, r, m, start = 1)
    check m.matchSpan == 1 .. 3
    check ctx.lineMemoEnd == 3
