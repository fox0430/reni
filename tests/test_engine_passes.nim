import std/[unittest, options, importutils, sequtils, strutils, unicode]

import ../reni
import ../reni/engine {.all.}
import ../reni/types
import ../reni/unicode_utils
import ../reni/leafgate {.all.}
import ../reni/compiler {.all.}

# What the compiler's rewriting passes leave behind: the first-character
# prefilter, the leading-run skip, auto-possessification, the range and
# repeat normalisations, and the lead-anchor prefilter.  Split out of
# ``test_engine.nim`` because ``refc`` allows 3500 module-level globals and a
# ``unittest`` body is module-level.

suite "firstCharInfo optimization":
  test "findAll with fcByte optimization":
    var matches: seq[string]
    for m in findAll("xaxbxaxc", re("xa")):
      matches.add captureText(m, 0, "xaxbxaxc").get("")
    check matches == @["xa", "xa"]

  test "findAll with fcAnchorStart optimization":
    var count = 0
    for m in findAll("abc", re("\\Aabc")):
      inc count
    check count == 1

  test "fcByte optimization with multibyte UTF-8":
    let s = "\xC3\xA9\xC3\xA9a"
    let m = search(s, re("a"))
    check m.found
    check m.boundaries[0].a == 4

  test "findAll no optimization (case insensitive)":
    var matches: seq[string]
    for m in findAll("AaBbAa", re("(?i)aa")):
      matches.add captureText(m, 0, "AaBbAa").get("")
    check matches == @["Aa", "Aa"]

  test "fcByteSet optimization with case-insensitive literal":
    let r = re("(?i)x")
    check r.firstCharInfo.kind == fcByteSet
    check uint8('x') in r.firstCharInfo.bytes
    check uint8('X') in r.firstCharInfo.bytes
    let m = search("abcXdef", r)
    check m.found
    check m.boundaries[0].a == 3

  test "fcByteSet optimization with alternation":
    let r = re("a|b|c")
    check r.firstCharInfo.kind == fcByteSet
    let m = search("xxcyy", r)
    check m.found
    check m.boundaries[0].a == 2

  test "fcByteSet from character class":
    let r = re("[xyz]")
    check r.firstCharInfo.kind == fcByteSet
    let m = search("abcydef", r)
    check m.found
    check m.boundaries[0].a == 3

  test "the hint for a case-insensitive digit stays tight":
    let r = re("(?i)1")
    check r.firstCharInfo.kind == fcByte
    check r.firstCharInfo.byte == uint8('1')

  test "the hint for a case-insensitive ASCII class leaves fold expansions out":
    # No ASCII member is a multi-character fold source, so nothing ``[0-9]``
    # matches starts with ``f`` (ﬁ → "fi"), under ``(?i)`` or ``(?iI)``.
    for flags in [{rfIgnoreCase}, {rfIgnoreCase, rfIgnoreCaseAscii}]:
      let r = re("[0-9]", flags)
      check r.firstCharInfo.kind == fcByteSet
      check uint8('0') in r.firstCharInfo.bytes
      check uint8('f') notin r.firstCharInfo.bytes
      check search("fi\xEF\xAC\x81ss7", r).matchSpan == 7 .. 8

suite "a leading positive look-ahead's first byte":
  # A look-ahead before anything the match consumes is tried where the match
  # starts, so the search may skip to the bytes its body can begin with, as
  # Oniguruma's map from a look-ahead body does.

  test "a pattern of look-arounds alone scans for the look-ahead's bytes":
    let r = re("(?<=\\s)(?=ab|cd)")
    check r.firstCharInfo.kind == fcByteSet
    check r.firstCharInfo.bytes == {uint8('a'), uint8('c')}
    check search("ab xcd cd", r).matchSpan == 7 .. 7

  test "the consumed byte's hint is narrowed to the look-ahead's":
    let r = re("(?=[a-c])\\w+")
    check r.firstCharInfo.kind == fcByteSet
    check r.firstCharInfo.bytes == {uint8('a') .. uint8('c')}
    check search("9_xb1", r).matchSpan == 3 .. 5

  test "a look-ahead that rules out the consumed byte narrows nothing":
    let r = re("(?=a)b")
    check r.firstCharInfo.kind == fcByte
    check r.firstCharInfo.byte == uint8('b')
    check not search("abab", r).found

  test "negative look-arounds and look-behinds state nothing":
    for p in ["(?!a)", "(?<=a)", "(?<!a)", "(?!a)(?<=b)"]:
      check re(p).firstCharInfo.kind == fcNone

  test "^ keeps the line-start hint":
    let r = re("^(?= )")
    check r.firstCharInfo.kind == fcLineStart
    check search("a b\n c", r).matchSpan == 4 .. 4

  test "every start is still found":
    var starts: seq[int]
    for m in findAll("xaya\xC3\xA1a", re("(?=a)")):
      starts.add m.matchSpan.a
    check starts == @[1, 3, 6]
    check searchBackward("abab", re("(?=b)")).matchSpan == 3 .. 3
    check search("xAb", re("(?i)(?=ab)")).matchSpan == 1 .. 1
    # ``k`` folds with U+212A KELVIN SIGN, whose lead byte is no ASCII byte.
    check search("\xE2\x84\xAA", re("(?i)(?=k)")).matchSpan == 0 .. 0

  test "a case-folded letter's hint holds the characters folding with it":
    # Under ``(?i)`` an ``s`` matches ``ſ`` (U+017F), ``st`` matches ``ﬆ``
    # (U+FB06) and ``fi`` matches ``ﬁ`` (U+FB01).  The decode reads an
    # overlong form too, so the hint holds 0xE0 and 0xF0 beside each lead.
    let s = re("(?i)st")
    check s.firstCharInfo.kind == fcByteSet
    check s.firstCharInfo.bytes ==
      {uint8('s'), uint8('S'), 0xC5'u8, 0xEF'u8, 0xE0'u8, 0xF0'u8}
    check search("x\xC5\xBFt", s).matchSpan == 1 .. 4
    check search("x\xEF\xAC\x86", s).matchSpan == 1 .. 4
    check search("x\xE2\x84\xAAx", re("(?i)k")).matchSpan == 1 .. 4
    let fi = re("(?i)(?=filter)")
    check 0xEF'u8 in fi.firstCharInfo.bytes
    check search("x\xEF\xAC\x81lter", fi).matchSpan == 1 .. 1

  test "(?I) adds the bytes of no fold":
    # ``(?I)`` folds nothing above U+007F: ``s`` matches neither ``ſ`` nor
    # ``ß``'s first half, so its hint is the case pair the pair scan reads.
    for p in ["(?iI)s", "(?iI)st", "(?iI)k", "(?iI)(?=fi)"]:
      let r = re(p)
      check r.firstCharInfo.kind == fcByteSet
      check r.firstCharInfo.bytes.card == 2
      check r.firstCharInfo.pairOk
    check not search("x\xC5\xBFt", re("(?iI)st")).found
    check not search("x\xEF\xAC\x86", re("(?iI)st")).found
    check search("xSt", re("(?iI)st")).matchSpan == 1 .. 3

  test "a pair spelled with a non-ASCII character still reaches its fold":
    # ``ſ`` (U+017F) folds with ``s``, so ``(?i)sſ`` matches ``ß`` (U+00DF)
    # and ``ẞ`` (U+1E9E) as ``(?i)ss`` does, and the hint holds their leads.
    let r = re("(?i)s\xC5\xBF")
    check 0xC3'u8 in r.firstCharInfo.bytes
    check search("x\xC3\x9F", r).matchSpan == 1 .. 3
    check search("x\xE1\xBA\x9E", re("(?i)S\xC5\xBF")).matchSpan == 1 .. 4
    check search("x\xC3\x9F", re("(?i)(?=s\\x{17F})")).matchSpan == 1 .. 1
    check search("x\xC3\x9F", re("(?i)(?:s\xC5\xBF|k)")).matchSpan == 1 .. 3
    # The branch test reads the same hint.
    check search("x\xC3\x9F", re("x(?i)(?:a|s\xC5\xBF)")).matchSpan == 0 .. 3

  test "what a folded letter states never turns a match away":
    # Each search against the first start the matcher takes, trying every
    # position the scan steps to: over ``(?i)`` and ``(?iI)`` strings with
    # letters other characters fold with, and subjects holding those
    # characters, also in
    # the overlong forms the decode reads as them.  Neither the first-byte
    # hint nor the required literal may skip one.
    const strings = [
      "s", "k", "ss", "st", "fi", "ffi", "s\xC5\xBF", "S\xC5\xBF", "kK", "sK",
      "i\xCC\x87", "a\xCA\xBE", "xs", "ks",
    ]
    const shapes = ["$1", "(?=$1)", "(?:$1|q)", "x?$1", "(?=$1)\\w", "\\b$1"]
    const chars = [
      "s", "S", "k", "K", "t", "f", "i", "x", "\xC5\xBF", "\xE0\x85\xBF",
      "\xF0\x80\x85\xBF", "\xE2\x84\xAA", "\xF0\x82\x84\xAA", "\xC3\x9F",
      "\xE0\x83\x9F", "\xF0\x80\x83\x9F", "\xE1\xBA\x9E", "\xF0\x81\xBA\x9E",
      "\xEF\xAC\x81", "\xF0\x8F\xAC\x81", "\xEF\xAC\x86", "\xEF\xAC\x83", "\xC4\xB0",
      "\xE0\x84\xB0", "\xE1\xBA\x9A", "\xC1\xB3",
    ]

    proc firstStart(subject: string, r: Regex): string =
      var p = 0
      while true:
        let m = matchAt(subject, r, p)
        if m.found:
          return $m.matchSpan
        if p >= subject.len:
          return "none"
        p += encLen(subject[p].uint8)
        if p > subject.len:
          return "none"

    var wrong: seq[string]
    for s in strings:
      for shape in shapes:
        for flags in ["(?i)", "(?iI)"]:
          let pattern = flags & shape % s
          let r = re(pattern)
          for a in chars:
            for b in @[""] & @chars:
              let subject = "1" & a & b
              let m = search(subject, r)
              let got =
                if m.found:
                  $m.matchSpan
                else:
                  "none"
              let want = firstStart(subject, r)
              if got != want:
                wrong.add pattern & " on " & subject.escape & ": " & got & " / " & want
    check wrong.len == 0
    for w in wrong[0 ..< min(wrong.len, 5)]:
      echo w

  test "a branch takes no hint from a look-ahead":
    # A look-ahead a look-behind calls reads past the clip, where the branch
    # test sees no byte: a hint would pass over the branch that holds.  (The
    # reading past the clip is reni's; libonig finds nothing here.)
    let r = re("(?<=b\\g<1>)a((?=a)|x){0}")
    check search("ba", r).matchSpan == 1 .. 2

  test "an optional lead joins its bytes to the next child's":
    # ``-?\d``: the match begins with ``-`` or a digit.  Without the join a
    # branch led by one stated nothing, and so did its whole alternation:
    # rebar's ``03-date`` tried every position.
    let r = re("-?[0-9]+")
    check r.firstCharInfo.kind == fcByteSet
    check r.firstCharInfo.bytes == {uint8('-'), uint8('0') .. uint8('9')}
    check search("a-12", r).matchSpan == 1 .. 4
    let alt = re("(?:-?[0-9]{4}-|x)")
    check alt.firstCharInfo.kind == fcByteSet
    check alt.firstCharInfo.bytes == {uint8('-'), uint8('0') .. uint8('9'), uint8('x')}
    check re("a?a").firstCharInfo.kind == fcByte
    let lazy = re("a??b*c").firstCharInfo
    check lazy.kind == fcByteSet
    if lazy.kind == fcByteSet:
      check lazy.bytes == {uint8('a') .. uint8('c')}
    # Nothing to join: every child optional, or an optional child or the
    # next one stating nothing.  ``^`` before it keeps the line-start hint.
    for p in ["a?b*", "(?:a|)?b"]:
      check re(p).firstCharInfo.kind == fcNone
    check re("^a?b").firstCharInfo.kind == fcLineStart
    # A look-ahead past an optional child may stand where the match does not
    # begin, so it narrows nothing.
    let ahead = re("a?(?=b)[bc]")
    check ahead.firstCharInfo.kind == fcByteSet
    if ahead.firstCharInfo.kind == fcByteSet:
      check uint8('a') in ahead.firstCharInfo.bytes
    check search("xab", ahead).matchSpan == 1 .. 3

  test "a branch that consumes nothing reads as an optional child":
    # ``(a|(?<=c))b``: the match begins with ``a``, or matches the empty
    # branch and begins with ``b``.  TypeScript's function-call look-ahead
    # leads with such a group, which left its hint, and every position, open.
    let r = re("(a|(?<=c))b")
    check r.firstCharInfo.kind == fcByteSet
    if r.firstCharInfo.kind == fcByteSet:
      check r.firstCharInfo.bytes == {uint8('a'), uint8('b')}
    check search("cb", r).matchSpan == 1 .. 2
    let opt = re("a?(?:b|)c")
    check opt.firstCharInfo.kind == fcByteSet
    if opt.firstCharInfo.kind == fcByteSet:
      check opt.firstCharInfo.bytes == {uint8('a') .. uint8('c')}

  test "nested groups of branches read each branch once":
    # ``(?:(?:bc|b)c|b)…``: reading a group's branches for an empty one, then
    # again for the group's own hint, took time doubling with the depth.
    # The look-ahead takes the walk that reads look-aheads, which has no
    # cache.
    for extra in ["b", "\\w*|", "^a|", "b|(?<=x)"]:
      var p = "b"
      for _ in 1 .. 40:
        p = "(?:" & p & "c|" & extra & ")"
      let r = re(p & "(?=z)")
      check search("bcz", r).found
    let r = re("(?:(?:a|(?<=x))c|(?<=y))d")
    check r.firstCharInfo.kind == fcByteSet
    if r.firstCharInfo.kind == fcByteSet:
      check r.firstCharInfo.bytes == {uint8('a'), uint8('c'), uint8('d')}

  test "a look-ahead past an optional child joins its bytes":
    # Where every optional child matched empty, the look-ahead stands on the
    # match's first byte: ``\s*(?=[(<])`` begins with a space, ``(`` or
    # ``<``.  TypeScript's arrow-function pattern is one.
    let r = re("\\s*(?=[(<])")
    check r.firstCharInfo.kind == fcByteSet
    if r.firstCharInfo.kind == fcByteSet:
      check {uint8(' '), uint8('('), uint8('<')} <= r.firstCharInfo.bytes
      check uint8('a') notin r.firstCharInfo.bytes
    check search("ab (", r).matchSpan == 2 .. 3
    check search("ab(", r).matchSpan == 2 .. 2
    # Past the look-ahead, the next consuming child's hint is narrowed by it
    # and joined: within the hint read without the look-aheads.
    let narrowed = re("a?(?=b)[bc]")
    check narrowed.firstCharInfo.kind == fcByteSet
    if narrowed.firstCharInfo.kind == fcByteSet:
      check narrowed.firstCharInfo.bytes == {uint8('a'), uint8('b')}
    # A look-ahead that need not consume states nothing to join.
    check re("a?(?=b?)").firstCharInfo.kind == fcNone

  test "an optional lead never turns a match away":
    # Each search against the first start ``matchAt`` takes, trying every
    # character, for both the search's hint and a branch's.
    proc firstStart(subject: string, r: Regex): string =
      var p = 0
      while true:
        let m = matchAt(subject, r, p)
        if m.found:
          return $m.matchSpan
        if p >= subject.len:
          return "none"
        p += encLen(subject[p].uint8)
        if p > subject.len:
          return "none"

    const shapes = [
      "a?b", "a*?b", "a{0,2}b", "(?:ab)?c", "(a?)?b", "a?\\bb", "a?(?=b)\\w",
      "(?=a)b?a", "a?(?!b)\\w", "a?(?<=a)b", "a?$", "a?\\Z", "(?i)a?k", "a?é", "é?a",
      "(?:a?b|c)", "x(?:a?b|c)", "(?:a?b|c?d)e", "(?i:a?)b", "a?(?i)b", "(?:a?)+b",
      "[^a]?b", "\\s?b", "\\ba?b", "a?^b", "(?m)a?.b", "a?(?=b)", "a?(?=b)c",
      "a?(?=b)(?=\\w)", "a?(?=b).", "a?(?=b|c)", "a?(?=b?)c", "(?:a|)(?=b)", "(?:b|)c",
      "(a|(?<=c))b", "(?:a|\\b)b", "(?:a|(?=k))\\w", "a?(?:b|)c", "(?:(?:a|)|b)c",
      "((?:a|b)|$)c", "(?:a|)?(?=b)", "x?(a|(?<=a))(?=b)",
    ]
    # Whole characters only: a stray lead byte's positions are another matter
    # (notes/MALFORMED_SUBJECTS.md).
    const chars =
      ["a", "b", "c", "d", "e", "k", "K", "x", " ", "\n", "é", "\xE2\x84\xAA"]
    var wrong: seq[string]
    for shape in shapes:
      let r = re(shape)
      for a in chars:
        for b in chars:
          for c in @[""] & @chars:
            let subject = a & b & c
            let m = search(subject, r)
            let got =
              if m.found:
                $m.matchSpan
              else:
                "none"
            let want = firstStart(subject, r)
            if got != want:
              wrong.add shape & " on " & subject.escape & ": " & got & " / " & want
    check wrong.len == 0
    for w in wrong[0 ..< min(wrong.len, 5)]:
      echo w

suite "leadRun scan skip":
  # A broken disqualifier silently drops matches, so each is pinned twice:
  # the ``leadRun`` verdict and, where a wrong skip drops a match, the match.
  proc skips(pattern: string, flags: RegexFlags = {}): bool =
    re(pattern, flags).leadRun != nil

  proc all(subject, pattern: string, flags: RegexFlags = {}): seq[string] =
    for m in findAll(subject, re(pattern, flags)):
      result.add captureText(m, 0, subject).get("")

  test "the plain shape skips the leading run":
    check skips("\\w+=")
    # Attempt at 0 ends its run at 3, so the scan resumes at 3.
    check all("aaa bbb=", "\\w+=") == @["bbb="]

  test "zero-width wrappers are peeled":
    check skips("(\\w*)=")
    check skips("(?:\\w*)=")
    check skips("(?<n>\\w*)=")
    check all("aaa bbb=", "(\\w*)=") == @["bbb="]
    check all("aaa bbb=", "(?:\\w*)=") == @["bbb="]
    check all("aaa bbb=", "(?<n>\\w*)=") == @["bbb="]

  test "a bounded maximum is refused":
    # Bounded: on "AAAAA=" the match starts at 1, inside the skipped run.
    check not skips("A{0,4}=")
    check all("AAAAA=", "A{0,4}=") == @["AAAA="]

  test "a lazy repeat does not qualify, a possessive one does":
    # Lazy stops at the shortest run, so a later start is not refuted by the
    # first attempt's failure; possessive has one end for every start inside.
    check not skips("\\w*?=")
    check skips("\\w*+=")
    check all("aaa bbb=", "\\w*+=") == @["bbb="]
    check skips("\\w++=")
    check all("aaa bbb=", "\\w++=") == @["bbb="]

  test "a fixed leaf may lead only while it is a subset of the body":
    check skips("[A-Za-z_][A-Za-z0-9_]*=")
    check all("ab cd=", "[A-Za-z_][A-Za-z0-9_]*=") == @["cd="]
    # Leaves accept digits the body rejects, so on "ab0cd=" the match starts at 1.
    check not skips("[A-Za-z0-9_][A-Za-z0-9_][a-z]*=")
    check all("ab0cd=", "[A-Za-z0-9_][A-Za-z0-9_][a-z]*=") == @["b0cd="]

  test "case folding disqualifies a leading leaf":
    # Folding adds members the atoms never named, so the subset test is void.
    check not skips("[a-z][a-z]*=", {rfIgnoreCase})
    check not skips("(?i)[a-z][a-z]*=")
    # Bare repeat needs no byte set, so it still qualifies.
    check skips("[a-z]*=", {rfIgnoreCase})

  test "a variable-width body is refused":
    check not skips("\\R*=")
    check not skips("\\X*=")

  test "state carried across an attempt disqualifies the skip":
    check not skips("(\\w+)\\s*\\1") # backreference
    check not skips("(\\w+)(?(1)a|b)") # conditional
    check not skips("(\\w+)\\g<1>") # subexpression call
    check not skips("\\w+(?~x)") # absent operator
    check not skips("\\w+(*MAX{2})") # counted callout
    check not skips("\\G\\w+=") # \G anchor
    check all("aa aa", "(\\w+)\\s*\\1") == @["aa aa"]

  test "findLongest disqualifies the skip":
    # findLongest fails every start on purpose, so no skip applies.
    check not skips("\\w*=", {rfFindLongest})
    check not skips("(?L)\\w+=")
    check not skips("(?L:\\w+=)")

  test "a predicate atom refuses the subset test":
    # Even ASCII-staying ``[\h]`` is refused for the subset test: its table
    # reports lead bytes (a superset), which cannot prove exactness.  Two
    # leaves before the run need that test.
    check not skips("[\\h][\\h][0-9a-fA-F]*=")
    check not skips("a[\\h][\\h]*=")
    check all("a0f 0ff=", "[\\h][\\h][0-9a-fA-F]*=") == @["0ff="]
    # One leaf alone needs no test: every start it skips is inside the run.
    check skips("[\\h][0-9a-fA-F]*=")
    check skips("[a-f][\\h]*=")
    check all("ab 0f=", "[\\h][0-9a-fA-F]*=") == @["0f="]
    # Bare repeat needs no byte set, so a predicate body still qualifies.
    check skips("[\\h]*=")

  test "one leaf of any character may lead the run":
    # ``[[:alpha:]]`` takes characters past ASCII, so no subset test runs on
    # it; as the only character before the run it needs none.
    check skips("[_$[:alpha:]][_$[:alnum:]]*\\(")
    check all("ab cd(", "[_$[:alpha:]][_$[:alnum:]]*\\(") == @["cd("]
    check skips("1[a-z]*=")
    check all("1ab 1x=", "1[a-z]*=") == @["1x="]
    check all("11a=", "1[a-z]*=") == @["1a="]
    # A second character before the run, at this level or another, is
    # outside it: on "ccbab=" the match starts at 1.
    check not skips("c(?:b[ab]+=)")
    check all("ccbab=", "c(?:b[ab]+=)") == @["cbab="]

  test "an alternation leads with a branch's run":
    # The other branches cannot begin with a character the run takes, with
    # what follows the alternation, so a start inside the run fails them.
    check skips("(?:[a-z]+|\\.)\\(")
    check skips("(?:[a-z]+(?:\\.[a-z]+)*|\\?\\.)\\s*\\(")
    check skips("(?:[a-z]+|(?<=\\)))\\s*\\(")
    check all("ab cd(", "(?:[a-z]+|(?<=\\)))\\s*\\(") == @["cd("]
    check all("ab) (", "(?:[a-z]+|(?<=\\)))\\s*\\(") == @[" ("]
    # A branch that may begin with a run character is refused, and so is
    # one that may match empty where what follows may.
    check not skips("(?:[a-z]+|b)=")
    check not skips("(?:[a-z]+|)=?")
    check not skips("(?:[a-z]+|(?<=\\)))[a-z]")
    check not skips("(?:x[a-z]+|(?<=a))[a-z]")
    check all("ab", "(?:x[a-z]+|(?<=a))[a-z]") == @["b"]
    # Not past a character: from the run's last start the other branches
    # are tried at its end.
    check not skips("x(?:[a-z]+=|=)")
    check all("xxa=", "x(?:[a-z]+=|=)") == @["xxa="]
    check all("xx=", "x(?:[a-z]+:|=)") == @["x="]
    # Nor below a repeat, where a later iteration takes the branch elsewhere.
    check not skips("(?:[a-z]+|=)+:")
    check all("ab=:", "(?:[a-z]+|=)+:") == @["ab=:"]
    # The run's body is read under the flags it was found under: inside
    # ``(?i:...)`` it takes ``K`` too, which the other branch begins with.
    check not skips("(?:(?i:[a-z]+)x|K)=")
    check all("aK=", "(?:(?i:[a-z]+)x|K)=") == @["K="]

  test "a look-ahead that is the whole pattern is read through":
    check skips("(?=[a-z]+\\()")
    check skips("^(?=[a-z]+\\()")
    check search("ab cd(", re("(?=[a-z]+\\()")).matchSpan.a == 3
    # What follows the look-ahead begins at the start, which a skip moves.
    check not skips("(?=[a-z]+:)b")
    check all("ab:", "(?=[a-z]+:)b") == @["b"]
    check not skips("(?![a-z]+:)")

  test "the widened skips never turn a match away":
    proc firstStart(subject: string, r: Regex): string =
      var p = 0
      while true:
        let m = matchAt(subject, r, p)
        if m.found:
          return $m.matchSpan
        if p >= subject.len:
          return "none"
        p += encLen(subject[p].uint8)
        if p > subject.len:
          return "none"

    const shapes = [
      "[a-z][a-z0-9]*\\(", "[[:alpha:]][[:alnum:]]*:", "x[ab]*y", "[ab][a-z]*b",
      "(?:[a-z]+|\\.)\\(", "(?:[a-z]+|(?<=\\)))\\s*\\(", "(?:\\.|[a-z]+)\\(",
      "(?:[a-z]+(?:\\.[a-z]+)*|\\?\\.)\\s*\\(", "(?=[a-z]+\\()",
      "(?=(?:a[a-z]*|\\.)\\()", "(?=(?:[a-z]+|(?<=\\)))\\s*\\()", "^(?=[a-z]+:)",
      "(?:[a-z]+|b)=", "x(?:[a-z]+=|=)", "(?:[a-z]+|=)+:", "(?=[a-z]+:)b",
      "c(?:b[ab]+=)", "(?:a[a-z]*|(?<=a))[a-z]", "(?:[a-z]+|é)\\(",
      "(?:é[a-z]*|\\.)\\(", "(?:(?i:[A-Z]+)x|b)=",
    ]
    const chars =
      ["a", "b", "x", "y", "c", "1", ".", "?", "(", ")", ":", "=", " ", "é"]
    var wrong: seq[string]
    for shape in shapes:
      let r = re(shape)
      for a in chars:
        for b in chars:
          for c in chars:
            for d in @[""] & @chars:
              let subject = a & b & c & d
              let m = search(subject, r)
              let got =
                if m.found:
                  $m.matchSpan
                else:
                  "none"
              let want = firstStart(subject, r)
              if got != want:
                wrong.add shape & " on " & subject.escape & ": " & got & " / " & want
    check wrong.len == 0
    for w in wrong[0 ..< min(wrong.len, 5)]:
      echo w

  test "\\K only moves a successful attempt's start":
    check skips("\\w+\\K=")
    check all("aaa bbb=", "\\w+\\K=") == @["="]

  test "a mandatory repeat is looked through to its body's run":
    # ``(?:\w+\s+){3,}`` leads with ``\w+`` exactly as ``\w+\s+...`` does,
    # so the skip reaches the leading run through the outer repeat.
    check skips("(?:\\w+\\s+){3,}")
    check skips("(?:\\w+\\s+){3}") # the outer bound does not matter
    check skips("(?:\\w+\\s+){3,}?") # nor does a lazy outer
    check all("aa bb cc dd ", "(?:\\w+\\s+){3,}") == @["aa bb cc dd "]
    # Attempt at 0 gives back to 1 and 2, so starts inside "aaa" are refuted.
    check all("aaa bb=cc dd ee ", "(?:\\w+\\s+){3,}") == @["cc dd ee "]
    check all("aaa bb=cc dd ee ", "(?:\\w+\\s+){3}") == @["cc dd ee "]

  test "an optional repeat is not looked through":
    # ``{0,}`` need not run at all, so its body does not have to match at the
    # start: on "ab=" the match starts at 2, inside the run a skip would jump.
    check not skips("(?:\\w+\\s*){0,}=")
    check all("ab=", "(?:\\w+\\s*){0,}=") == @["ab="]
    check not skips("(?:\\w+\\s+)*=")

  test "an inverted-bound outer repeat is not looked through":
    # ``{n,m}`` with ``n > m`` is normalised by swapping the bounds, so
    # ``{1,0}`` need not run at all -- the same case as ``{0,1}``.
    check not skips("(?:\\w+\\s+){1,0}b=")
    check all("ab=", "(?:\\w+\\s+){1,0}b=") == @["b="]
    check all("ab=", "(?:\\w+\\s+){0,1}b=") == @["b="]
    # ``{3,1}`` turns possessive at match time, which is excluded by design.
    check not skips("(?:\\w+\\s+){3,1}=")

  test "a possessive outer repeat is not looked through":
    # Its body match is atomic, which the skip argument does not cover.
    check not skips("(?:\\w+\\s+)++=")
    # An atomic group is refused for the same reason, one level up.
    check not skips("(?>\\w+\\s+)+=")

  test "the body's own disqualifiers still apply through the outer repeat":
    check not skips("(?:\\w+?\\s+){2,}") # lazy inner repeat
    check not skips("(?:\\w{1,4}\\s+){2,}") # bounded inner repeat
    check not skips("(?:\\X+\\s+){2,}") # variable-width inner body
    check not skips("(?:(?=\\w)\\w+\\s+){2,}") # leading zero-width assertion
    check not skips("(?:(\\w+)\\s+){2,}\\1") # backreference

  test "a fixed leaf may lead at every nesting level":
    # The subset test runs once per level: ``a`` against the body of
    # ``[ab]+`` at the outer concat, ``b`` against the same body inside.
    check skips("a(?:b[ab]+c){2,}")
    check all("xabbcbabc", "a(?:b[ab]+c){2,}") == @["abbcbabc"]
    # The outer leaf accepts what the body rejects, so its starts differ.
    check not skips("c(?:b[ab]+c){2,}")
    check all("xcbbcbabc", "c(?:b[ab]+c){2,}") == @["cbbcbabc"]

  test "a flag group is read through with its flags":
    # The parser wraps what follows an isolated ``(?i)`` in a flag group.
    check skips("(?i)\\s+todo")
    check skips("(?i:\\s+todo)")
    # Leads; the multi-way greedy path records its run end when the deepest
    # choice comes back (long runs below).
    check skips("(?i)[a-z]*=")
    check all("aaa bbb=", "(?i)\\w+=") == @["bbb="]
    # The flags reach the leaves: folding still refuses a leading leaf.
    check not skips("(?i)[a-z][a-z]*=")
    check not skips("(?i:[a-z][a-z]*=)")
    check all("ab cd=", "(?i)[A-Z][a-z]*=") == @["cd="]
    # A grapheme mode or ``(?L)`` is not read through.
    check not skips("(?y{g})\\s+d")
    check not skips("(?y{g}:\\s+d)")
    check not skips("(?L:\\w+=)")
    # A run over a multi-character fold ends where its start puts it, greedy
    # or possessive, so it does not lead.
    check all("zsss1", "(?i)ß+\\d") == @["ss1"]
    check all("zsss1", "ß+\\d", {rfIgnoreCase}) == @["ss1"]
    check all("sss1", "(?i)ß++\\d") == @["ss1"]
    check all("sss1", "ß++\\d", {rfIgnoreCase}) == @["ss1"]
    check all("sss", "(?i)ß++$") == @["ss"]
    check all("sss", "ß++$", {rfIgnoreCase}) == @["ss"]
    check all("afffx", "(?i)ﬀ++x") == @["ffx"]
    check all("asss", "\\B(?i)ß++$") == @["ss"]
    check not skips("(?i)ß++\\d")
    check not skips("(?i)ß+\\d")
    check not skips("ß+\\d", {rfIgnoreCase})
    # A class with a fold source leads if it holds the expansion's first
    # character: it eats "ss" one at a time.  ``[ßx]`` eats it in pairs.
    check skips("(?i)[a-zß]++\\d")
    check skips("[\\w]++=", {rfIgnoreCase})
    check not skips("(?i)[ßx]++\\d")
    check not skips("(?i)[ßx]+\\d")
    check all("-sss1", "(?i)[a-zß]++\\d") == @["sss1"]
    check all("zsss1", "(?i)[ßx]++\\d") == @["ss1"]
    check all("zsss1", "(?i)[ßx]+\\d") == @["ss1"]
    # Members without one share the run's end under folding.
    check skips("(?i)[a-z]++=")
    check skips("[a-z]++=", {rfIgnoreCase})
    check skips("a++b", {rfIgnoreCase})

  test "a position anchor at the head is stepped over":
    for p in [
      "^\\s*the", "\\A\\s*the", "\\b\\w+x", "\\B\\w+x", "$\\s*x", "\\y\\s+x",
      "^(?i)\\s*the", "(?i)^\\s*the",
    ]:
      check skips(p)
    # ``\G`` reads the search start, ``\K`` moves the reported one.
    check not skips("\\G\\w+=")
    check not skips("\\K\\w+=")
    # Only line starts inside the run are skipped: "the" at line 2 is found.
    check all("\n\n  the\n", "^\\s*the") == @["\n\n  the"]
    check all("ab\nthe", "^\\s*the") == @["the"]
    check all("aaa bbbx", "\\b\\w+x") == @["bbbx"]

  test "a long run before a failing continuation stays within the limit":
    # Every line start in the blank run used to re-run ``\s*`` to its end:
    # quadratic, so the search budget gave up (``RegexLimitError``).
    let blank = "\n".repeat(20_000) & "thx the"
    check not search(blank, re("^\\s*the")).found
    check not search(blank, re("(?i)^\\s*the\\w*(?:ab|cd)")).found
    let lone = "d" & "\n".repeat(20_000)
    check not search(lone, re("(?i)\\s+todo")).found
    # A run under folding, possessive or greedy, is skipped, including a
    # class holding a multi-character fold source with its expansion's first
    # character (``\w`` holds ß and s).  A class lacking that character
    # (``[ßx]``, [classExpansionHeadless]) or a multi-character literal fold
    # (``(?i)ß+``) is not.  A greedy ``(?i)`` class runs through the
    # multi-way greedy path.
    let run = "a".repeat(50_000) & " =b"
    for (p, f) in [
      ("(?i)[a-z]+=", {}),
      ("[a-z]+=", {rfIgnoreCase}),
      ("[a-z]+=", {rfSmartCase}),
      ("[\\w]+=", {rfIgnoreCase}),
      ("(?i)(?:[a-z]+\\s+){2,}=", {}),
      ("[a-z]++=", {rfIgnoreCase}),
      ("a++b", {rfIgnoreCase}),
      ("[0-9]++x", {rfIgnoreCase}),
      ("[a-z]++=", {rfSmartCase}),
      ("(?i)[a-z]++=", {}),
      ("[\\w]++=", {rfIgnoreCase}),
      ("[[:alpha:]]++=", {rfIgnoreCase}),
      ("[\\w]++=", {rfSmartCase}),
      ("[\\p{L}]++=", {rfIgnoreCase}),
    ]:
      check not search(run, re(p, f)).found
    let digits = "1".repeat(50_000) & " xb"
    check not search(digits, re("[0-9]+x", {rfIgnoreCase})).found
    let hit = "a".repeat(50_000) & " b="
    check search(hit, re("(?i)[a-z]+=")).boundaries[0] == Span(a: 50_001, b: 50_003)
    check search(hit, re("(?i)[a-z]*=")).boundaries[0] == Span(a: 50_001, b: 50_003)
    # The lead repeat visited again by an outer one: the run end is the
    # first visit's.
    let words = "ab " & "a".repeat(50_000) & "= ef gh ="
    check search(words, re("(?i)(?:[a-z]+\\s+){2,}=")).boundaries[0] ==
      Span(a: 50_005, b: 50_012)
    # ``*`` may be empty: the lone ``=`` matches.
    check search(run, re("(?i)[a-z]*=")).boundaries[0] == Span(a: 50_001, b: 50_002)
    let tail = "\n".repeat(20_000) & "Nul"
    check not search(tail, re("(?i:\\s*\\b(Empty|False|Nothing|Null|True)\\b)")).found

suite "auto-possessification":
  # A wrong rewrite drops matches silently, so each shape is pinned twice:
  # the kind the compiler left on the quantifier, and, where a wrong rewrite
  # would lose a give-back, the matches found.
  proc kinds(pattern: string, flags: RegexFlags = {}): seq[QuantKind] =
    ## Every quantifier's kind, outermost first.
    proc walk(node: Node, into: var seq[QuantKind]) =
      if node == nil:
        return
      if node.kind == nkQuantifier:
        into.add node.quantKind
      for child in node.childNodes:
        walk(child, into)

    walk(re(pattern, flags).ast, result)

  proc all(subject, pattern: string, flags: RegexFlags = {}): seq[string] =
    for m in findAll(subject, re(pattern, flags)):
      result.add captureText(m, 0, subject).get("")

  test "a follower that rejects the body possessifies the repeat":
    check kinds("(\\w+)\\s*=\\s*(\\w+)") ==
      @[qkPossessive, qkPossessive, qkPossessive, qkGreedy]
    check all("a = b, cc=dd", "(\\w+)\\s*=\\s*(\\w+)") == @["a = b", "cc=dd"]
    check kinds("[A-Za-z_][A-Za-z0-9_]*\\s*=") == @[qkPossessive, qkPossessive]
    check all("x1 = 2, _y=3", "[A-Za-z_][A-Za-z0-9_]*\\s*=") == @["x1 =", "_y="]

  test "a positive lookahead is the follower, not a node to walk past":
    check kinds("\\w+(?=\\()") == @[qkPossessive]
    check all("f(x) g y(", "\\w+(?=\\()") == @["f", "y"]

  test "a repeated body is followed by its next iteration or the exit":
    # ``(?:\w+\s+){3,}=``: ``\s+`` hands over to ``\w`` or ``=``.
    check kinds("(?:\\w+\\s+){3,}=") == @[qkGreedy, qkPossessive, qkPossessive]
    check all("aa bb cc =", "(?:\\w+\\s+){3,}=") == @["aa bb cc ="]
    check kinds("(?:\\w+\\s+){3,}") == @[qkGreedy, qkPossessive, qkGreedy]
    check all("aa bb cc dd ", "(?:\\w+\\s+){3,}") == @["aa bb cc dd "]
    check kinds("(?:\\w+\\s+){3,}\\s") == @[qkGreedy, qkPossessive, qkGreedy]
    check all("aa bb cc dd  x", "(?:\\w+\\s+){3,}\\s") == @["aa bb cc dd  "]
    check kinds("(?:\\w+,?)+x") == @[qkGreedy, qkGreedy, qkPossessive]
    check all("ab,cdx", "(?:\\w+,?)+x") == @["ab,cdx"]
    # An ``X?`` runs its body once, so only what follows the repeat follows it.
    check kinds("(?:x\\w+)?\\s") == @[qkGreedy, qkPossessive]
    check all("xab c", "(?:x\\w+)?\\s") == @["xab "]
    check kinds("(?:x\\w+)?x") == @[qkGreedy, qkGreedy]
    check all("xabx", "(?:x\\w+)?x") == @["xabx"]
    # A possessive iteration is atomic: its body's own end is all it has.
    check kinds("(?:\\w+=)++") == @[qkPossessive, qkPossessive]
    check kinds("(?:a\\w+)++") == @[qkPossessive, qkGreedy]

  test "nothing after the repeat proves nothing":
    check kinds("\\w+") == @[qkGreedy]
    check kinds("\\w+\\b") == @[qkGreedy] # zero-width, then nothing
    check kinds("(\\w+)\\s*") == @[qkGreedy, qkGreedy]
    # A give-back can reach the end through zero-width nodes alone: here
    # ``\b`` refuses the full run and passes after one give-back.
    check kinds("[0-9]*(?:F|f)?\\b") == @[qkGreedy, qkGreedy]
    check all("0.5em", "\\b[0-9]+\\.[0-9]*(F|f)?\\b") == @["0."]

  test "an end anchor requires what it requires before a character":
    # A give-back always leaves a character after it: there ``$`` and ``\\Z``
    # hold only before ``\\n``, and ``\\z`` never.
    check kinds("\\w+$") == @[qkPossessive]
    check all("ab\ncd", "\\w+$") == @["ab", "cd"]
    check kinds("\\w+\\Z") == @[qkPossessive]
    check kinds("\\w+\\z") == @[qkPossessive]
    check kinds("[^a]+\\z") == @[qkPossessive]
    check all("ba\nbb", "[^a]+\\z") == @["\nbb"]
    check kinds("\\s+$") == @[qkGreedy]
    check all("a \n\nb \n", "\\s+$") == @[" \n", " \n"]
    check kinds("\\w+(?=,|$)") == @[qkPossessive]
    check all("ab,cd", "\\w+(?=,|$)") == @["ab", "cd"]
    # The follow byte is read at give-backs, which ``\\n`` alone passes.
    check re("[^a]+$").ast.children[0].quantFollowByte == int16('\n')
    check all("b\nb\n", "[^a]+$") == @["b\nb\n"]
    check all("b\nbaa", "[^a]+$") == @["b"]

  test "a follower that shares a character is refused":
    check kinds("\\w+x") == @[qkGreedy]
    check all("aax", "\\w+x") == @["aax"] # the give-back this rewrite would lose
    check kinds("\\w+\\d") == @[qkGreedy]
    check kinds("\\d+\\w") == @[qkGreedy]
    check kinds("\\w+\\W") == @[qkGreedy] # a complement is claimed disjoint from nothing
    check kinds("[a-c]+[c-e]") == @[qkGreedy]
    check kinds("[a-c]+[d-e]") == @[qkPossessive]

  test "an optional follower is walked past, and joins the union":
    # ``x?`` may match empty, so ``=`` speaks too -- and ``x`` still counts.
    # ``x?`` is a repeat of its own, which ``=`` refuses just the same.
    check kinds("\\s+x?=") == @[qkPossessive, qkPossessive]
    check kinds("\\w+x?=") == @[qkGreedy, qkPossessive]
    check all("aax=", "\\w+x?=") == @["aax="]
    check kinds("\\w+x?x") == @[qkGreedy, qkGreedy]
    check all("aax", "\\w+x?x") == @["aax"]

  test "an inverted range follower is mandatory, not optional":
    # ``x{3,1}`` is ``x{1,3}`` possessive by then: mandatory, and it speaks
    # first, so ``\w+`` may not be told that ``=`` is all that follows.
    check kinds("\\w+x{3,1}=") == @[qkGreedy, qkPossessive]
    check all("aaxx=", "\\w+x{3,1}=") == @["aaxx="]
    check kinds("a+a{3,1}b") == @[qkGreedy, qkPossessive]
    check all("aaab", "a+a{3,1}b") == @["aaab"]
    check kinds("\\s+x{3,1}=") == @[qkPossessive, qkPossessive]
    # ``{2,0}`` is ``{0,2}``: optional, so ``=`` speaks too and ``x`` counts.
    check kinds("\\w+x{2,0}=") == @[qkGreedy, qkPossessive]
    check all("aax=", "\\w+x{2,0}=") == @["aax="]
    # ``{0,0}`` matches empty whatever else follows, so the walk reads past it
    # -- and ``x{0,0}`` is a repeat ``=`` refuses just the same.
    check kinds("\\s+x{0,0}=") == @[qkPossessive, qkPossessive]

  test "a zero-width follower only restricts, so the walk reads past it":
    check kinds("\\w+(?!x)=") == @[qkPossessive]
    check kinds("\\w+\\b=") == @[qkPossessive]
    check kinds("\\w+\\K=") == @[qkPossessive]
    check all("aa=b", "\\w+\\K=") == @["="]
    check kinds("\\w+(?!x)") == @[qkGreedy] # zero-width, then nothing
    check kinds("\\w+(?!x)\\w") == @[qkGreedy]

  test "an unstatable follower stops the walk":
    check kinds("(a)\\w+\\1") == @[qkGreedy] # a backreference names no set
    check kinds("(a)\\w+(?(1)a|b)") == @[qkGreedy]
    check kinds("\\w+\\X") == @[qkGreedy] # variable width, no fixed set
    check kinds("\\w+.") == @[qkGreedy] # ``.`` follows (?m) at match time

  test "case folding takes the pattern off the pass":
    # Folding widens every leaf, so no leaf under it states a set, and nothing
    # below an inline ``(?i)`` is rewritten.
    check kinds("(?i)\\w+=") == @[qkGreedy]
    check kinds("\\w+=", {rfIgnoreCase}) == @[qkGreedy]
    check kinds("(?i:\\w+=)") == @[qkGreedy]
    check kinds("(?i:a(?-i:\\w+=))") == @[qkGreedy]

  test "a switch that folds nothing is walked through":
    check kinds("(?m:\\w+=)") == @[qkPossessive]
    # ``(?I)`` alone only narrows a ``(?i)`` that is not there.
    check kinds("(?I:\\w+=)") == @[qkPossessive]
    check kinds("\\w+=", {rfIgnoreCaseAscii}) == @[qkPossessive]
    check kinds("(?x) \\w+ =") == @[qkPossessive]
    check kinds("(?x:\\w+)=") == @[qkPossessive]
    check kinds("\\w+(?x:=)") == @[qkPossessive]
    check kinds("\\w+(?W:\\s)") == @[qkPossessive]
    check all("ab=cd =", "(?x) \\w+ =") == @["ab="]
    check kinds("\\w+(?i:=)") == @[qkGreedy]
    check kinds("\\w+(?i:x)") == @[qkGreedy]
    check all("abX", "\\w+(?i:x)") == @["abX"]

  test "a group a call can run ends in what follows each place it runs":
    # A call returns to its own continuation, so the body's end holds what
    # follows the group where it is written and what follows every call.
    check kinds("(\\w+=)\\g<1>") == @[qkPossessive]
    check all("ab=cd=", "(\\w+=)\\g<1>") == @["ab=cd="]
    check kinds("(\\w+)=\\g<1>;") == @[qkPossessive]
    check all("ab=cd;", "(\\w+)=\\g<1>;") == @["ab=cd;"]
    check kinds("(\\w+)=\\g<1>x") == @[qkGreedy]
    check all("ab=cdx", "(\\w+)=\\g<1>x") == @["ab=cdx"]
    check kinds("(\\w+)x?=\\g<1>;") == @[qkGreedy, qkPossessive]
    check all("ax=b;", "(\\w+)x?=\\g<1>;") == @["ax=b;"]
    check kinds("(?<n>\\w+)=\\g<n>x") == @[qkGreedy]
    check kinds("(?<n>\\w+=)\\g<n>") == @[qkPossessive]
    # Neither an uncalled capture nor a ``(?:...)`` is a call's target.
    check kinds("(\\w+)=\\g<2>(x)") == @[qkPossessive]
    check kinds("(x)(?:\\w+)=\\g<1>") == @[qkPossessive]
    # A group inside a called one ends where the called one ends.
    check kinds("((?:\\w+))=\\g<1>x") == @[qkGreedy]
    check kinds("((\\w+))=\\g<1>;") == @[qkPossessive]
    # A call in a repeated body hands over to the next iteration or the exit.
    check kinds("(?<n>\\w+)(?:\\.\\g<n>)*\\s") == @[qkPossessive, qkGreedy]
    check all("a.b.c d", "(?<n>\\w+)(?:\\.\\g<n>)*\\s") == @["a.b.c "]
    check kinds("(?<n>\\w+)(?:\\.\\g<n>)*x") == @[qkGreedy, qkGreedy]
    check all("a.bx", "(?<n>\\w+)(?:\\.\\g<n>)*x") == @["a.bx"]
    # A call written left of a group widens its end after the walk has been
    # through its body, so the calls in the body are walked again.
    const late = "(?<b>x\\g<a>){0}=\\g<b>b;(?<a>y\\g<c>){0}(?<c>[ab]+){0}\\g<a>!"
    check kinds(late) == @[qkGreedy, qkGreedy, qkGreedy, qkGreedy]
    check all("=xyabb;ya!", late) == @["=xyabb;ya!"]
    # ``X{0}`` defines a group without running it where it is written.
    check kinds("(?<n>\\w+){0}\\g<n>=") == @[qkGreedy, qkPossessive]
    check all("ab=", "(?<n>\\w+){0}\\g<n>=") == @["ab="]
    check kinds("(?<n>\\w+){0}\\g<n>x") == @[qkGreedy, qkGreedy]
    # The whole pattern's end is unknown already, so ``\\g<0>`` adds nothing.
    check kinds("\\w+=(?:x\\g<0>)?") == @[qkPossessive, qkGreedy]
    check all("ab=xcd=", "\\w+=(?:x\\g<0>)?") == @["ab=xcd="]
    # A recursive call returns into its own body's continuation.
    check kinds("(<[a-z]+>|\\(\\g<1>\\))") == @[qkPossessive]
    check all("((<ab>))", "(<[a-z]+>|\\(\\g<1>\\))") == @["((<ab>))"]
    # A body runs under its own flags wherever it is called from, so a call
    # from inside ``(?i)`` reads it as written.
    check kinds("a+A|(?i:x\\g<0>)") == @[qkPossessive]
    check all("xaaA xaaa", "a+A|(?i:x\\g<0>)") == @["xaaA"]
    # But a call inside ``(?i)`` returns into a folding continuation, where
    # ``b`` takes ``B`` too, and the join must not say otherwise.
    check kinds("(?<n>B*){0}c(?i:\\g<n>b)") == @[qkGreedy, qkGreedy]
    check all("cBB", "(?<n>B*){0}c(?i:\\g<n>b)") == @["cBB"]
    check all("cBB", "(B*)c(?i:\\g<1>b)") == @["cBB"]
    check all("cBB", "(B*)c(?i)\\g<1>b") == @["cBB"]
    # A switch below ``(?i)`` that folds nothing leaves folding on.
    check all("cBB", "(?<n>[A-Z]*){0}c(?i:\\g<n>(?m:b))") == @["cBB"]
    check all("cxBB", "(?<n>B*){0}c(?i:x(?m:\\g<n>b))") == @["cxBB"]
    # A body written inside ``(?i)`` is walked again under it when a call to
    # its left widens its end.
    const foldLate = "\\g<n>!(?i:(?<n>\\g<m>b){0})(?<m>B*){0}"
    check kinds(foldLate) == @[qkGreedy, qkGreedy, qkGreedy]
    check all("BB!", foldLate) == @["BB!"]
    # Switching folding off again states the set once more.
    check kinds("(?<n>B*){0}c(?i:\\g<n>(?-i:b))") == @[qkGreedy, qkPossessive]
    check all("cBBb", "(?<n>B*){0}c(?i:\\g<n>(?-i:b))") == @["cBBb"]

  test "a bracket class states its ASCII bytes, and a family above them":
    check kinds("[_[:alnum:]]+\\s") == @[qkPossessive]
    check kinds("[_[:alpha:]][_[:alnum:]]*=") == @[qkPossessive]
    check kinds("[\\w$]+\\s") == @[qkPossessive]
    check kinds("[[:alpha:]]+[[:space:]]") == @[qkPossessive]
    check kinds("[[:digit:]]+\\s") == @[qkPossessive]
    check kinds("[[:alpha:]]+\\s", {rfAsciiPosix}) == @[qkPossessive]
    check all("héllo wörld\u3000x", "[[:alpha:]]+\\s") == @["héllo ", "wörld\u3000"]
    # The families claim word against space and digit against space only.
    check kinds("[[:alpha:]]+[[:digit:]]") == @[qkGreedy]
    check kinds("[[:punct:]]+\\s") == @[qkGreedy]
    check kinds("[é]+\\s") == @[qkGreedy]
    check kinds("[a-é]+\\s") == @[qkGreedy]
    check kinds("[[:alpha:]]+\\w") == @[qkGreedy]
    check all("ab1 cd", "[[:alpha:]]+\\w") == @["ab1", "cd"]
    # A negated class complements its exact ASCII bytes, and claims every
    # family above them.
    check kinds("\"[^\"]*\"") == @[qkPossessive]
    check all("\"ab\" \"\"", "\"[^\"]*\"") == @["\"ab\"", "\"\""]
    check kinds("[^a]+a") == @[qkPossessive]
    check kinds("[^a]+b") == @[qkGreedy]
    check all("bcb", "[^a]+b") == @["bcb"]
    check kinds("[^a]+\\s") == @[qkGreedy]
    check kinds("[^\\s]+\\s") == @[qkGreedy]
    check kinds("[^a]+[^b]") == @[qkGreedy]

  test "a POSIX class above U+007F stays in the family it is given":
    # What ``posixNonAscii`` claims; ``naOther`` claims nothing.  Only the
    # Unicode reading: the ASCII-only one takes nothing above U+007F.
    for cls in PosixClassName:
      let family = posixNonAscii(cls)
      if naOther in family:
        continue
      var stray = -1
      for cp in 0x80 .. 0x10FFFF:
        let r = Rune(cp)
        if matchPosixClass(r, cls, false) and
            not (
              (naWord in family and isWordChar(r, false)) or
              (naDigit in family and isDigitChar(r, false)) or
              (naSpace in family and isSpaceChar(r, false))
            ):
          stray = cp
          break
      checkpoint($cls)
      check stray == -1

  test "a body that is not one leaf is left alone":
    check kinds("(?:ab)+=") == @[qkGreedy]
    check kinds("(\\w)+=") == @[qkGreedy]
    check kinds("\\p{L}+=") == @[qkGreedy]
    check kinds(".+=") == @[qkGreedy]

  test "only a greedy repeat is rewritten":
    check kinds("\\w+?=") == @[qkLazy]
    check kinds("\\w*+=") == @[qkPossessive] # already possessive, untouched
    check kinds("\\w{3,1}=") == @[qkPossessive] # inverted, possessive already

  test "the rewrite reaches inside groups and alternation branches":
    check kinds("(?>\\w+=)") == @[qkPossessive]
    check kinds("(?=\\w+=)") == @[qkPossessive]
    check kinds("(?:\\w+=|\\s+;)") == @[qkPossessive, qkPossessive]
    check kinds("(?<name>\\s+)=") == @[qkPossessive]

  test "the rewritten repeat still drives the leading-run skip":
    # Which is what makes the rewrite pay rather than cost.
    check re("(\\w+)\\s*=").leadRun != nil
    check all("aaa bbb=", "(\\w+)\\s*=") == @["bbb="]

  test "no character is both a word character and a space":
    # What ``nonAsciiDisjoint`` claims and the ASCII sets do not settle.
    for cp in 0 .. 0x10FFFF:
      let r = Rune(cp)
      for asciiOnly in [false, true]:
        check not (isWordChar(r, asciiOnly) and isSpaceChar(r, asciiOnly))
        check not (isDigitChar(r, asciiOnly) and isSpaceChar(r, asciiOnly))

suite "sequence-run scan":
  # Pin the compiler bit and the matches.  A wrong fill consumes where
  # ``{0}`` must not, a wrong give-back disagrees with the general path,
  # and a stretch kept for the wrong buffer skips the 0x80 bail-out.
  proc seqOkOn(rx: Regex): bool =
    proc walk(node: Node): bool =
      if node == nil:
        return false
      if node.kind == nkQuantifier and node.quantSeqOk:
        return true
      for child in node.childNodes:
        if walk(child):
          return true
      false

    walk(rx.ast)

  proc seqOk(pattern: string): bool =
    seqOkOn(re(pattern))

  proc closeSeqRun(rx: Regex) =
    ## Force the general path: the matcher reads ``quantSeqOk`` on entry.
    proc walk(node: Node) =
      if node == nil:
        return
      if node.kind == nkQuantifier:
        node.quantSeqOk = false
      for child in node.childNodes:
        walk(child)

    walk(rx.ast)

  proc spans(subject: string, rx: Regex): seq[Span] =
    for m in findAll(subject, rx):
      result.add m.matchSpan

  proc general(subject, pattern: string): seq[Span] =
    let rx = re(pattern)
    closeSeqRun(rx)
    spans(subject, rx)

  test "the benchmark shape and an overlapping pair raise the bit":
    check seqOk("(?:\\w+\\s+){3,}")
    check seqOk("(?:[ab]+[bc]+)+")
    check seqOk("(?:\\w+\\s*){0}")
    check seqOk("(?:[ab]+[bc]+){0}")
    check not seqOk("\\w+")
    check not seqOk("(?:ab)+")

  test "a {0} sequence repeat matches empty, not one iteration":
    # The seq-run fill completes iteration 0 before reading qmax, so {0}
    # would consume a whole sequence where the general path leaves empty.
    check search("hello", re("(?:\\w+\\s*){0}")).matchSpan == 0 .. 0
    check not search("hello", re("^(?:\\w+\\s*){0}$")).found
    check search("", re("^(?:\\w+\\s*){0}$")).matchSpan == 0 .. 0
    check search("hello", re("(?:\\w+\\s*){0}hello")).matchSpan == 0 .. 5
    check search("abbc", re("(?:[ab]+[bc]+){0}")).matchSpan == 0 .. 0
    check not search("abbc", re("^(?:[ab]+[bc]+){0}$")).found

  test "an overlapping pair's give-backs match the general path":
    # ``[ab]`` and ``[bc]`` share ``b``, so markPossessive leaves both greedy.
    # ``{2,}`` on "aabbcc" has to hand ``b``s from the first iteration to the
    # second; ``(?=c)`` walks the same give-backs after the continuation
    # refuses the greedy fill.  An odometer yields a different accept set.
    check seqOk("(?:[ab]+[bc]+){2,}")
    check seqOk("(?:[ab]+[bc]+){2,}(?=c)")
    check seqOk("(?:[ab]+[bc]+)+c")
    let closed = re("(?:[ab]+[bc]+){2,}")
    check seqOkOn(closed)
    closeSeqRun(closed)
    check not seqOkOn(closed)
    check spans("aabbcc", closed) == @[Span(a: 0, b: 6)]
    check spans("aabbcc", re("(?:[ab]+[bc]+){2,}")) == @[Span(a: 0, b: 6)]
    check spans("aabbcc", re("(?:[ab]+[bc]+){2,}(?=c)")) == @[Span(a: 0, b: 5)]
    check spans("aabbcc", re("(?:[ab]+[bc]+)+c")) == @[Span(a: 0, b: 6)]
    check spans("abcc", re("(?:[ab]+[bc]+){2,}")).len == 0
    for (subject, pattern) in [
      ("aabbcc", "(?:[ab]+[bc]+){2,}"),
      ("aabbcc", "(?:[ab]+[bc]+){2,}(?=c)"),
      ("aabbcc", "(?:[ab]+[bc]+)+c"),
      ("aaabbbccc", "(?:[ab]+[bc]+){2,}"),
      ("aaabbbccc", "(?:[ab]+[bc]+){2,}(?=c)"),
      ("abbcabbc", "(?:[ab]+[bc]+[cd]+){2,}"),
      ("ababcc", "(?:[ab]+[bc]+){2,}c"),
    ]:
      check seqOk(pattern)
      check spans(subject, re(pattern)) == general(subject, pattern)

  test "a capture around the body holds the last iteration":
    # The run writes the span from the iteration ends it stores; a give-back
    # to no iteration at all puts back what the group held before.
    proc groups(subject: string, rx: Regex): seq[seq[Span]] =
      for start in 0 .. subject.len:
        let m = search(subject, rx, start)
        result.add(
          if m.found:
            m.boundaries
          else:
            @[]
        )

    check seqOk("(\\w+\\s+){3}\\w+\\(")
    check seqOk("(?<w>[ab]+[bc]+)+")
    # A capture over part of the body, or a repeat of the capture alone
    # around a body that is not a sequence of leaf runs, stays general.
    check not seqOk("(?:(\\w+)\\s+){3}")
    check not seqOk("(?:\\w+(\\s+)){3}")
    check search("aa bb cc dd(", re("(\\w+\\s+){3}\\w+\\(")).boundaries ==
      @[Span(a: 0, b: 12), Span(a: 6, b: 9)]
    # From 1 the iteration ``(c`` fails at the ``\(``; zero iterations leave
    # group 1 unset, not ``(c``'s span.
    check search("a(c", re("(.?[a-c]++)*\\("), 1).boundaries ==
      @[Span(a: 1, b: 2), UnsetSpan]
    for (subject, pattern) in [
      ("aa bb cc dd(", "(\\w+\\s+){3}\\w+\\("),
      ("a(c", "(.?[a-c]++)*\\("),
      ("aabbcc", "([ab]+[bc]+){2,}"),
      ("aabbcc", "([ab]+[bc]+){2,}(?=c)"),
      ("ababcc", "(?<n>[ab]+[bc]+)*c"),
      ("ababab", "([ab]+[bc]+)*ab"),
      ("ababx", "(?:([ab]+[bc]+){2}|\\1)+x"),
    ]:
      let rx = re(pattern)
      check seqOkOn(rx)
      let closed = re(pattern)
      closeSeqRun(closed)
      check groups(subject, rx) == groups(subject, closed)

  test "a capture asking for more than its span refuses the run":
    # A read of the group clears it on entry; a reference with a level needs
    # close records (history, or open order for ``\k<n+0>`` over two groups).
    # Either sends the repeat to the general path.
    privateAccess(MatchContext)
    for (subject, pattern, cap, closes) in [
      ("aa bb aa ", "(\\w+\\s+){2}\\1", 1, false),
      ("aa bb bb ", "(\\w+\\s+){2}\\1", 1, false),
      ("ab ab ab x", "(?:([ab]+\\s+){2}|\\1)+x", 1, false),
      ("aa bb bb ", "(\\w+\\s+){2}\\k<1+1>", 1, true),
      ("aa bb bb ", "(?<n>x)?(?<n>\\w+\\s+){2}\\k<n+0>", 2, true),
    ]:
      let rx = re(pattern)
      check seqOkOn(rx)
      check rx.opensUnset(cap)
      let ctx = newMatchContext()
      ctx.resetForRegex(subject, rx.unsafeAddr, 1_000_000, 100)
      check ctx.trackCloses == closes
      ctx.seqCacheCap = int32(cap)
      check ctx.seqRunCaptureRefused
      let closed = re(pattern)
      closeSeqRun(closed)
      for start in 0 .. subject.len:
        check search(subject, rx, start).boundaries ==
          search(subject, closed, start).boundaries

  test "a scan's seq-region does not survive a search of another subject":
    # A search of another subject on this ctx must drop the region, or the
    # 0x80 in the first subject is never re-read.
    let pattern = "(?:\\w+\\s+){3,}"
    let a = "xx yy zz !aa bb " & "\u00e9" & "cc dd ee "
    let b = "xx yy zz uu vv ww xx yy zz "
    let expected = @[Span(a: 0, b: 9), Span(a: 10, b: 27)]
    check seqOk(pattern)
    check general(a, pattern) == expected
    check spans(a, re(pattern)) == expected
    let rx = re(pattern)
    let ctx = newMatchContext()
    var sc = initMatchScanner(a)
    var m: Match
    check scanNext(sc, ctx, a, rx, m)
    var got = @[m.matchSpan]
    var other: Match
    check searchIntoCtx(ctx, b, rx, other)
    while scanNext(sc, ctx, a, rx, m):
      got.add m.matchSpan
    check got == expected

suite "required-byte region":
  # Bound the scan by the next required byte; pin the set and the matches.
  proc region(pattern: string, flags: RegexFlags = {}): RequiredByteInfo =
    re(pattern, flags).requiredByte

  proc asciiPrefix(pattern: string, flags: RegexFlags = {}): string =
    let r = region(pattern, flags)
    for b in 0'u8 .. 127'u8:
      if b in r.prefix:
        result.add char(b)

  proc all(subject, pattern: string, flags: RegexFlags = {}): seq[string] =
    for m in findAll(subject, re(pattern, flags)):
      result.add captureText(m, 0, subject).get("")

  test "the union holds everything a match consumes before the byte":
    let r = region("(\\w+)\\s*=\\s*(\\w+)")
    check r.valid and r.regionOk
    check r.byte == uint8('=')
    check uint8('a') in r.prefix and uint8('_') in r.prefix
    check uint8(' ') in r.prefix and uint8('\t') in r.prefix
    check uint8('=') notin r.prefix
    # Over-approximation only moves the region left.
    check 0xC3'u8 in r.prefix
    check all("a = b, cc=dd", "(\\w+)\\s*=\\s*(\\w+)") == @["a = b", "cc=dd"]
    check asciiPrefix("\\d+\\.\\d+") == "0123456789"
    check all("1.5 x 22.75", "\\d+\\.\\d+") == @["1.5", "22.75"]

  test "an optional or alternated prefix joins the union whole":
    # Nothing required, so all may precede the byte.
    check asciiPrefix("(?:ab)?c") == "ab"
    check all("abc xc", "(?:ab)?c") == @["abc", "c"]
    check asciiPrefix("(?:a|bc)+=") == "abc"
    check all("abc= x", "(?:a|bc)+=") == @["abc="]
    check uint8('.') in region("(?:\\w|\\.)+=").prefix

  test "a positive look-ahead gives the byte, and its own walk-back with it":
    # ``\s*`` lies between the look-ahead position and the ``=``.
    let r = region("\\w+(?=\\s*=)")
    check r.regionOk and r.byte == uint8('=')
    check uint8(' ') in r.prefix
    check all("key = value", "\\w+(?=\\s*=)") == @["key"]
    check all("a = b, cc=dd", "\\w+(?=\\s*=)") == @["a", "cc"]
    check region("\\w+(?=\\()").byte == uint8('(')
    check all("f(x) g y(", "\\w+(?=\\()") == @["f", "y"]
    # Negative forms and look-behinds state no byte.
    check not region("\\w+(?!=)").valid
    check not region("(?<==)\\w+").valid

  test "a consuming child's byte wins over a look-ahead's":
    # The look-ahead sits where the search already stands.
    check region("(?=a)(\\w+)+b").byte == uint8('b')
    check all("aaaaab x", "(?=a)(\\w+)+b") == @["aaaaab"]
    check search(repeat("a", 30), re("(?=a)(\\w+)+b")).found == false
    # Without one, the look-ahead's byte still stands.
    check region("(?=ab)\\w+").byte == uint8('a')

  test "a leaf the walk cannot state keeps the byte but not the region":
    # The presence test still runs; only the walk-back stands down.
    for p in [".+=", "\\p{L}+=", "(\\w+=)\\g<1>"]:
      let r = region(p)
      check r.valid
      check r.byte == uint8('=')
      check not r.regionOk

  test "a negated class walks back over its complement and every high byte":
    let r = region("[^a]+=")
    check r.valid
    check r.byte == uint8('=')
    check r.regionOk
    check all("b=c", "[^a]+=") == @["b="]
    check all("ab=c a\xC3\xA9==", "[^a]+=") == @["b=", "\xC3\xA9=="]

  test "under case folding a byte no other character folds to stays":
    # Compared byte for byte still, so the byte and its region stand; a
    # letter is no byte (notes/GREP_WORKLOAD.md §3.24).
    for (p, flags) in [("(?i)\\w+=", RegexFlags({})), ("\\w+=", {rfIgnoreCase})]:
      let r = re(p, flags).requiredByte
      check r.valid and r.regionOk
      check r.byte == uint8('=')
    check all("a=b K= \xE2\x84\xAA=", "(?i)[a-z]+=") == @["a=", "K=", "\xE2\x84\xAA="]
    check not region("(?i)\\w+k").valid
    check not region("\\w+k", {rfIgnoreCase}).valid
    # A leaf that may consume ASCII past its case closure gives no region.
    check not region("(?i)[\\w\xC3\x9F]+=").regionOk

  test "a zero-width node between the start and the byte is walked past":
    check region("\\w+\\K=").regionOk
    check all("aa=b", "\\w+\\K=") == @["="]
    check region("x(?<=x)=").byte == uint8('x')
    check all("x= y", "x(?<=x)=") == @["x="]

  test "a stop the decode chain does not bear out skips nothing":
    # Characters vs bytes: on malformed input the stop may fall inside a
    # character or on a consumed tail; it skips nothing.
    proc span(subject, pattern: string, start = 0): string =
      let m = search(subject, re(pattern), start)
      if m.found:
        $m.matchSpan.a & "," & $m.matchSpan.b
      else:
        "-"

    # ``F0`` declares four bytes, so the scan steps 0 -> 3 and never visits 2.
    check span("\xF0\xA9=", "\\t*=") == "-"
    check span("\xE0b=", "\\s*=") == "-"
    check span("\xA9\xC3c=\x80", "(?:ab)?c") == "-"
    # ``\w+`` consumes ``F0 A9 80 20`` whole, so refused ``20`` still precedes ``=``.
    check span("\x80\xF0\xA9\x80 =\xC3\x80", "\\w+=") == "1,6"
    check span("\xA9a=c\xC3 =", "\\w+\\K=", 2) == "6,7"
    check span("\xE0 \x80AAA=\x80Aa", "^\\w+=") == "0,7"
    check span("b\x80\xE0a=x=A \xE0", "(?:\\w(?=x))+") == "2,5"
    # Overlong ``E0 80 0A`` never classifies as ``0A``; the union sees the non-ASCII family.
    check span("\x80\xE0\x80\x0A=", "\\S=") == "1,5"
    check span(
      "\x3B\xF0\x9F\x98\x80 x\xE0\x80 \xC3\xA9=",
      "\\S{1,3}={1,3}(;|([0-9=]|[0-9=])){0,2}",
    ) == "6,13"

  test "a dense byte stands the region down without changing the answer":
    # Dense ``e``: the region stands down after ``RegionTrial``.
    var subject = ""
    for i in 1 .. 200:
      subject.add "the eel eats every egg\n"
    let got = all(subject, "\\w*e\\w*")
    check got.len == 1000
    check got[0 .. 4] == @["the", "eel", "eats", "every", "egg"]

suite "required literal":
  # What every match holds at or after the search start, tested before any
  # position is tried; pin what is taken and that the matches stay.
  proc lit(pattern: string): RequiredLiteral =
    re(pattern).requiredLit

  proc str(pattern: string): string =
    let r = lit(pattern)
    if r.kind == rlString:
      r.str
    else:
      "<" & $r.kind & ">"

  proc found(pattern, subject: string): string =
    let m = search(subject, re(pattern))
    if m.found:
      subject[m.boundaries[0].a ..< m.boundaries[0].b]
    else:
      "<none>"

  test "a string is taken from past what the first-byte scan cannot read":
    check str("(?:\\b|(?=\\W))(?<!\\w)typename(?!\\w)") == "typename"
    check found("(?:\\b|(?=\\W))(?<!\\w)typename(?!\\w)", "a typename b") == "typename"
    check str("\\w+abc") == "abc"
    # Literals in groups next to each other are one run in the subject.
    check str("x?(\\$)(foo)") == "$foo"
    check found("x?(\\$)(foo)", "a $foo") == "$foo"
    # Zero-width nodes consume nothing, so the run goes on past them.
    check str("\\w+ab\\bcd") == "abcd"
    # The longest wins.
    check str("\\w+ab\\w+cde") == "cde"
    # A repeat's first iteration follows what precedes it; the next one does
    # not follow the first.
    check str("\\w+ab(?:cd)+") == "abcd"
    check str("\\w+(?:ab)+cde") == "cde"
    # A look-ahead's body follows the run, and the match resumes before it.
    check str("\\w+ab(?=cd)\\w") == "abcd"
    check str("\\w+ab(?=c)de") == "abde"

  test "nothing behind the start or under a negation counts":
    check lit("(?<=abc)\\w+").kind == rlNone
    check lit("(?<!abc)\\w+").kind == rlNone
    check lit("(?!abc)\\w+").kind == rlNone
    check lit("\\w+(?:abc)?").kind == rlNone
    check lit("\\w+(?:ab|.)").kind == rlNone
    check lit("(x)?.(?(1)ab|ab)").kind == rlNone
    # A positive look-ahead reads at or after the start.
    check str("\\w+(?=ab)") == "ab"

  test "what a look-ahead reads at the start stays":
    # The scan's byte comes from the look-ahead alone, or from what the
    # match consumes: either way one ``memmem`` for ``enum`` turns a line
    # away, where the scan would try every ``e`` in it.
    check str("(?=enum\\b)") == "enum"
    check str("(?=enum\\b)\\w+") == "enum"
    check str("\\b(?=enum\\b)\\w+") == "enum"
    check found("\\b(?=enum\\b)\\w+", "an enum") == "enum"
    check found("(?=enum\\b)\\w+", "enumerate") == "<none>"
    # A byte no rarer than the scan's own adds nothing to it.
    check lit("(?=e)\\w+").kind == rlNone

  test "an item the scan already looks for is left to it":
    # The first-byte scan lands on ``abc`` anyway; the presence test would
    # read the subject twice.
    check lit("abc").kind == rlNone
    check lit("(?<!\\w)typename").kind == rlNone
    # ``requiredByte`` already tests ``=``.
    check lit("(\\w+)\\s*=").kind == rlNone
    # One start to try: the attempt costs less than reading the subject.
    check lit("\\A\\w+cd").kind == rlNone
    check lit("\\G\\w+cd").kind == rlNone
    check lit("\\w+cd\\Z").kind == rlNone
    check str("^\\w+cd") == "cd"
    # A set no rarer than the scan's own byte adds nothing to it.
    check lit("\\{a|\\{b").kind == rlNone
    check lit("\\$\\w+\\}").kind == rlNone
    check str("\\s\\w+\\}\\w+\\]") == "]"

  test "a folded letter stands for every character that can match it":
    let s = lit("\\w+(?i)ss")
    check s.kind == rlSet
    # ``ſ`` (C5), ``ß`` (C3), ``ẞ`` (E1), ``ﬅ``/``ﬆ`` (EF).
    # The overlong forms the decode reads as these lead with E0 and F0.
    check s.set ==
      {uint8('s'), uint8('S'), 0xC3'u8, 0xC5'u8, 0xE1'u8, 0xEF'u8, 0xE0'u8, 0xF0'u8}
    check lit("\\w+(?i)k").set == {uint8('k'), uint8('K'), 0xE2'u8, 0xF0'u8}
    for (p, subject) in [
      ("(?i)\\d+ss", "12ß"),
      ("(?i)\\d+ss", "12ẞ"),
      ("(?i)\\d+s", "1ſ"),
      ("(?i)\\d+k", "1K"),
      ("(?i)\\d+fi", "1ﬁ"),
      ("(?i)\\d+st", "1ﬆ"),
      ("(?i)\\d+ffi", "1ﬃ"),
      ("(?i)\\d+s", "1\xE0\x85\xBF"),
      ("(?i)\\d+k", "1\xF0\x82\x84\xAA"),
    ]:
      check found(p, subject) == subject
    # A character no fold reaches stays its own byte, string and all.
    check str("(?i)([a-z0-9_\\x{7f}-\\x{10ffff}\\\\]+)(\\[\\])") == "[]"
    check found("(?i)([a-z0-9_\\x{7f}-\\x{10ffff}\\\\]+)(\\[\\])", "int A[]") == "A[]"

  test "an alternation states one byte of each branch":
    let r = lit("\\s(?:struct|class|union)\\b")
    check r.kind == rlSet
    check uint8('$') notin r.set
    check found("\\s(?:struct|class|union)\\b", "a union") == " union"
    check lit("\\s(?:struct|.)").kind == rlNone

  test "a class or a type states the bytes its character can begin with":
    # Oniguruma's map takes ``[a-zA-Z_]`` here and turns a line of ``/****/``
    # away untried.  Tried, every start costs time exponential in the stars:
    # the step limit, at the default, ends the search with an error.
    const banner = "(?:[&*](?:(?<=\\W)|(?=\\W)))*[a-zA-Z_]"
    check lit(banner).kind == rlSet
    check lit(banner).set ==
      {uint8('A') .. uint8('Z'), uint8('a') .. uint8('z'), uint8('_')}
    check found(banner, "/" & repeat('*', 76) & "/") == "<none>"
    check found(banner, "/**/ x") == "x"
    # Past an optional prefix, and in a branch.
    check lit("x?[<>]").set == {uint8('<'), uint8('>')}
    check found("x?[<>]", "a < b") == "<"
    check lit("\\s(?:[<>]|=>)").set == {uint8('<'), uint8('='), uint8('>')}
    # What opens every match is left to the first-byte scan.
    check lit("[a-z]+\\d").kind == rlSet
    check uint8('a') notin lit("[a-z]+\\d").set
    # ``.`` may begin with any byte, and a folded class with a member above
    # U+007F gives up: neither states anything.
    check lit("\\s.").kind == rlNone
    check lit("\\s(?i)[é]").kind == rlNone

  test "a set weighs what its bytes weigh":
    # [setWeight] counts a word at a time against ``WeightSteps`` at run time
    # and adds byte by byte where a constant is built, and the two are
    # compared: ``FoldedWeight`` against what the walk weighs.
    var bs: set[uint8]
    var sum = 0
    var wrong: seq[int]
    for b in 0 .. 255:
      bs.incl uint8(b)
      sum += ByteWeight[b]
      if setWeight(bs) != sum or setWeight({uint8(b)}) != ByteWeight[b]:
        wrong.add b
    for c in 0 .. 127:
      if setWeight(FoldedLeadBytes[c]) != FoldedWeight[c]:
        wrong.add 1000 + c
    check wrong.len == 0

  test "an alternation keeps its literals where its classes join likelier":
    # Each branch's least likely set is its class, and those join into
    # ``{u, U, b, B, r}``, likelier than the ``r`` every branch holds.
    check str("\\s(?:[uU]r|[bB]r|r[bB]?)") == "r"

  test "what a class states never turns a match away":
    # Every search runs twice, the second time with the required literal
    # cleared, over classes and types under the flags that change what they
    # match, and over folds, separators and malformed bytes.
    const leaves = [
      "[a-z]", "[A-Z_]", "[sk]", "[ß]", "[ﬁ]", "[é]", "[^a]", "[^\\x00-\\x7f]",
      "[\\x{7f}-\\x{10ffff}]", "[\\x{80}-\\x{10ffff}]", "[[:alpha:]]", "[[:^word:]]",
      "[\\w&&[^\\d]]", "\\p{Lu}", "\\P{L}", "[\\p{Zs}]", "\\w", "\\W", "\\d", "\\D",
      "\\s", "\\S", "\\h", "\\H", ".", "\\O", "\\R", "\\N", "\\X",
    ]
    const scopes =
      ["", "(?i)", "(?iI)", "(?W)", "(?iW)", "(?D)", "(?S)", "(?P)", "(?m)"]
    # A match that may open with ``.`` gives the first-byte scan nothing to
    # look for, so whatever the leaf states is taken, the likeliest sets too;
    # behind ``\d``, only a set rarer than the digits the scan looks for.
    const shapes =
      ["(?:\\d|.)$1", "\\d$1", ".(?:$1|=>)", ".(?=$1)", "(?:.|y)$1+x?", ".(?:q|$1)\\d?"]
    const tails = [
      "a", "A", "k", "K", "\xE2\x84\xAA", "s", "S", "\xC5\xBF", "ss", "\xC3\x9F",
      "\xE1\xBA\x9E", "fi", "\xEF\xAC\x81", "\xC3\xA9", "\xC3\x89", " ", "\t", "\n",
      "\r\n", "\xC2\x85", "\xC2\xA0", "\xE3\x80\x80", "\xE2\x80\xA8", "_", "-", "0",
      "f", "\xFF", "\x80", "\xC1\xB3", "\xE0\x81\xB3", "\xC5?", "=>", "",
    ]

    proc answer(subject: string, r: Regex): string =
      try:
        let m = search(subject, r)
        let b = searchBackward(subject, r, start = subject.len)
        (if m.found: $m.boundaries else: "none") & " / " &
          (if b.found: $b.boundaries else: "none")
      except RegexError as e:
        "error: " & e.msg

    proc differences(stated: var int): seq[string] =
      privateAccess(Regex)
      for scope in scopes:
        for shape in shapes:
          for leaf in leaves:
            let pattern = scope & shape % leaf
            let on = re(pattern)
            var off = on
            off.requiredLit = RequiredLiteral()
            if shape == shapes[0] and on.requiredLit.kind != rlNone:
              inc stated
            for tail in tails:
              for subject in ["1" & tail, "1" & tail & "x", "y" & tail]:
                let (a, b) = (answer(subject, on), answer(subject, off))
                if a != b:
                  result.add pattern & " on " & subject.escape & ": " & a & " / " & b

    var stated = 0
    let found = differences(stated)
    check found.len == 0
    for d in found[0 ..< min(found.len, 5)]:
      echo d
    # About 200 of the 261: all but ``.``, ``\O``, ``\X`` and what (?i) gives up on.
    check stated >= 190

  test "the subject is read for the literal once per scan":
    # The ``z`` stands far past every match; a scan does not walk to it again
    # for each one.
    let subject = repeat("a ", 2000) & "z"
    var n = 0
    for m in findAll(subject, re("a(?=.*z)")):
      inc n
    check n == 2000
    check found("a(?=.*z)", "aa") == "<none>"

  test "a scan past the last occurrence ends without trying the rest":
    # Each start past the ``x`` found last reads on to the next one, and the
    # one past the last ``x`` ends the scan.
    let rx = re("\\d(?i)x")
    check lit("\\d(?i)x").kind == rlSet
    var got: seq[string]
    for m in findAll("1x 2X 3x 4 5 6", rx):
      got.add captureText(m, 0, "1x 2X 3x 4 5 6").get("")
    check got == @["1x", "2X", "3x"]
    # Another subject searched through the same context mid-scan does not
    # answer for the first one.
    let a = "1x 2x 9 9x"
    let b = "9"
    let ctx = newMatchContext()
    var sc = initMatchScanner(a)
    var m: Match
    check scanNext(sc, ctx, a, rx, m)
    var spans = @[m.matchSpan]
    var other: Match
    check not searchIntoCtx(ctx, b, rx, other)
    while scanNext(sc, ctx, a, rx, m):
      spans.add m.matchSpan
    check spans == @[Span(a: 0, b: 2), Span(a: 3, b: 5), Span(a: 8, b: 10)]

  test "a scan past the occurrence it holds finds the next one":
    # Past the occurrence it holds a string is read forward from the start,
    # a byte set back from the end; the occurrences here lie far apart and
    # close to both ends.
    var subject = repeat('.', 20_000)
    let at = [10, 5_000, 12_000, 15_900, 17_000, 19_990]
    for p in at:
      subject[p] = '1'
      subject[p + 1 .. p + 4] = "€u"
    for (pattern, kind) in [("\\d€u", rlString), ("\\d(?i)€u", rlSet)]:
      check lit(pattern).kind == kind
      var starts: seq[int]
      for m in findAll(subject, re(pattern)):
        starts.add m.boundaries[0].a
      check starts == @at

  test "a scan reads its refusal from the subject, not from what it noted":
    # The scanner does not tell a subject rewritten in place apart; the bytes
    # it then reads decide, and the last ``x`` noted before does not.
    let rx = re("\\d(?i)x")
    var s = "1x 2x " & repeat(' ', 6)
    let ctx = newMatchContext()
    var sc = initMatchScanner(s)
    var m: Match
    check scanNext(sc, ctx, s, rx, m)
    check scanNext(sc, ctx, s, rx, m)
    check m.matchSpan == Span(a: 3, b: 5)
    let data = cast[pointer](addr s[0])
    s[8] = '3'
    s[9] = 'x'
    check cast[pointer](addr s[0]) == data
    check scanNext(sc, ctx, s, rx, m)
    check m.matchSpan == Span(a: 8, b: 10)
    check not scanNext(sc, ctx, s, rx, m)

  test "a string is found past places that hold only its least likely byte":
    # The search looks for the string's least likely byte, ``.`` here, and
    # compares the string around the first few places that hold it; the rest
    # of the subject is left to ``memmem``.
    check str("\\d+eg\\.") == "eg."
    check lit("\\d+eg\\.").at == 2
    check found("\\d+eg\\.", "1. 2. 3. 4. 5. 6. 7eg.") == "7eg."
    check found("\\d+eg\\.", "1. 2. 3eg.") == "3eg."
    check found("\\d+eg\\.", "1. 2. 3eg") == "<none>"
    check found("\\d+eg\\.", "1. 2. 3. 4. 5. 6. 7eg") == "<none>"
    check found("\\d+eg\\.", ".1eg.") == "1eg."

  test "a held occurrence answers only while the bytes still hold it":
    # Any search through a context looks first where the literal was found
    # last in the same buffer, and compares it there: the buffer may have
    # been rewritten in place since.  The attempts this lets through would
    # run out of steps, so a stale answer raises.
    let rx = re("(a+)+€u")
    check str("(a+)+€u") == "€u"
    var s = repeat('a', 30) & "€u"
    let ctx = newMatchContext()
    var m: Match
    check searchIntoCtx(ctx, s, rx, m, stepLimit = 10_000)
    s[^1] = 'v'
    check not searchIntoCtx(ctx, s, rx, m, stepLimit = 10_000)
    check not searchBackwardIntoCtx(ctx, s, rx, m, stepLimit = 10_000)
    s[^1] = 'u'
    check searchBackwardIntoCtx(ctx, s, rx, m, stepLimit = 10_000)
    s[^1] = 'v'
    check not searchBackwardIntoCtx(ctx, s, rx, m, stepLimit = 10_000)
    check not searchIntoCtx(ctx, s, rx, m, start = 5, stepLimit = 10_000)

  test "a backward search reads the whole subject":
    # The match starts before ``start`` and ends past it.
    let m = searchBackward("xaayz", re("x\\w*yz"), start = 1)
    check m.found and m.boundaries[0] == Span(a: 0, b: 5)
    check not searchBackward("xaay", re("x\\w*yz"), start = 1).found

suite "inverted range normalisation":
  # ``{n,m}`` with ``n > m`` is Oniguruma's spelling for the swapped range
  # taken possessively.  The compiler rewrites it once, so everything below
  # reads the bounds and the kind as written -- pin both the rewritten node
  # and the matches, since a wrong rewrite changes what the pattern means.
  proc quant(pattern: string, flags: RegexFlags = {}): Node =
    proc walk(node: Node): Node =
      if node == nil:
        return nil
      if node.kind == nkQuantifier:
        return node
      for child in node.childNodes:
        let q = walk(child)
        if q != nil:
          return q
      nil

    walk(re(pattern, flags).ast)

  proc shape(pattern: string, flags: RegexFlags = {}): (int, int, QuantKind) =
    let q = quant(pattern, flags)
    (q.quantMin, q.quantMax, q.quantKind)

  proc shapes(pattern: string, flags: RegexFlags = {}): seq[(int, int, QuantKind)] =
    ## Every quantifier's bounds and kind, outermost first.
    proc walk(node: Node, into: var seq[(int, int, QuantKind)]) =
      if node == nil:
        return
      if node.kind == nkQuantifier:
        into.add (node.quantMin, node.quantMax, node.quantKind)
      for child in node.childNodes:
        walk(child, into)

    walk(re(pattern, flags).ast, result)

  proc atomicRepeat(pattern: string, flags: RegexFlags = {}): bool =
    ## Whether the outermost quantifier sits under an atomic group of its own.
    proc walk(node: Node): bool =
      if node == nil:
        return false
      if node.kind == nkAtomicGroup and node.atomicBody != nil and
          node.atomicBody.kind == nkQuantifier:
        return true
      if node.kind == nkQuantifier:
        return false # a bare repeat came first
      for child in node.childNodes:
        if walk(child):
          return true
      false

    walk(re(pattern, flags).ast)

  test "an inverted range is rewritten into the possessive swapped range":
    check shape("a{3,1}") == (1, 3, qkPossessive)
    check shape("a{2,0}") == (0, 2, qkPossessive)
    check not atomicRepeat("a{3,1}") # up to one rep the loop is enough

  test "a swapped minimum above one is spelled out as atomic greedy":
    # Possessive is atomic around greedy, and the two part only when the
    # minimum needs the body to give characters back.  The possessive loop
    # takes each iteration's first match and keeps it, so that minimum is
    # matched the long way instead -- see ``normaliseInvertedRanges``.
    check atomicRepeat("a{3,2}")
    check shape("a{3,2}") == (2, 3, qkGreedy)
    # Still atomic: the repeat as a whole gives nothing back afterwards.
    check not search("aaa", re("a{3,2}a")).found

  test "the swapped minimum may split the body to reach itself":
    # ``(?:a+){4,2}`` takes ``"aaa"`` then ``"a"``: two reps, the minimum.
    check search("aaaa", re("(?:a+){4,2}$")).matchSpan == 0 .. 4
    check search("aaaa", re("(?:.a*){3,2}\\b")).matchSpan == 0 .. 4
    check search("aaab", re("a(?:a*a){3,2}")).matchSpan == 0 .. 3
    block:
      let m = search("aaaa", re("((a|)a){5,4}\\b"))
      check m.matchSpan == 0 .. 4
      check m.captureSpan(1) == 3 .. 4
      check m.captureSpan(2) == 3 .. 3
    block:
      let m = search("aaaa", re("(a+a*|b){4,2}"))
      check m.matchSpan == 0 .. 4
      check m.captureSpan(1) == 3 .. 4

  test "a suffix on an inverted range chains onto it":
    # ``?`` and ``+`` after ``{3,1}`` parse as a quantifier of their own, so
    # the rewritten range keeps the kind the bounds gave it.
    check shapes("a{3,1}?") == @[(0, 1, qkGreedy), (1, 3, qkPossessive)]
    check shapes("a{3,1}+") == @[(1, -1, qkGreedy), (1, 3, qkPossessive)]
    check shapes("a{1,3}?") == @[(1, 3, qkLazy)] # not inverted: plain lazy

  test "a range that is not inverted is left as written":
    check shape("a{1,3}") == (1, 3, qkGreedy)
    # A literal body would be written out by ``tuneRepeats``, so this one asks
    # a class instead; ``{3,3}`` is the shape under test either way.
    check shape("[a]{3,3}") == (3, 3, qkGreedy)
    check shape("a{3,}") == (3, -1, qkGreedy) # open-ended, so never inverted
    check shape("a{3,}?") == (3, -1, qkLazy)

  test "the rewrite runs where auto-possessification does not":
    # ``annotateContinuations`` does not run under case folding and does not
    # rewrite under ``\g<...>``; this pass is about what the range means, so
    # it runs regardless.
    check shape("a{3,1}", {rfIgnoreCase}) == (1, 3, qkPossessive)
    check shape("(?i)a{3,1}") == (1, 3, qkPossessive)
    check shape("(x{3,1})\\g<1>") == (1, 3, qkPossessive)

  test "the rewrite reaches every body a quantifier can sit in":
    check shape("(?:a{3,1})") == (1, 3, qkPossessive)
    check shape("(a{3,1})") == (1, 3, qkPossessive)
    check shape("(?=a{3,1})") == (1, 3, qkPossessive)
    check shape("(?>a{3,1})") == (1, 3, qkPossessive)
    check shape("b|a{3,1}") == (1, 3, qkPossessive)

  test "the rewritten range takes its characters without giving them back":
    # Which is what ``{3,1}`` meant all along -- ``a{1,3}`` would give one up.
    check not search("aaa", re("a{3,1}a")).found
    check search("aaa", re("a{1,3}a")).matchSpan == 0 .. 3
    check search("aaa", re("a{3,1}")).matchSpan == 0 .. 3

  test "the swapped minimum is what the match requires":
    check search("aab", re("a{3,2}b")).matchSpan == 0 .. 3
    check search("aaab", re("a{3,2}b")).matchSpan == 0 .. 4
    check not search("b", re("a{3,2}b")).found # two ``a`` are still mandatory
    check search("y", re("x{2,0}y")).matchSpan == 0 .. 1 # ``{0,2}``: none are

  test "a body that matches empty satisfies the swapped minimum":
    # Repeating an empty match would stay empty, so one such iteration answers
    # every rep the minimum still wants -- as ``(?:x?){3,}`` already has it.
    check search("b", re("(?:x?){3,2}")).matchSpan == 0 .. 0
    check search("", re("a?{3,2}")).matchSpan == 0 .. 0
    check search("", re("(?:){5,2}")).matchSpan == 0 .. 0
    # The empty iteration's captures are what the match reports.
    block:
      let m = search("", re("(x*){3,2}"))
      check m.matchSpan == 0 .. 0
      check m.captureSpan(1) == 0 .. 0
    block:
      let m = search("", re("(?:(x)|(y?)){3,2}"))
      check m.matchSpan == 0 .. 0
      check m.captureSpan(1).a < 0
      check m.captureSpan(2) == 0 .. 0
    # A body that can consume still takes what it can before going empty.
    check search("aab", re("(a*){5,2}b")).matchSpan == 0 .. 3
    check search("ac", re("(?:a|){4,2}c")).matchSpan == 0 .. 2

suite "repeat tuning":
  # A repeat over a repeat collapses, and an exact repeat of a literal is
  # written out -- both the way Oniguruma does it, and both identities on
  # their own.  What they are for is the shape the look-behind reduction
  # reads afterwards, so pin the compiled shape and the matches together.
  proc shapes(pattern: string, flags: RegexFlags = {}): seq[(int, int, QuantKind)] =
    ## Every quantifier's bounds and kind, outermost first.
    proc walk(node: Node, into: var seq[(int, int, QuantKind)]) =
      if node == nil:
        return
      if node.kind == nkQuantifier:
        into.add (node.quantMin, node.quantMax, node.quantKind)
      for child in node.childNodes:
        walk(child, into)

    walk(re(pattern, flags).ast, result)

  test "a nested pair collapses to the one repeat that means the same":
    check shapes("(?:a*)*") == @[(0, -1, qkGreedy)]
    check shapes("(?:a*)+") == @[(0, -1, qkGreedy)]
    check shapes("(?:a?)+") == @[(0, -1, qkGreedy)]
    check shapes("(?:a+)?") == @[(0, -1, qkGreedy)]
    check shapes("(?:a+)+") == @[(1, -1, qkGreedy)]
    check shapes("(?:a?)?") == @[(0, 1, qkGreedy)]
    check shapes("(?:a+?)*?") == @[(0, -1, qkLazy)]
    check shapes("(?:a*?)*") == @[(0, -1, qkLazy)]
    # Three deep is two collapses, innermost first.
    check shapes("(?:(?:a*)*)*") == @[(0, -1, qkGreedy)]

  test "every reduce-table cell collapses to its rule":
    # The six ``??`` cells are pinned in their own test; the other twenty
    # cells of the 6x6 table are pinned here. Each pair becomes the shape
    # its cell dictates, so a mistranscribed cell changes one of these.
    # Inner ``?`` row: the three cells the first test leaves out.
    check shapes("(?:a?)*") == @[(0, -1, qkGreedy)] # raStar
    check shapes("(?:a?)??") == @[(0, 1, qkLazy)] # raLazyOpt
    check shapes("(?:a?)*?") == @[(0, -1, qkLazy)] # raLazyStar
    # Inner ``*`` row.
    check shapes("(?:a*)?") == @[(0, -1, qkGreedy)] # raDel
    check shapes("(?:a*)*?") == @[(0, 1, qkLazy), (1, -1, qkGreedy)] # raPlusLazyOpt
    check shapes("(?:a*)+?") == @[(0, -1, qkGreedy)] # raDel
    # Inner ``+`` row.
    check shapes("(?:a+)*") == @[(0, -1, qkGreedy)] # raStar
    check shapes("(?:a+)??") == @[(0, 1, qkLazy), (1, -1, qkGreedy)] # raAsIs
    check shapes("(?:a+)*?") == @[(0, 1, qkLazy), (1, -1, qkGreedy)] # raPlusLazyOpt
    check shapes("(?:a+)+?") == @[(1, -1, qkGreedy)] # raDel
    # Inner ``*?`` row: every cell keeps the inner ``*?``.
    check shapes("(?:a*?)?") == @[(0, -1, qkLazy)] # raDel
    check shapes("(?:a*?)+") == @[(0, -1, qkLazy)] # raDel
    check shapes("(?:a*?)??") == @[(0, -1, qkLazy)] # raDel
    check shapes("(?:a*?)*?") == @[(0, -1, qkLazy)] # raDel
    check shapes("(?:a*?)+?") == @[(0, -1, qkLazy)] # raDel
    # Inner ``+?`` row.
    check shapes("(?:a+?)?") == @[(0, 1, qkGreedy), (1, -1, qkLazy)] # raAsIs
    check shapes("(?:a+?)*") == @[(0, -1, qkGreedy)] # raStar
    check shapes("(?:a+?)+") == @[(1, -1, qkGreedy)] # raPlus
    check shapes("(?:a+?)??") == @[(0, -1, qkLazy)] # raLazyStar
    check shapes("(?:a+?)+?") == @[(1, -1, qkLazy)] # raDel

  test "the two rules that do not flatten the pair":
    # ``(?:X*)??`` is ``(?:X+)??``: the outer repeat still owns the choice of
    # taking nothing at all, so the inner one may as well take something.
    check shapes("(?:a*)??") == @[(0, 1, qkLazy), (1, -1, qkGreedy)]
    # And one pair Oniguruma leaves exactly as written.
    check shapes("(?:a?)+?") == @[(1, -1, qkLazy), (0, 1, qkGreedy)]
    check search("aab", re("(?:a*)??b")).matchSpan == 0 .. 3
    check search("aab", re("(?:a?)+?b")).matchSpan == 0 .. 3

  test "a capture or a possessive stops the collapse":
    # ``(a*)*`` and ``a*`` do not write the same group, and a possessive is an
    # atomic group in Oniguruma, so neither pair is one the table reads.
    check shapes("(a*)*") == @[(0, -1, qkGreedy), (0, -1, qkGreedy)]
    check shapes("(?:a*+)*") == @[(0, -1, qkGreedy), (0, -1, qkPossessive)]
    check shapes("(?:a*)*+") == @[(0, -1, qkPossessive), (0, -1, qkGreedy)]
    # The group is left holding the empty last iteration, as in Oniguruma.
    check search("aaa", re("(a*)*")).captureSpan(1) == 3 .. 3

  test "two exact counts multiply":
    check re("(?:a{2}){3}").ast.bytes == "aaaaaa"
    check shapes("(?:[ab]{2}){3}") == @[(6, 6, qkGreedy)]
    check search("ababab", re("(?:a{2}){3}")).found == false
    check search("aaaaaa", re("(?:a{2}){3}")).matchSpan == 0 .. 6
    # A product past what the parser will spell stays the pair it was written
    # as, which matches the same text.
    check shapes("(?:a{1000}){1000}") ==
      @[(1000, 1000, qkGreedy), (1000, 1000, qkGreedy)]

  test "an unbounded inner repeat pins a counted outer one to its minimum":
    # Every iteration after the first matches empty, so the count above the
    # minimum buys nothing.
    check shapes("(?:[ab]*){2,4}") == @[(2, 2, qkGreedy), (0, -1, qkGreedy)]
    check shapes("(?:[ab]*){0,4}") == @[(0, 1, qkGreedy), (0, -1, qkGreedy)]
    check shapes("(?:[ab]+){3,5}") == @[(3, 3, qkGreedy), (1, -1, qkGreedy)]

  test "a repeat of one is its body, as Oniguruma parses it":
    # ``x{1,1} ==> x`` in ``prs_exp``: no such node is left, so a repeat
    # around one takes the body, and collapses with it where that is a
    # repeat too.
    check shapes("(?:a*){1}+") == @[(0, -1, qkGreedy)]
    check shapes("(?:a){1}*") == @[(0, -1, qkGreedy)]
    check shapes("(?:a{1,1}?)+") == @[(1, -1, qkGreedy)]
    check shapes("(a){1}+") == @[(1, -1, qkGreedy)]
    check shapes("(?:a*){1}") == @[(0, -1, qkGreedy)]
    check shapes("a{1}") == newSeq[(int, int, QuantKind)]()
    check search("aaa", re("(?:a*){1}+")).matchSpan == 0 .. 3
    check search("aab", re("(a){1}+b")).captureSpan(1) == 1 .. 2

  test "a lazy-optional inner collapses for every outer":
    # The ``??`` row of the table, all six cells. Each pair becomes a lazy
    # repeat: ``raDel`` keeps the inner ``??``, every other cell becomes
    # ``*?``. A mistranscribed cell changes one of these shapes.
    check shapes("(?:a??)?") == @[(0, 1, qkLazy)]
    check shapes("(?:a??)*") == @[(0, -1, qkLazy)]
    check shapes("(?:a??)+") == @[(0, -1, qkLazy)]
    check shapes("(?:a??)??") == @[(0, 1, qkLazy)]
    check shapes("(?:a??)*?") == @[(0, -1, qkLazy)]
    check shapes("(?:a??)+?") == @[(0, -1, qkLazy)]
    # Every span below is libonig 6.9.10's.
    check search("aab", re("(?:a??)*b")).matchSpan == 0 .. 3
    check search("aab", re("(?:a??)+b")).matchSpan == 0 .. 3
    check search("aab", re("(?:a??)??b")).matchSpan == 1 .. 3
    check search("aab", re("(?:a??)?b")).matchSpan == 1 .. 3
    check search("aab", re("(?:a??)*?b")).matchSpan == 0 .. 3
    check search("aab", re("(?:a??)+?b")).matchSpan == 0 .. 3

  test "only a greedy outer over an unbounded greedy inner pins the count":
    # The rule beside the table fires for ``*``/``+`` inside with a greedy
    # counted outside. A lazy kind on either side, or an open-ended outer,
    # leaves the pair as written; flipping the ``qkGreedy`` check or the
    # ``{1, 2}`` set changes one of these shapes.
    check shapes("(?:[ab]*){2,4}?") == @[(2, 4, qkLazy), (0, -1, qkGreedy)]
    check shapes("(?:[ab]+){2,4}?") == @[(2, 4, qkLazy), (1, -1, qkGreedy)]
    check shapes("(?:[ab]*){0,4}?") == @[(0, 4, qkLazy), (0, -1, qkGreedy)]
    check shapes("(?:[ab]*?){2,4}") == @[(2, 4, qkGreedy), (0, -1, qkLazy)]
    check shapes("(?:[ab]+?){2,4}") == @[(2, 4, qkGreedy), (1, -1, qkLazy)]
    check shapes("(?:[ab]*){2,}") == @[(2, -1, qkGreedy), (0, -1, qkGreedy)]
    # ``+`` after braces chains rather than turning possessive, so this is a
    # greedy ``+`` over the pinned ``{2,2}``.
    check shapes("(?:[ab]*){2,4}+") ==
      @[(1, -1, qkGreedy), (2, 2, qkGreedy), (0, -1, qkGreedy)]
    # Every span below is libonig 6.9.10's.
    check search("aaab", re("(?:[ab]*){2,4}?")).matchSpan == 0 .. 4
    check search("aaab", re("(?:[ab]*?){2,4}")).matchSpan == 0 .. 0
    check search("aaab", re("(?:[ab]*){2,}")).matchSpan == 0 .. 4
    check search("aaab", re("(?:[ab]*){2,4}+")).matchSpan == 0 .. 4

  test "an exact repeat of a literal is written out":
    check re("a{3}").ast.kind == nkString
    check re("a{3}").ast.bytes == "aaa"
    check re("(?:ab){2}").ast.bytes == "abab"
    check search("aaa", re("a{3}")).matchSpan == 0 .. 3
    check search("abab", re("(?:ab){2}")).matchSpan == 0 .. 4
    # A character escaped as itself is a literal, and a code takes the
    # nkEscapedLiteral branch.
    check re("\\*{3}").ast.kind == nkString
    check re("\\*{3}").ast.bytes == "***"
    check search("***", re("\\*{3}")).matchSpan == 0 .. 3
    check re("\\x2A{3}").ast.kind == nkString
    check re("\\x2A{3}").ast.bytes == "***"
    check search("***", re("\\x2A{3}")).matchSpan == 0 .. 3
    # Not an exact count, not a literal body, and past the length bound: each
    # stays a repeat.
    check shapes("a{2,3}") == @[(2, 3, qkGreedy)]
    check shapes("[ab]{3}") == @[(3, 3, qkGreedy)]
    check shapes("a{101}") == @[(101, 101, qkGreedy)]

  test "case folding stands the expansion down":
    # ``(?i)ff`` matches U+FB00 and ``(?i)f{2}`` does not, in Oniguruma as
    # here: it expands the multi-character fold while the repeat still holds a
    # one-character string.  Writing the repeat out would hand reni's
    # match-time folding a pair Oniguruma never gives it.
    const Ff = "\u{FB00}"
    check search(Ff, re("(?i)ff")).matchSpan == 0 .. 3
    check not search(Ff, re("(?i)f{2}")).found
    check shapes("(?i)f{2}") == @[(2, 2, qkGreedy)]
    # A scoped fold anywhere in the pattern is enough to stand it down.
    check shapes("(?i:z)f{2}") == @[(2, 2, qkGreedy)]
    check re("f{2}").ast.kind == nkString

  test "a look-behind body reduces only once the pair is flat":
    # This is what the pass is for.  ``(?<=(?:a*)*\b)`` is ``(?<=\b)`` to
    # Oniguruma: the pair collapses to ``a*``, the look-behind reduction pins
    # that to ``a{0}`` and drops it, and the body left over is fixed-length,
    # so it reads the real subject rather than a window.  Every answer below
    # is libonig 6.9.x's.
    check search("ab", re("(?<=(?:a*)*\\b)")).matchSpan == 0 .. 0
    check search("ab", re("(?<=(?:a*)*\\b)a")).matchSpan == 0 .. 1
    check search("ab", re("(?<=(?:a*)+\\b)")).matchSpan == 0 .. 0
    check search("ab", re("(?<=(?:a+)*\\b)")).matchSpan == 0 .. 0
    check search("ab", re("(?<=(?:(?:ab)*)*\\b)")).matchSpan == 0 .. 0
    check search("ab", re("(?<=(?:a*)*\\B)")).matchSpan == 1 .. 1
    # The same for a body the expansion is what flattens.
    check search("ab", re("(?<=(?:a{2})*\\b)")).matchSpan == 0 .. 0
    # A counted outer repeat is not a pair Oniguruma flattens, so the body
    # stays variable-length and keeps its window.
    check search("ab", re("(?<=(?:a*){1,2}\\b)")).matchSpan == 2 .. 2

  test "an absent expression's loop keeps its repeat and its leaf":
    # Oniguruma builds ``(?~|X|a{3})`` from ``a`` and its bounds, so the
    # matcher steps the leaf ``markAbsents`` records, and ``a{3}`` written out
    # as ``aaa`` would leave it nothing to step.  An expression that is no such
    # loop has no leaf.
    proc loopLeaf(pattern: string): Node =
      var found: Node
      proc walk(node: Node) =
        if node == nil:
          return
        if node.kind == nkAbsent and node.absentKind == abExpression:
          found = node.absentLoopLeaf
        for child in node.childNodes:
          walk(child)

      walk(re(pattern).ast)
      found

    for pattern in [
      "(?~|b|a{3})", "(?~|b|(?:a){3})", "(?~|b|(?:a{2}){3})", "(?~|b|(?>a{3}))"
    ]:
      check shapes(pattern).len > 0
      let leaf = loopLeaf(pattern)
      check leaf != nil and leaf.kind in {nkLiteral, nkString}
    check loopLeaf("(?~|b|[ab]*)").kind == nkCharClass
    check loopLeaf("(?~|b|\\d+)").kind == nkCharType
    check loopLeaf("(?~|b|(?:ab)*)") == nil
    check loopLeaf("(?~|b|a*?)") == nil
    # Outside an absent expression the repeat is still written out.
    check re("(?:a){3}").ast.kind == nkString

suite "lead anchor prefilter":
  # The prefilter only refuses: a wrong verdict drops matches, so pin both
  # the compiled set and the matches found.
  proc leads(pattern: string, flags: RegexFlags = {}): set[AnchorKind] =
    re(pattern, flags).leadAnchors

  proc all(subject, pattern: string, flags: RegexFlags = {}): seq[string] =
    for m in findAll(subject, re(pattern, flags)):
      result.add captureText(m, 0, subject).get("")

  test "a leading assertion is collected":
    check leads("\\bresult\\b") == {akWordBoundary}
    check all("result presulting result", "\\bresult\\b") == @["result", "result"]
    check leads("^foo") == {akLineBegin}
    check leads("\\Afoo") == {akStringBegin}
    check leads("\\Bfoo") == {akNotWordBoundary}
    check all("foo xfoo", "\\Bfoo") == @["foo"]

  test "several assertions are one conjunction":
    check leads("^\\bfoo") == {akLineBegin, akWordBoundary}
    check all("foo\nxfoo\nfoo", "^\\bfoo") == @["foo", "foo"]
    # A contradiction refuses every start, which is the right answer.
    check leads("\\b\\Bfoo") == {akWordBoundary, akNotWordBoundary}
    check all("foo", "\\b\\Bfoo").len == 0

  test "\\K is never collected":
    # ``\K`` writes ``keepStart``, so it cannot run before the attempt.
    check leads("\\Kfoo") == {}
    check leads("\\b\\Kfoo") == {akWordBoundary}
    check all("foo xfoo", "\\b\\Kfoo") == @["foo"]

  test "zero-width company is walked past":
    check leads("(?=f)\\bfoo") == {akWordBoundary}
    check all("foo xfoo", "(?=f)\\bfoo") == @["foo"]
    check leads("\\b(?=f)foo") == {akWordBoundary}

  test "wrappers are peeled":
    check leads("(\\bfoo)") == {akWordBoundary}
    check leads("(?:\\bfoo)") == {akWordBoundary}
    check leads("(?<n>\\bfoo)") == {akWordBoundary}
    check leads("(?>\\bfoo)") == {akWordBoundary}
    check all("foo xfoo", "(\\bfoo)") == @["foo"]

  test "a mandatory repeat is looked through, an optional one is not":
    check leads("(?:\\bfoo\\s*){2,}") == {akWordBoundary}
    check leads("(?:\\bfoo\\s*){0,}") == {}
    check leads("(?:\\bfoo\\s*){1,0}") == {}
    check all("foo foo ", "(?:\\bfoo\\s*){2,}") == @["foo foo "]

  test "an alternation is not looked through":
    # Only one branch has to hold, so neither branch's assertion is required.
    check leads("\\bfoo|bar") == {}
    check all("xbar", "\\bfoo|bar") == @["bar"]
    check leads("(?:\\bfoo|\\bbar)") == {}

  test "an assertion after the first leaf is not collected":
    # It is not evaluated at the start position, so it proves nothing there.
    check leads("foo\\b") == {}
    check leads("f\\boo") == {}

  test "\\G is answered against the search start":
    check leads("\\Gfoo") == {akSearchBegin}
    check all("foofoo bar foo", "\\Gfoo") == @["foo", "foo"]
    check all("xfoofoo", "\\Gfoo").len == 0

  test "an end assertion may lead too":
    check leads("$") == {akLineEnd}
    check leads("\\z") == {akStringEnd}
    check leads("\\Z") == {akStringEndOrNewline}
    check all("ab\ncd", "$") == @["", ""]

  test "a grapheme boundary leads":
    check leads("\\yfoo") == {akGraphemeBoundary}
    check all("foo xfoo", "\\yfoo") == @["foo", "foo"]

  test "a negated grapheme boundary leads":
    check leads("\\Yfoo") == {akNotGraphemeBoundary}
    # No grapheme boundary holds between 'e' and the combining mark, so only
    # position 1 may match.
    check all("e\xCC\x81", "\\Y\xCC\x81") == @["\xCC\x81"]

  test "a reused context after a limit error still answers \\y":
    # ``\y`` reads ``graphemeMode``. A limit-aborted search may leave it dirty;
    # the prefilter must see the attempt-start value.
    let ctx = newMatchContext()
    var m: Match
    expect RegexLimitError:
      discard searchIntoCtx(ctx, "aaaa", re("(?y{w}:a+)"), m, stepLimit = 2)
    check searchIntoCtx(ctx, "aa", re("\\ya"), m, start = 1)
    check m.boundaries[0] == 1 .. 2

suite "leading look-behind scan":
  # The skip only removes start positions, so a wrong verdict drops matches:
  # pin what the compiler extracted *and* the matches the scan still finds.
  proc lb(pattern: string, flags: RegexFlags = {}): (bool, string, int) =
    let info = re(pattern, flags).leadBehind
    (info.valid, (if info.valid: $char(info.byte) else: ""), info.offset)

  proc all(subject, pattern: string, flags: RegexFlags = {}): seq[string] =
    for m in findAll(subject, re(pattern, flags)):
      result.add captureText(m, 0, subject).get("")

  test "a leading look-behind literal is taken, first byte and width":
    check lb("(?<=\\.)\\w+") == (true, ".", 1)
    check lb("(?<=ab)\\w+") == (true, "a", 2)
    check lb("(?<=\\.\\.)\\w+") == (true, ".", 2)
    check all("a.bc de.f", "(?<=\\.)\\w+") == @["bc", "f"]
    check all("abcd xabz", "(?<=ab)\\w+") == @["cd", "z"]

  test "zero-width company is walked past, a consumed byte is not":
    check lb("\\b(?<=\\.)\\w+") == (true, ".", 1)
    check lb("(?<!x)(?<=\\.)\\w") == (true, ".", 1)
    check lb("\\K(?<=\\.)\\w") == (true, ".", 1)
    check lb("(?=\\w)(?<=\\.)\\w+") == (true, ".", 1)
    # Past a consuming node the assertion no longer stands at the start.
    check lb("\\w(?<=\\.)\\w") == (false, "", 0)
    check lb("a(?<=\\.)") == (false, "", 0)
    check all("a.b", "\\w(?<=\\.)\\w").len == 0

  test "wrappers are peeled, a mandatory repeat is looked through":
    check lb("((?<=\\.)\\w)+") == (true, ".", 1)
    check lb("(?:(?<=\\.)\\w){2,}") == (true, ".", 1)
    check lb("(?>(?<=\\.)\\w)") == (true, ".", 1)
    # Optional: the body need not stand at the start at all.
    check lb("(?:(?<=\\.)\\w)?x") == (false, "", 0)
    check lb("((?<=\\.))?\\w+") == (false, "", 0)
    check all(".ab", "((?<=\\.))?\\w+") == @["ab"]

  test "only the positive behind form states bytes, and only a literal one":
    check lb("(?<!\\.)\\w+") == (false, "", 0)
    check lb("(?=\\.)\\w+") == (false, "", 0)
    check lb("(?<=\\w)\\d+") == (false, "", 0)
    check lb("(?<=\\.|,)\\w+") == (false, "", 0)
    check all(",ab .cd", "(?<=\\.|,)\\w+") == @["ab", "cd"]

  test "folding and a non-ASCII literal are refused":
    check lb("(?<=A)\\w", {rfIgnoreCase}) == (false, "", 0)
    check lb("(?i)(?<=A)\\w") == (false, "", 0)
    check lb("(?<=(?i:A))\\w") == (false, "", 0)
    check lb("(?<=é)\\w+") == (false, "", 0)
    check all("aB cb", "(?<=A)\\w", {rfIgnoreCase}) == @["B"]

  test "a flag group that cannot fold is looked through":
    check lb("(?x) (?<=\\.) \\w") == (true, ".", 1)
    check lb("(?m)(?<=\\.)\\w") == (true, ".", 1)
    check lb("(?s:(?<=\\.)\\w)") == (true, ".", 1)
    check all("a.bc de.f", "(?x) (?<=\\.) \\w+") == @["bc", "f"]
    # Folding stops the walk wherever it is spelled, either way round.
    check lb("(?x:(?-i))(?<=A)\\w") == (false, "", 0)
    check lb("(?x:(?i))(?<=A)\\w") == (false, "", 0)
    # A ``(?-i)`` spanning the pattern is lifted into its flags, which then
    # do not fold: nothing is spelled in the tree to stop the walk.
    check lb("(?-i)(?<=A)\\w") == (true, "A", 1)
    check lb("(?-i)(?<=A)\\w", {rfIgnoreCase}) == (true, "A", 1)
    check all("aB AC", "(?-i)(?<=A)\\w", {rfIgnoreCase}) == @["C"]

  test "an alternation at the top is not looked through":
    check lb("(?<=\\.)a|b") == (false, "", 0)
    check all("xb .a", "(?<=\\.)a|b") == @["b", "a"]

  test "the literal may sit before the search start":
    # The look-behind reads behind ``start``, so the memchr has to run from
    # ``start - offset``, not from ``start``.
    check search("a.bc", re("(?<=\\.)\\w+"), start = 2).matchSpan == 2 .. 4
    check search("abcd", re("(?<=ab)\\w+"), start = 2).matchSpan == 2 .. 4

  test "the skip composes with the required-byte region":
    check lb("(?<=\\.)\\w+;") == (true, ".", 1)
    check all("a.bc; .d; x;", "(?<=\\.)\\w+;") == @["bc;", "d;"]

  test "a malformed subject answers what the plain scan answers":
    # ``q + offset`` may land where the character walk does not: ``\xE0``
    # declares three bytes, so the walk steps over the position after the
    # ``.`` and no match is reported there -- with the skip as without it.
    # Where the walk does land, the skip has to deliver the position.
    check all("\xE0.a", "(?<=\\.)\\w+").len == 0
    check all(".\xE0\xE0a", "(?<=\\.)\\w+").len == 1
    check all("a\xC3.b", "(?<=\\.)\\w+") == @["b"]

suite "byte before a start":
  # [leadPrevOf] only removes candidate starts, so a wrong verdict drops
  # matches: pin what the compiler stated *and* that no start a candidate
  # scan passes over is one ``matchAt`` takes.
  proc prevOf(pattern: string): seq[string] =
    let l = re(pattern).leadPrev
    if l == nil:
      return
    for t in l.terms:
      var s = ""
      for b in t.prev:
        s.add char(b)
      result.add s

  proc candidate(subject, pattern: string, start = 0): int =
    let r = re(pattern)
    nextCandidateIntoCtx(newMatchContext(r.captureCount), subject, r, start)

  test "a leading look-behind states the byte before":
    check prevOf("(?<=[(=,])\\s*x") == @["(,="]
    check prevOf("(?<=a|bc|^d)x") == @["acd"]
    # Past the assertions and a capture, and through a positive look-ahead
    # whose other branch consumes: that branch's bytes pass on their own.
    check prevOf("(?=(y)|(?<=\\)))\\s*\\(") == @[")"]
    let l = re("(?=(y)|(?<=\\)))\\s*\\w").leadPrev
    check l != nil and uint8('y') in l.free and uint8(' ') notin l.free

  test "flag groups state their body's byte and restore the outer flags":
    check prevOf("(?=(?m:(?<=[ab])))x") == @["ab"]
    check prevOf("((?m)(?<=[ab])x)") == @["ab"]
    check prevOf("(?<=(?m:[ab]))x") == @["ab"]
    check candidate("ax", "(?=(?m:(?<=[ab])))x") == 1
    check candidate("cx", "(?=(?m:(?<=[ab])))x") == -1
    # A folding switch inside the group still turns the look-behind off.
    check prevOf("(?=(?i:(?<=[ab])))x").len == 0
    # The group's flags do not leak onto the continuation after it.
    let r = re("((?-i:(?<=[ab])))a", {rfIgnoreCase})
    check r.leadPrev != nil
    let l = r.leadPrev
    check uint8('a') in l.terms[0].prev and uint8('b') in l.terms[0].prev
    check uint8('A') in l.terms[0].cur
    check nextCandidateIntoCtx(newMatchContext(r.captureCount), "aA", r, 1) == 1

  test "what cannot be stated states nothing":
    check prevOf("(?<!a)x").len == 0
    check prevOf("(?i)(?<=a)x").len == 0
    check prevOf("(?:(?<=a)b)?x").len == 0
    check prevOf("(?<=ab*)x").len == 0
    check prevOf("x(?<=x)").len == 0
    # A leaf past ASCII takes malformed bytes that end on any byte.
    check prevOf("(?<=\\w)x").len == 0
    check prevOf("(?<=[^a])x").len == 0
    # Every byte a start may stand on passes whatever precedes it.
    check prevOf("(?:(?<=a)|)x").len == 0

  test "a repeat and an atomic group state their first iteration's":
    check prevOf("((?<=a)|b)+x") == @["a"]
    check prevOf("(?:(?<=a)b|x){2}") == @["a"]
    check prevOf("(?>(?<=[ab])x)y") == @["ab"]
    check prevOf("(?<=(?:a|b)+)x") == @["ab"]
    # An empty first iteration hands on to the rest.
    check candidate("ax", "((?<=a)|b)+x") == 1
    check candidate("yx", "((?<=a)|b)+x") == -1
    # A body that may match empty states nothing of its own.
    check prevOf("(?>(?<=[ab])x?)y").len == 0

  test "a look-behind literal is read past its first byte":
    # [leadBehindLiteral] compares only that one, and is off under ``\\z``.
    check prevOf("(?<=\\.)\\w+") == @["."]
    check prevOf("(?<=ab)x") == @["b"]
    check candidate("acx", "(?<=ab)x") == -1
    check candidate("abx", "(?<=ab)x") == 2
    check candidate("bx", "(?<=a)x\\z") == -1
    check candidate("ax", "(?<=a)x\\z") == 1

  test "a long alternation after it leaves what it states":
    var words: seq[string]
    for i in 1 .. 300:
      words.add "kw" & $i
    let pattern = "(?<=[(,])(?:" & words.join("|") & ")"
    check prevOf(pattern) == @["(,"]
    check candidate(" kw1 kw2 kw300", pattern) == -1
    check candidate(" kw1 (kw300", pattern) == 6
    # As a look-ahead, on either side of the look-behind.
    let ahead = "(?=" & words.join("|") & ")"
    for p in [ahead & "(?<=[(,])k", "(?<=[(,])" & ahead & "k"]:
      checkpoint p[0 ..< 12]
      check prevOf(p) == @["(,"]
      check candidate(" kw1 kw2 kw300", p) == -1
      check candidate(" kw1 (kw300", p) == 6
    # One whose branches may start on anything stops at the first.
    check prevOf("(?=.|" & words.join("|") & ")(?<=[(,])k") == @["(,"]

  test "branches that read the same byte before count once":
    check prevOf("(?:(?<=a)x|b|c|d|e|f|g|h|i|j)") == @["a"]
    check candidate("cx", "(?:(?<=a)x|[k-m]|n|o|p|q|r|s|t|u|v)") == -1
    check candidate("cxj", "(?:(?<=a)x|b|d|e|f|g|h|i|j|k)") == 2
    check candidate("cax", "(?:(?<=a)x|b|d|e|f|g|h|i|j|k)") == 2
    # Nine different bytes before are past the cap.
    var many: seq[string]
    for i in 0 .. 8:
      many.add "(?<=" & $char(ord('a') + i) & ")" & $char(ord('p') + i)
    check prevOf("(?:" & many[0 .. 7].join("|") & ")").len == 8
    check prevOf("(?:" & many.join("|") & ")").len == 0

  test "two conditions past the cap keep the one with fewer terms":
    # Nine terms together, three and four apart: either alone still holds.
    const
      three = "(?=(?<=[amo])\\w|(?<=[bno])\\w|(?<=[cmn])\\w)"
      four = "(?=(?<=[abcm])\\w|(?<=[nabcx])\\w|(?<=[oabc])\\w|(?<=[mnoz])\\w)"
    for p in [three & four & "\\w", four & three & "\\w"]:
      checkpoint p
      check prevOf(p) == @["amo", "bno", "cmn"]
      check candidate("zw", p) == -1
      # Refused by the other condition alone or by none: never passed over.
      for c in "abcmno":
        check candidate(c & "w", p) == 1

  test "a look-behind is read through an atomic group":
    check prevOf("(?<=(?>[ab]))x") == @["ab"]
    check prevOf("(?<=(?>a|bc))x") == @["ac"]
    check candidate("cx", "(?<=(?>[ab]))x") == -1
    check candidate("bx", "(?<=(?>[ab]))x") == 1

  test "under (?L) too":
    check candidate("cx", "(?L)(?<=[ab])x") == -1
    check candidate("cxax", "(?L)(?<=[ab])x") == 3

  test "not derived where no candidate scan reads it":
    check re("(?<=[ab])x").leadPrev != nil
    check re("(?<=[ab])x", {rfLineMode}).leadPrev == nil
    check re("\\G(?<=[ab])x").leadPrev == nil
    let alt = re("(?=(y)|(?<=\\)))\\s*[(y]")
    check alt.altScan
    check alt.leadPrev == nil

  test "a candidate scan steps over starts the byte before refuses":
    check candidate("a  x", "(?<=[(=,])\\s*x") == -1
    check candidate("(  x", "(?<=[(=,])\\s*x") == 1
    check candidate("(  x", "(?<=[(=,])\\s*x", 2) == -1
    check candidate("  (", "(?=y|(?<=\\)))\\s*\\(") == -1
    check candidate(")  (", "(?=y|(?<=\\)))\\s*\\(") == 1
    check candidate("y)  (", "(?=y|(?<=\\)))\\s*\\(", 1) == 2

  test "a walk hands over at a byte no match leads with":
    # The walk states no start byte for these, the lead set does: left at
    # every byte, ``starts`` never gave way to the faster lead scan.
    for p in ["(?<=[(,])(?i:foo|bar)", "(?<=[(,])(?:é|ü)", "(?<=[(,])(?:é|あ)"]:
      checkpoint p
      let r = re(p)
      check r.firstCharInfo.kind == fcByteSet
      check r.leadPrev != nil
      check r.leadPrev.starts == r.firstCharInfo.bytes
    check candidate("foo -- bar (Bar", "(?<=[(,])(?i:foo|bar)") == 12
    check candidate("é -- ü (ü", "(?<=[(,])(?:é|ü)") == 10
    check candidate("é -- ü ü", "(?<=[(,])(?:é|ü)") == -1

  test "no start a candidate scan passes over is one matchAt takes":
    const shapes = [
      "(?<=[(=,])\\s*x", "(?<=a|bc)x", "(?<=a)x|y", "(?=y|(?<=a))\\s*[xy]", "(?<=^a)x",
      "(?<=a)(?<=[ab])x", "(?:(?<=a)|b)x", "(?<=a\\b)x", "\\b(?<=a)x",
      "(?<=a)\\s*(?=x)", "(?<=\\))\\s*\\(", "(?<=é)x", "(?<=a)", "(?:(?<=a)x|(?<=b)y)",
      "((?<=a)|(?<=b))\\s*x", "(?<=a[bx])x", "(?<=[ab]\\s)x", "(?<=(?:a|b)\\b)x",
      "((?<=a)|b)+x", "(?:(?<=a)b|x){2}", "((?<=a)|b){2}x", "(?>(?<=[ab])x)y",
      "(?>(?<=a)|b)x", "(?<=(?:a|b)+)x", "(?<=ab)x", "(?<=a)x\\z", "(?L)(?<=[ab])x",
      "(?=y|(?<=a))\\s*\\w", "(?<=a)[xy(]+b", "(?<=[ab])\\w+\\s+\\w", "(?<=[ab])$",
      "(?<=(?>a|b))x", "(?:(?<=a)x|b|c|d|e|f|g|h|i|y)", "(?=x|y|é)(?<=[ab])\\w",
      "(?<=[ab])(?i:x|y)", "(?<=[ab])(?:é|ü)", "(?<=[ab])(?:é|あ)", "(?<=\\w)x",
      "(?<=[^a])x", "(?<=[ab])\\W", "(?<=[ab])[^x]", "(?:(?<=a)|é)\\w",
    ]
    # Those [leadPrevOf] states nothing for: swept all the same.
    const unstated = [
      "(?=y|(?<=a))\\s*[xy]", "(?<=é)x", "(?<=[ab]\\s)x", "(?>(?<=a)|b)x", "(?<=\\w)x",
      "(?<=[^a])x", "(?:(?<=a)|é)\\w",
    ]
    # Malformed pieces too: lead bytes cut short, a lone continuation byte
    # and an overlong lead, which the decode joins to what follows and the
    # scan steps over by their declared length.
    const
      chars = ["a", "b", "x", "y", " ", "(", ")", "\n", "é"]
      malformed = ["\xC3", "\xE3", "\x80", "\xC1"]
    proc firstFrom(subject: string, r: Regex, s: int): int =
      var p = s
      while p <= subject.len:
        if matchAt(subject, r, p).found:
          return p
        if p >= subject.len:
          break
        p += encLen(subject[p].uint8)
      -1

    var wrong: seq[string]
    for shape in shapes:
      checkpoint shape
      let r = re(shape)
      check (r.leadPrev == nil) == (shape in unstated)
      # The same scan without the byte before: what the other skips leave.
      var plain = r
      plain.setLeadPrev(nil)
      var refused = 0 ## Starts only the byte before refused.
      let ctx = newMatchContext(r.captureCount)
      let plainCtx = newMatchContext(r.captureCount)
      # By pieces, not by ``runeLen``, which counts malformed bytes its own way.
      # The malformed ones up to three pieces, which keeps the sweep short.
      var subjects = @[""]
      var longest = subjects
      for len in 1 .. 4:
        var next: seq[string]
        for prefix in longest:
          for c in chars:
            next.add prefix & c
          if len <= 3:
            for c in malformed:
              next.add prefix & c
        subjects.add next
        longest = next
      for subject in subjects:
        var s = 0
        while s <= subject.len:
          let cand = nextCandidateIntoCtx(ctx, subject, r, s)
          let want = firstFrom(subject, r, s)
          if want >= 0 and (cand < 0 or cand > want):
            wrong.add shape & " on " & subject.escape & " from " & $s & ": " & $cand &
              " past " & $want
          if cand != nextCandidateIntoCtx(plainCtx, subject, plain, s):
            inc refused
          if s >= subject.len:
            break
          s += encLen(subject[s].uint8)
      # A look-behind literal's own skip ([leadBehind]) may leave none.
      if not r.leadBehind.valid:
        check (refused > 0) == (shape notin unstated)
    for w in wrong[0 ..< min(wrong.len, 10)]:
      checkpoint w
    check wrong.len == 0

  test "starts the byte before refuses keep the lead prefilter on":
    # The few starts that pass mostly pass ``$`` too in the first subjects:
    # weighed alone, they turned the prefilter off, and the next ones then
    # gave every start after a ``,``.
    let r = re("(?<=[,;])$")
    check r.leadPrev != nil
    let ctx = newMatchContext(r.captureCount)
    for _ in 1 .. 100:
      check nextCandidateIntoCtx(ctx, "foo(bar);", r, 0) == 9
    for _ in 1 .. 100:
      check nextCandidateIntoCtx(ctx, "f(a, b, c, d);", r, 0) == 14

  test "starts the byte before refuses do not keep on a prefilter that refuses none":
    # Counted as its own refusals, they kept ``\\w``'s test on every start.
    privateAccess(MatchContext)
    let r = re("(?<=[a-z])\\w")
    check r.leadPrev != nil
    let s = "let foo = bar(baz, qux); ".repeat(20)
    let ctx = newMatchContext(r.captureCount)
    var p = 0
    while p >= 0 and not ctx.leadLeafOff:
      p = nextCandidateIntoCtx(ctx, s, r, p)
      if p >= 0:
        inc p
    check ctx.leadLeafOff

  test "starts a candidate scan spared do not weigh in a search":
    # Left near the cap, they kept on a prefilter that refuses nothing.
    privateAccess(MatchContext)
    let r = re("(?<=[a-z])\\w")
    let ctx = newMatchContext(r.captureCount)
    check nextCandidateIntoCtx(ctx, "W".repeat(4000) & "ab", r, 0) == 4001
    let spared = ctx.leadLeafSpared
    check spared > 1000
    var m: Match
    for _ in 1 .. 40:
      check searchIntoCtx(ctx, "ab", r, m)
    check ctx.leadLeafOff

  test "a walk over refused starts stops where one passes":
    let run = "w".repeat(300)
    check candidate(run & ";w 1", "(?<=[.;])\\w+\\s+\\d") == 301
    check candidate(run & "é;w 1", "(?<=[.;])\\w+\\s+\\d") == 303
    check candidate(run & " 1", "(?<=[.;])\\w+\\s+\\d") == -1
    check candidate(run & "y", "(?<=[.;])w|y") == 300
    # A last character the end truncates: the end is weighed too.
    check candidate("ww\xE3", "(?<=[.;])$") == 3

  test "the first position reads no byte before it":
    # A string's first position passes only on the bytes that need none.
    check candidate("x", "(?<=a)x") == -1
    check candidate("y", "(?<=a)x|y") == 0
    check candidate("ax", "(?<=a)x") == 1
    check candidate("a\nx", "(?<=\\n)x") == 2

  test "malformed bytes before a start":
    # ``\xC3`` declares two bytes, so ``"\xC3-"`` reads as one character: a
    # class past ASCII ends on ``-`` there.
    check candidate("\xC3-x", "(?<=\\w)x") == 2
    check candidate("\xC3-x", "(?<=[\\w-])x") == 2
    check search("\xC3-x", re("(?<=\\w)x")).matchSpan == 2 .. 3

suite "(?i) class table":
  # ``classFoldOf`` reads a class's ``(?i)`` answers off its plain ASCII set
  # where every atom folds by its fold class; ``classFoldExhaustive`` asks
  # every atom about every byte, as the matcher would.  They have to agree
  # whichever atoms and ASCII-restriction flags are in play.

  proc classIds(r: Regex): seq[NodeId] =
    for node in r.nodes:
      if node != nil and node.kind == nkCharClass:
        result.add node.id

  const classBodies = [
    "a-z", "A-Z", "kK", "s", "\xE2\x84\xAA", "\xC5\xBF", "\xC3\x9F", "\xE1\xBA\x9E",
    "_$[:alnum:]", "[:upper:]", "[:^lower:]", "[:^word:]", "[:punct:]", "\\w\\-", "\\W",
    "\\d", "\\S", "\\h", "\\p{Lu}", "\\P{Ll}", "\\p{Greek}", "\\p{Alpha}",
    "\\p{^Lower}", "\\p{ASCII}", "x-\xC3\xBF", "A-\\x{17f}", "\\x{7f}-\\x{10ffff}",
    "a-z0-9_\\x{7f}-\\x{10ffff}\\\\", "\xEF\xAC\x80-\xEF\xAC\x86", "\xCE\x90\xCE\xB0",
    "\xE1\xBE\x80-\xE1\xBF\xBC", "\xD6\x87\xC5\x89\xC7\xB0", "\xCE\x91-\xCF\x89",
    "\xC4\xB0\xC4\xB1", "[^a]b", "a-z&&[^k]", "\\x00-\\x7f", "^a-z", "^\\p{Lu}",
  ]

  test "the shortcut answers what every atom answers":
    const restrict =
      [rfIgnoreCaseAscii, rfAsciiWord, rfAsciiDigit, rfAsciiSpace, rfAsciiPosix]
    var compared = 0
    for body in classBodies:
      let r = re("[" & body & "]")
      for id in classIds(r):
        let node = r.nodes[id.int]
        for mask in 0 ..< (1 shl restrict.len):
          var flags = {rfIgnoreCase}
          for k, f in restrict:
            if (mask and (1 shl k)) != 0:
              flags.incl f
          let fast = classFoldOf(node, flags)
          let slow = classFoldExhaustive(node, flags)
          check fast.ascii == slow.ascii
          check fast.folds == slow.folds
          inc compared
    check compared >= classBodies.len * 32

  test "no fold source counts under (?I) or in a negated class":
    # ``(?I)`` expands no member to several characters, and a negated class
    # never expands one; both answers above carry the bit, so pin it here.
    for (body, flags) in [
      ("\xC3\x9F", {rfIgnoreCase, rfIgnoreCaseAscii}),
      ("a-z\xC3\x9F\xEF\xAC\x81", {rfIgnoreCase, rfIgnoreCaseAscii}),
      ("^\xC3\x9F", {rfIgnoreCase}),
    ]:
      let r = re("[" & body & "]")
      let node = r.nodes[classIds(r)[0].int]
      check classFoldOf(node, flags).folds == 0
      check classFoldExhaustive(node, flags).folds == 0
    let r = re("[\xC3\x9F]")
    check classFoldOf(r.nodes[classIds(r)[0].int], {rfIgnoreCase}).folds != 0

  test "a literal under (?I) matches one way, as a class there does":
    # ``literalAdvance`` refuses ß's "ss" under ``(?I)``, so the literal is
    # single-way there and its repeat leaves no choice per character.
    var lit: Node
    for node in re("\xC3\x9F").nodes:
      if node != nil and node.kind == nkLiteral:
        lit = node
    check singleWayLeaf(lit, {rfIgnoreCase, rfIgnoreCaseAscii})
    check not singleWayLeaf(lit, {rfIgnoreCase})
    check search("ss\xC3\x9F", re("(?iI)\xC3\x9F+")).matchSpan == 2 .. 4
    check search("ssa", re("(?i)\xC3\x9F+")).matchSpan == 0 .. 2

  test "a pattern without (?i) carries no table, one with it does":
    var r = re("[a-z]x")
    check classFoldAt(addr r, classIds(r)[0], r.flags + {rfIgnoreCase}) == nil
    r = re("[k]", {rfIgnoreCase})
    check classFoldAt(addr r, classIds(r)[0], r.flags) != nil
    r = re("x(?i)[k]")
    check classFoldAt(addr r, classIds(r)[0], r.flags + {rfIgnoreCase}) != nil
    r = re("(?i:x|[k])")
    check classFoldAt(addr r, classIds(r)[0], r.flags + {rfIgnoreCase}) != nil
    r = re("(?i)x")
    check classIds(r).len == 0

  test "without a table the atoms leave open the ways the table does":
    # Where no table stands under the flags in force, ``classWays`` asks the
    # atoms which fold sources the class holds, so ``(?i)[a-z]`` at "ss"
    # leaves no fold way behind, and with it no choice that can only fail.
    proc ways(r: var Regex, subject: string, id: NodeId): uint32 =
      let ctx = newMatchContext()
      resetForRegex(ctx, subject, addr r, DefaultStepLimit, DefaultMaxRecursionDepth)
      classWays(ctx, r.nodes[id.int])

    var compared, folded = 0
    for body in classBodies:
      var on = re("[" & body & "]", {rfIgnoreCase})
      var off = on
      off.setClassFolds(@[])
      for id in classIds(on):
        for subject in ["ss", "SS", "st", "FFI", "\xCA\xBCn", "sa", "s"]:
          let want = ways(on, subject, id)
          check ways(off, subject, id) == want
          if want != PlainWay:
            inc folded
          inc compared
    check compared >= classBodies.len * 7
    check folded > 0
    var r = re("[a-z]", {rfIgnoreCase})
    r.setClassFolds(@[])
    check ways(r, "ss", classIds(r)[0]) == PlainWay

  test "a debug build catches a way the leaf cannot take":
    # ``classAdvance`` trusts ``classWays`` with its fold ways, and
    # ``leadLeafEnd`` its callers with a single-way leaf.  A debug build asks
    # again, so a caller that tries every variant fails loudly rather than
    # expanding ß under ``(?I)``, in a negated class or in one without it.
    when not defined(release):
      var sharpS = -1
      for i, f in MultiCharFolds:
        if f.source == 0xDF:
          sharpS = i
      for (body, flags) in [
        ("\xC3\x9F", {rfIgnoreCase, rfIgnoreCaseAscii}),
        ("^\xC3\x9F", {rfIgnoreCase}),
        ("a-z", {rfIgnoreCase}),
        ("\xC3\x9F", {rfIgnoreCase}),
      ]:
        var r = re("[" & body & "]", flags)
        let ctx = newMatchContext()
        let subject = "ss"
        resetForRegex(ctx, subject, addr r, DefaultStepLimit, DefaultMaxRecursionDepth)
        let node = r.nodes[classIds(r)[0].int]
        if classWays(ctx, node) == PlainWay:
          expect AssertionDefect:
            discard classAdvance(ctx, node, sharpS + 1)
        else:
          check classAdvance(ctx, node, sharpS + 1) == 2
          expect AssertionDefect:
            discard leadLeafEnd(ctx, node)

  test "the table answers what the atoms answer":
    # The test above holds the table to ``classFoldExhaustive``; this one
    # holds that to the matcher, which answers from the atoms when a class
    # has no table.  So every search runs twice, the second time with the
    # fold tables and the leaf gates cleared.
    const classes = block:
      var all: seq[string]
      for body in classBodies:
        all.add "[" & body & "]"
      all & @["\\p{Lu}", "\\P{Ll}"]
    const scopes = [
      ("(?i)", ""),
      ("(?iI)", ""),
      ("(?iW)", ""),
      ("(?iD)", ""),
      ("(?iS)", ""),
      ("(?iP)", ""),
      ("(?i:", ")"),
      ("(?i)(?-i:", ")"),
    ]
    const shapes = ["$1+", "(?<=$1)x", "(?<!$1)x", "$1$1?$1", "(?<=a|$1{1,2})x"]
    const subjects = [
      "k", "K", "\xE2\x84\xAA", "s", "S", "\xC5\xBF", "\xC3\x9F", "ss", "SS", "st",
      "ST", "\xEF\xAC\x81", "fi", "FI", "ffi", "_1-", "x", "\xFF",
    ]

    proc answer(subject: string, r: Regex): string =
      try:
        let m = search(subject, r)
        if m.found:
          $m.boundaries
        else:
          "none"
      except RegexError as e:
        "error: " & e.msg

    proc differences(tabled: var int): seq[string] =
      privateAccess(Regex)
      for (head, tail) in scopes:
        for shape in shapes:
          for class in classes:
            let pattern = head & shape % class & tail
            let on = re(pattern)
            var off = on
            off.setClassFolds(@[])
            off.setLeafGates(@[])
            if on.classFolds.anyIt(it.derived):
              inc tabled
            for s in subjects:
              for subject in [s, s & "x"]:
                let (a, b) = (answer(subject, on), answer(subject, off))
                if a != b:
                  result.add pattern & " on " & subject.escape & ": " & a & " / " & b

    var tabled = 0
    let found = differences(tabled)
    check found.len == 0
    for d in found[0 ..< min(found.len, 5)]:
      echo d
    # Every scope but the last reads the class under ``(?i)``.
    check tabled == classes.len * shapes.len * (scopes.len - 1)

suite "repeat copies":
  # Oniguruma writes a small repeat out as copies of its body, with no empty
  # check, where the copies fit in ten operations (``copiesOf``); a
  # repeat keeps the check on every iteration where the length bound does not
  # settle it.  Each count below is libonig 6.9.10's form, read off its
  # compiled length.
  proc copies(pattern: string, flags: RegexFlags = {}): seq[int] =
    ## Every quantifier's ``quantCopies``, outermost first.
    proc walk(node: Node, into: var seq[int]) =
      if node == nil:
        return
      if node.kind == nkQuantifier:
        into.add node.quantCopies.int
      for child in node.childNodes:
        walk(child, into)

    walk(re(pattern, flags).ast, result)

  test "an infinite repeat copies its required iterations while they fit":
    # ``^.*`` is two operations: ``tlen * lower <= 10``.
    check copies("(?:^.*)+") == @[1, 0]
    check copies("(?:^.*){2,}") == @[2, 0]
    check copies("(?:^.*){5,}") == @[5, 0]
    check copies("(?:^.*){6,}") == @[0, 0]
    check copies("(?:^.*){2,}?") == @[2, 0]
    check copies("(?:^.*)*") == @[0, 0]

  test "a bounded greedy repeat copies every iteration while they fit":
    # ``(tlen + 1) * upper <= 10``; a lazy one loops.
    check copies("(?:^.*){2}") == @[2, 0]
    check copies("(?:^.*){3}") == @[3, 0]
    check copies("(?:^.*){4}") == @[0, 0]
    check copies("(?:^.*){0,3}") == @[3, 0]
    check copies("(?:^.*){0,4}") == @[0, 0]
    check copies("(?:^.*){1,2}?") == @[0, 0]
    # Eight operations: ``^``, three ``X?`` of two, ``.*``.
    check copies("(?:^x?y?z?.*){2}") == @[0, 0, 0, 0, 0]
    # ``a|^`` is four: two branches and a push and a jump.  A look-ahead
    # costs a mark and a cut.
    check copies("(?i:a|^){2}") == @[2]
    check copies("(?i:a|(?=a)){2}") == @[0]

  test "a conditional gives a repeat before it no head literal":
    # libonig sizes ``x*(?(y)a|)`` at 10: ``x*`` stays unwrapped, so the
    # body copies once.
    check copies("(?:x*(?(y)a|))+") == @[1, 0]
    check copies("(?:x*y?)+") == @[1, 0, 0]

  test "a body that always consumes needs no count":
    check copies("(?:a|bc){2}") == @[0]
    check copies("(?:a|b?c){3}") == @[0, 0]

  test "where the bound does not settle it, every iteration is checked":
    # A fold pair expands into alternatives; a call makes its group longer.
    check copies("(?i:ss|^){2}") == @[0]
    check copies("(?m:st|^){2}", {rfIgnoreCase}) == @[0]
    check copies("(a)(?:\\g<1>|b?){2}") == @[0, 0]

  test "a folded string its case fold splits is no strict real node":
    # ``(?i)bc`` is a list of classes in Oniguruma, so ``(?:bc)*+`` compiles
    # to mark, loop and cut: six operations, two copies past the limit.
    check copies("(?:(?:bc)*+){2,}") == @[2, 0]
    check copies("(?i:(?:(?:bc)*+){2,})") == @[0, 0]
    check copies("(?i:(?:(?:b1)*+){2,})") == @[0, 0]
    check copies("(?i:(?:(?:12)*+){2,})") == @[2, 0]
    check copies("(?i:(?:(?>(?:bc)*)){2,})") == @[0, 0]

  test "an inverted range copies as its greedy repeat":
    # ``X{2,0}`` is Oniguruma's ``(?>X{0,2})``.
    check copies("(?:^.*){2,0}") == @[2, 0]
    check copies("(?:^.*){3,1}") == @[3, 0]
    check copies("(?:^.*){4,1}") == @[0, 0]

  test "a look-behind's repeats are sized as any":
    check copies("(?<=(?:^.*){2})x") == @[2, 0]
    check copies("(?<!(?i:a|^){2})x") == @[2]

  test "the matcher goes on only from the copies whose empty match counts":
    # ``checkedCopies``: ``quantCopies`` stays Oniguruma's form, the table
    # the matcher reads drops what going on cannot change.
    proc goesOn(pattern: string): seq[int] =
      ## The table entry of every quantifier, outermost first.
      let r = re(pattern)
      proc walk(node: Node, into: var seq[int]) =
        if node == nil:
          return
        if node.kind == nkQuantifier:
          into.add r.repeatCopies(node.quantBody.id)
        for child in node.childNodes:
          walk(child, into)

      walk(r.ast, result)

    # A pure body that reads the position: only the required ones.
    check goesOn("(?:^.*){2,}") == @[1, 0]
    check goesOn("(?:^.*){3}") == @[2, 0]
    check goesOn("(?:^.*){0,3}") == @[0, 0]
    check goesOn("(?:\\B.*){2}") == @[1, 0]
    # A body empty anywhere: none.
    check goesOn("(?:(?:.{0,2}){2,})*") == @[0, 0, 0]
    check goesOn("(?:a?b*|c){2}") == @[0, 0, 0]
    # A body that writes state keeps every copy: a group, a scoped flag.
    check goesOn("^(?:\\1a|())+$") == @[1]
    check goesOn("(?i:a|^){2}") == @[2]
    check goesOn("(?:(^.*)){2}") == @[2, 0]
    # A counting callout keeps every copy: each empty iteration counts.
    check goesOn("(?:(*COUNT[X]{X})a?){0,2}") == @[2, 0]
    check goesOn("(?:(*MAX{3})a?){0,2}") == @[2, 0]

  test "a body is sized under the folding of its own scope":
    # ``é`` folded may be unsized; outside the ``(?i:...)`` it is one string.
    check copies("(?i:é|^){2}") == @[0]
    check copies("(?i:z)|(?-i:é|^){2}") == @[2]
    check copies("(?-i:é|^){2}", {rfIgnoreCase}) == @[2]
    check copies("(?i:(?-i:é|^){2})") == @[2]
    check copies("(?-i:(?i:é|^){2})", {rfIgnoreCase}) == @[0]

suite "a flag group spanning the pattern":
  proc spans(subject: string, r: Regex): seq[(int, int)] =
    for m in findAll(subject, r):
      result.add (m.boundaries[0].a, m.boundaries[0].b)

  test "is lifted into the flags the pattern is compiled under":
    for (pattern, on) in [
      ("(?i)RESULT", {rfIgnoreCase}),
      ("(?i:ab|cd)", {rfIgnoreCase}),
      ("(?im)a.b", {rfIgnoreCase, rfMultiLine}),
      ("(?i)(?m)a.b", {rfIgnoreCase, rfMultiLine}),
      ("(?I)k", {rfIgnoreCaseAscii}),
      ("(?W)\\w+", {rfAsciiWord}),
    ]:
      let r = re(pattern)
      check r.ast.kind != nkFlagGroup
      check r.flags * on == on
    check re("(?i)RESULT").ast.kind == nkString
    # A ``(?L)`` group already was.
    check rfFindLongest in re("(?L:a|ab)").flags

  test "a flag the group turns off is dropped":
    let r = re("(?-i:abc)", {rfIgnoreCase})
    check r.ast.kind == nkString
    check rfIgnoreCase notin r.flags
    check not search("ABC", r).found
    check search("abc", r).found

  test "kept under a call and under a grapheme mode":
    check re("(?i)a\\g<0>?b").ast.kind == nkFlagGroup
    check re("(?i:(a)\\g<1>)").ast.kind == nkFlagGroup
    check re("(?y{g}).").ast.kind == nkFlagGroup
    # Under a call ``(?L)`` still is, from the parser's own lift.
    check re("(?L:(a)\\g<1>)").flags == {rfFindLongest}
    check rfIgnoreCase in re("(?-i)(a)\\g<1>", {rfSmartCase}).flags
    # The flag groups before a grapheme mode are lifted, not those inside it.
    let g = re("(?i)(?y{g})(?m)\\X")
    check g.flags == {rfIgnoreCase}
    check g.ast.kind == nkFlagGroup

  test "looked for through plain groups":
    for pattern in ["(?:(?i)abc)", "(?:(?i:abc))", "(?:(?:(?i)abc))"]:
      let r = re(pattern)
      check r.flags == {rfIgnoreCase}
      check r.ast.kind == nkString
      check search("xABC", r).found
    # A group around more than the flag group is no wrapper.
    check re("(?:(?i)abc)d").flags == {}

  test "the free-spacing flag is left as given":
    let r = re(" (?-x) a", {rfExtended})
    check r.flags == {rfExtended}
    check search(" a", r).boundaries[0] == Span(a: 0, b: 2)
    let again = re(r.pattern, r.flags)
    check search(" a", again).boundaries[0] == Span(a: 0, b: 2)
    check re("(?x) a b").flags == {}
    check search("ab", re("(?x) a b")).found

  test "matches as the compile option does":
    let subjects = [
      "Result RESULT reſult reſult RE\xC5\xBFULT result_x", "kKk\xE2\x84\xAAK",
      "ss \xC3\x9F SS \xE1\xBA\x9E st \xEF\xAC\x86", "a\nb A\nB a.b", "ab ABC abc",
      "\xF0a\xC5 ab\xC5\xBFx",
    ]
    for (body, on) in [
      ("RESULT", {rfIgnoreCase}),
      ("k+", {rfIgnoreCase}),
      ("k+", {rfIgnoreCaseAscii}),
      ("ss|st", {rfIgnoreCase}),
      ("\\bs\\w*", {rfIgnoreCase}),
      ("a.b", {rfMultiLine}),
      ("a.b", {rfIgnoreCase, rfMultiLine}),
      ("a|ab", {rfFindLongest}),
      ("[a-c]+", {rfIgnoreCase}),
      ("(\\w)\\1", {rfIgnoreCase}),
      ("(?<=a)b", {rfIgnoreCase}),
    ]:
      var letters = ""
      for f in on:
        letters.add(
          case f
          of rfIgnoreCase: "i"
          of rfIgnoreCaseAscii: "I"
          of rfMultiLine: "m"
          of rfFindLongest: "L"
          else: ""
        )
      for inline in ["(?" & letters & ")" & body, "(?" & letters & ":" & body & ")"]:
        let lifted = re(inline)
        let option = re(body, on)
        for s in subjects:
          check spans(s, lifted) == spans(s, option)

suite "adjacent repeats of one leaf":
  # ``X{a,b}X{c,d}`` is ``X{a+c,b+d}`` when both are greedy or both lazy and
  # nothing stands between them (notes ADJACENT_REPEAT_COLLAPSE: on valid
  # UTF-8 libonig answers alike on both spellings).  The merged shape and
  # the answers.
  # A greedy repeat may come out possessive (auto-possessification), so a
  # shape reads ``qkLazy`` against the rest.
  proc shapes(pattern: string, flags: RegexFlags = {}): seq[(int, int, bool)] =
    proc walk(node: Node, into: var seq[(int, int, bool)]) =
      if node == nil:
        return
      if node.kind == nkQuantifier:
        into.add (node.quantMin, node.quantMax, node.quantKind == qkLazy)
      for child in node.childNodes:
        walk(child, into)

    walk(re(pattern, flags).ast, result)

  test "two repeats of one leaf become one":
    check shapes(".*.*=") == @[(0, -1, false)]
    check shapes("x{1,2}x{2,}y") == @[(3, -1, false)]
    check shapes("\\w{1,2}\\w?") == @[(1, 3, false)]
    check shapes("[a-z]+?[a-z]*?=") == @[(1, -1, true)]
    check shapes("a*a*a*b") == @[(0, -1, false)]
    # An exact repeat has no choice to make, so it goes with a lazy one.
    check shapes("\\d{2}\\d*?=") == @[(2, -1, true)]
    # A multi-character fold source: (?i)ß also reads "ss".
    check shapes("(?i)ß*ß*s") == @[(0, -1, false)]

  test "through the head of a plain group":
    check shapes(".*(?:.*=.*)") == @[(0, -1, false), (0, -1, false)]
    check shapes(".*(?:.*)=") == @[(0, -1, false)]
    check shapes("a+(?:(?:a*)b)") == @[(1, -1, false)]
    # Past the (?:) an earlier merge leaves.
    check shapes("a*(?:(?:a*)a*b)") == @[(0, -1, false)]
    check shapes("a*(?:(?:a*)(?:)(?:a*b))") == @[(0, -1, false)]

  test "a long run merges in linear time":
    # Each merge used to shift the rest of the sequence, and each take
    # through a group head to rescan the shells left in front: quadratic,
    # seconds at 40,000 repeats.
    check shapes(repeat("a*", 40_000) & "b") == @[(0, -1, false)]
    check shapes("a*(?:" & repeat("(?:a*)", 20_000) & "b)") == @[(0, -1, false)]

  test "what keeps them apart":
    # A capture, a flag scope, mixed greediness, a possessive, another leaf.
    check shapes("(.*)(.*)=").len == 2
    check shapes(".*(.*)=").len == 2
    check shapes("a*(?i:a*)").len == 2
    check shapes(".*.*?=").len == 2
    check shapes("a{0,2}?a{0,2}b").len == 2
    check shapes("a*+a*").len == 2
    check shapes("a*[a]*").len == 2
    check shapes(".*(?m:.*)").len == 2
    check shapes("a*(?:b|a*)").len == 2
    # The first may match nothing and the second may not: on a stray lead
    # byte libonig answers the two spellings apart (``é*é+`` on F0 C3 A9:
    # none, ``é+``: 1..3).
    check shapes("a*a+").len == 2
    check shapes("\\w?\\w{2,3}").len == 2
    check shapes("[a-z]*?[a-z]+?=").len == 2
    check shapes("\\d*?\\d{2}=").len == 2
    check shapes("a*(?:(?:a+)b)").len == 2
    # An exact repeat of a literal is written out as a string the search
    # reads for its hints; merged, it would be lost.
    check shapes("x{2}x*y") == @[(0, -1, false)]
    check shapes("x*x{2}y") == @[(0, -1, false)]
    check shapes("a{60}a{60}").len == 0 # each written out, a{120} would not be
    # Past Oniguruma's EXPAND_STRING_MAX_LENGTH (100 bytes) it is never
    # written out, so it merges.  Under case folding it is not written out
    # either but still kept apart: an exact repeat makes no choice to merge.
    check shapes("(?i)x{2}x*y") == @[(2, 2, false), (0, -1, false)]
    check shapes("a{101}a{101}") == @[(202, 202, false)]
    check shapes("a{101}a{2}b") == @[(101, 101, false)] # a{2} still written out
    check shapes("a{50}a{51}").len == 0 # 101 bytes once merged: kept apart
    check shapes("é{50}é{2}b").len == 0 # 100 and 4 bytes, each written out

  test "a look-behind body is left unmerged":
    # Oniguruma measures a look-behind on the spelling written: merged,
    # ``a+a{0,70000}`` would read as one repeat and compile where libonig
    # returns -122.
    check shapes("(?<=a*a*b)c").len == 2
    check shapes("(?<!a?a?b)c").len == 2
    check shapes("(?<=(?:a*a*)b)c").len == 2 # nested inside the body too
    expect RegexError:
      discard re("(?<=a+a{0,70000})b")

  test "the answers are the unmerged ones":
    let line = "x=" & repeat('x', 10_000)
    # Quadratic before: past the step limit.
    check search(line, re(".*.*=.*")).matchSpan == 0 .. line.len
    check search(line, re(".*(?:.*=.*)")).matchSpan == 0 .. line.len
    check search("xxxxy", re("x{1,2}x{2,}y")).matchSpan == 0 .. 5
    check search("x=x=x", re(".*?.*?=x$")).matchSpan == 0 .. 5
    check search("ssßss", re("(?i)ß*ß*s")).matchSpan == 0 .. 5
    check search("\r\n\nx", re("\\R+\\R?x")).matchSpan == 0 .. 4
    check not search("\xF0\xC3\xA9", re("é*é+")).found
    check not search("a\xF0a", re("a*a+\\Z")).found
    check search("xxyz", re("(?<=x*x*y)z")).matchSpan == 3 .. 4
    let m = search("x=xx", re("(.*)(.*)="))
    check m.boundaries.mapIt((it.a, it.b)) == @[(0, 2), (0, 1), (1, 1)]
