import std/[unittest, strutils, options, unicode, importutils, times]

import ../reni
import ../reni/engine {.all.}
import ../reni/api {.all.}
import ../reni/dist_scan {.all.}
import ../reni/fold_scan
import ../reni/types {.all.}
import ../reni/unicode_utils

# How a match is reached, rather than what it answers.  Split from
# ``test_engine.nim`` for the global limit its header names.

suite "captureStacks isolation across lookaround":
  # A lookaround body's recursion-level capture frames must not survive the
  # zero-width boundary.  The result must not depend on whether an earlier
  # group in the same attempt happened to push a frame first, which is what
  # decides whether the length snapshot is taken eagerly or skipped.
  test "level backref cannot see a frame pushed inside a lookahead":
    check not search("aa", re("(?=(a))\\k<1+1>")).found
    check not search("aa", re("(a)(?=(a))\\k<2+1>")).found

  test "level backref cannot see a frame pushed inside a fixed lookbehind":
    check not search("aa", re("(?<=(a))\\k<1+1>")).found
    check not search("aa", re("(a)(?<=(a))\\k<2+1>")).found

  test "level backref cannot see a frame pushed inside an alternation lookbehind":
    check not search("aa", re("(?<=(a)|(bb))\\k<1+1>")).found
    check not search("xaa", re("(x)(?<=(a)|(bb))\\k<2+1>")).found

  test "level backref cannot see a frame pushed inside a variable lookbehind":
    check not search("aa", re("(?<=(a+))\\k<1+1>")).found
    check not search("xaa", re("(x)(?<=(a+))\\k<2+1>")).found

  test "level-0 backrefs still see lookaround captures":
    let m1 = search("aa", re("(?<=(a))\\k<1>"))
    check m1.found
    check m1.matchSpan == 1 .. 2
    let m2 = search("aa", re("(a)(?<=(a))\\k<2>"))
    check m2.found
    check m2.matchSpan == 0 .. 2
    let m3 = search("aa", re("(?=(a))\\k<1>"))
    check m3.found
    check m3.matchSpan == 0 .. 1

  test "isolation holds when the same ctx is reused":
    let ctx = newMatchContext()
    var m: Match
    let leaky = re("(?<=(a))\\k<1+1>")
    let plain = re("(?<=(a))\\k<1>")
    for _ in 0 .. 2:
      check not searchIntoCtx(ctx, "aa", leaky, m)
      check searchIntoCtx(ctx, "aa", plain, m)
      check m.matchSpan == 1 .. 2

suite "levelBackrefs gates the capture history":
  # ``Regex.levelBackrefs`` is what lets the matcher skip the per-group
  # capture history, and a recursion-level backreference is its only reader.
  # The isolation suite above asserts that level backrefs do *not* match, so
  # it stays green even if the flag were never set at all; these tests pin
  # the positive side: the flag itself, and a match that can only succeed
  # while the history is being written.
  test "a level backref matches through a recursion":
    # ``+1`` reads what the enclosing recursion level captured, which lives
    # only in the capture history.
    let numbered = re("(([a-z])\\g<1>?\\k<2+1>)")
    check levelBackrefs(numbered)
    check search("aa", numbered).matchSpan == 0 .. 2
    check search("abba", numbered).matchSpan == 1 .. 3
    check not search("abcd", numbered).found

    let named = re("(?<e>(?<n>[a-z])\\g<e>?\\k<n+1>)")
    check levelBackrefs(named)
    check search("aa", named).matchSpan == 0 .. 2
    check search("abba", named).matchSpan == 1 .. 3
    check not search("abcd", named).found

  test "the flag is set wherever the backref sits":
    for pattern in [
      "(a)(?=\\k<1+1>)", "(a)(?<=\\k<1+1>)", "(a)(?:x|\\k<1+1>)", "(a)(?>\\k<1+1>)",
      "(a)(?(1)\\k<1+1>)", "(a)(?~\\k<1+1>)", "(a)(\\k<1+1>)*", "(?<c>a)(?=\\k<c+1>)",
    ]:
      check levelBackrefs(re(pattern))

  test "the flag stays clear without a level backref":
    check not levelBackrefs(re("(a)\\1"))
    check not levelBackrefs(re("(?<c>a)\\k<c>"))
    check not levelBackrefs(re("(a)\\k<1+0>"))
    check not levelBackrefs(re("(?<c>a)\\k<c+0>"))

suite "malformed UTF-8 above U+10FFFF":
  # A lead byte of 0xF5 or more begins no character at all: it is one byte on
  # its own, the way Oniguruma's length table has it.  0xF4 does lead four
  # bytes, though, and the decode is the naive OR Oniguruma performs, so a
  # continuation byte of 0x90 or more still yields a value above U+10FFFF and
  # every ``unicodedb`` lookup has to be guarded against it.
  const OverMax = "\xFD\xBF\xBF\xBF\xBF\xBF"

  test "it is six one-byte characters":
    check search(OverMax, re("\\X")).matchSpan == 0 .. 1
    check search(OverMax, re(".")).matchSpan == 0 .. 1
    var n = 0
    for _ in findAll(OverMax, re(".")):
      inc n
    check n == 6

  test "property lookups do not abort":
    check not search(OverMax, re("\\p{L}")).found
    check not search(OverMax, re("\\p{Latin}")).found
    check not search(OverMax, re("\\p{InBasicLatin}")).found
    check not search(OverMax, re("\\p{Upper}")).found
    check not search(OverMax, re("[[:alpha:]]")).found

  test "\\w still reads the code point, so 0xFD is the letter U+00FD":
    # Every class above misses it — a one-byte character above U+007F reaches
    # neither container — but \\w bypasses them.
    check search(OverMax, re("\\w")).matchSpan == 0 .. 1
    check search(OverMax & "a", re("(?i)\\w+")).matchSpan == 0 .. 1

  test "case folding does not abort":
    check search("\xF5" & "a", re("(?i)[a-z]+")).matchSpan == 1 .. 2

  test "a 0xF4 lead can decode above U+10FFFF":
    # 0xF4 0xBF 0xBF 0xBF is U+13FFFF: a four-byte character by the length
    # table, past the ceiling by the decode.
    check search("\xF4\xBF\xBF\xBF", re("\\X")).matchSpan == 0 .. 4
    check not search("\xF4\xBF\xBF\xBF", re("\\w")).found
    check not search("\xF4\xBF\xBF\xBF", re("\\p{L}")).found

  test "a case-insensitive backreference compares one as its bytes":
    # Spans read off Oniguruma 6.9.10.
    let twice = "\xF4\x90\x80\x80\xF4\x90\x80\x80"
    check search(twice, re("(?i)(.)\\1")).matchSpan == 0 .. 8
    check not search("\xF4\x90\x80\x80\xF4\x90\x80\x81", re("(?i)(.)\\1")).found

  test "word segmentation does not abort on one":
    # ``wordBreakProp`` is the lookup ``(?y{w})`` reaches, and an unguarded
    # one aborts with an uncatchable AssertionDefect rather than failing to
    # match.  Spans read off Oniguruma 6.9.10.
    check search("\xF4\xBF\xBF\xBF", re("(?y{w})\\X")).matchSpan == 0 .. 4
    check search("\xF4\x90\x80\x80a", re("(?y{w})\\X")).matchSpan == 0 .. 4
    check search("A\xF4\x7F\xA9\x0D", re("(?y{w})\\X")).matchSpan == 0 .. 1
    check search("a\xF4\xBF\xBF\xBFa", re("(?y{w}).")).matchSpan == 0 .. 1

suite "the \\Z anchor is reached the way Oniguruma reaches it":
  # ``onig_search`` resolves ANCHOR_SEMI_END_BUF by stepping back from the end
  # of the subject over continuation bytes, not by following the forward
  # ``encLen`` chain.  A ``'\\n'`` can sit inside the span its predecessor's
  # lead byte declares, and the chain steps straight over it; the jump is the
  # only thing that puts a start position there.  Spans read off Oniguruma
  # 6.9.10 (ONIG_SYNTAX_ONIGURUMA, UTF-8, onig_search).

  test "a newline hidden inside a lead byte's span is still the anchor":
    check search("\xC2\x0A", re("\\Z")).matchSpan == 1 .. 1
    check search("\xE0\xC2\x0A", re("\\Z")).matchSpan == 2 .. 2
    check search("\xF0a\x0A", re("\\Z")).matchSpan == 2 .. 2
    check search("\xC2\x0A", re("(?m)\\Z")).matchSpan == 1 .. 1

  test "an invalid lead byte still leaves the window off the chain":
    # ``"\xC0\x0A"``: the ``encLen`` chain from 0 runs 0-2, so position 1 is
    # only ever tried via the ``\Z`` window.  ``\Z`` matches at the newline
    # while ``\s\Z`` must consume a character there and does not match
    # ``"\xC0"``.  Read off Oniguruma 6.9.10 and pinned here: the
    # brute-force sweep below shares the window arithmetic, so a common-mode
    # slip of one byte either way would stay green there (too far right turns
    # 1..1 into 2..2; reaching 1 out of band invents 1..2).
    check search("\xC0\x0A", re("\\Z")).matchSpan == 1 .. 1
    check not search("\xC0\x0A", re("\\s\\Z")).found

  test "an absent operator takes the window away, as in Oniguruma":
    # Oniguruma compiles every absent operator but the range clear to a loop
    # and so counts it as unbounded, even ``(?~)`` and ``(?~|b)``, which
    # consume nothing.  With no window its scan walks the chain from 0 and
    # never lands on the ``\n`` at 1.
    for pattern in [
      "(?~)\\Z", "(?~a*)\\Z", "(?~|b)\\Z", "(?:(?~))+\\Z", "((?~))\\Z", "(?((?~))|)\\Z"
    ]:
      check re(pattern).semiEndDMax == -1
      check search("\xC0\x0A", re(pattern)).matchSpan == 2 .. 2
    # Where the operator cannot consume at all, the window stays.
    for pattern in ["(?~|)\\Z", "(?=(?~))\\Z", "(?~){0}\\Z", "(?<=(?~))\\Z"]:
      check re(pattern).semiEndDMax == 0
      check search("\xC0\x0A", re(pattern)).matchSpan == 1 .. 1

  test "the jump leaves room for what the pattern consumes":
    check search("\xC2a\x0A", re("a\\Z")).matchSpan == 1 .. 2
    check search("\xC2a\x0A", re(".\\Z")).matchSpan == 0 .. 2

  test "a newline at offset 0 is not jumped to":
    check search("\x0A", re("\\Z")).matchSpan == 0 .. 0

  test "the anchors that get no jump keep the chain's answer":
    # ``$`` is ANCHOR_END_LINE in Oniguruma and ``\\z`` ANCHOR_END_BUF;
    # neither steps back to a newline the chain hid.
    check search("\xC2\x0A", re("$")).matchSpan == 2 .. 2
    check search("\xC2\x0A", re("\\z")).matchSpan == 2 .. 2

  test "\\A wins over \\Z, as it does in onig_search's anchor chain":
    check not search("\xC2\x0A", re("\\A\\Z")).found

  test "well-formed subjects are unaffected":
    check search("ab\x0A", re("\\Z")).matchSpan == 2 .. 2
    check search("ab", re("\\Z")).matchSpan == 2 .. 2
    check search("", re("\\Z")).matchSpan == 0 .. 0

suite "the \\Z jump never skips a start position":
  # The jump to the ``\\Z`` anchor is ``minSemiEnd - semiEndDMax``, so both
  # ends have to be right: the landing position must stay inside the subject,
  # and ``semiEndDMax`` must be a real upper bound on what the pattern eats.
  # Where it is not, the leftmost match is skipped or lost entirely.

  test "a truncated sequence pushes the start past the end, as in Oniguruma":
    # The lead byte declares four bytes and the subject holds three.
    # ``onig_search`` right-adjusts the landing position past the end and
    # gives up (``start > range``), so a pattern that cannot match from the
    # anchor's own position finds nothing (libonig 6.9.10).  ``\Z`` alone
    # jumps to the end itself, its bound being 0.
    check not search("\xF0\x80\x80", re("a?\\Z")).found
    check search("\xF0\x80\x80", re("\\Z")).matchSpan == 3 .. 3
    check not search("\xE0\x80", re("a?\\Z")).found
    # ``\z`` jumps the same way (``ANCR_END_BUF``).
    check re("a?\\z").semiEndAnchored and re("a?\\z").semiEndBuf
    # Unbounded, the jump would land on the start, so ``\z`` is not counted
    # anchored and keeps the region and the look-behind skip.
    check not re("(?<=q)\\w+\\z").semiEndAnchored
    check not re("(?<=q)\\w+\\z").semiEndBuf
    check search("xxqabc", re("(?<=q)\\w+\\z")).matchSpan == 3 .. 6
    check not search("\xF0\x80\x80", re("a?\\z")).found
    check not search("\xE3\x9F", re("a?\\z")).found
    check search("\xE3\x9F", re("\\z")).matchSpan == 2 .. 2

  test "a step past a truncated last character leaves no start":
    # ``onig_search`` steps by the declared length while ``s < range`` and
    # tries the end only if a step lands on it, so ``\b``, ``$`` and
    # ``a*\Z`` (unbounded, so no jump) match there only through an
    # anchor's jump.
    check not search("\xF0\xF0\xA9", re("\\b")).found
    check not search("\xF0a\n", re("$")).found
    check not search("\xF0a\n", re("a*\\Z")).found
    check search("\xF0\xF0\xA9", re("\\b\\z")).matchSpan == 3 .. 3
    check search("\xE0a", re("\\z")).matchSpan == 2 .. 2
    # The anchor jumps behind a trailing run of nodes that consume nothing
    # too: Oniguruma carries a right anchor past a right side of length 0
    # (libonig 6.9.10's answers).
    for p in [
      "\\z$", "\\z()", "\\za{0}", "\\z(?i:)", "\\b\\z()\\b", "\\Z$", "\\Z()",
      "(?:\\z|\\z())",
    ]:
      check re(p).semiEndAnchored
      check search("\xF0a", re(p)).matchSpan == 2 .. 2
    check search("\xC3", re("\\z()")).matchSpan == 1 .. 1
    check search("xx\xE3\x81", re("\\Z$")).matchSpan == 4 .. 4
    check not re("\\za").semiEndAnchored
    check not re("\\z(?:a|)").semiEndAnchored
    # Branches with different anchors share none, as Oniguruma's
    # ``alt_merge_opt_anc_info`` keeps only the bits both have: no jump.
    check not re("(?:\\z|\\Z)()").semiEndAnchored
    check not search("\xF0a", re("(?:\\z|\\Z)()")).found

  test "a grapheme cluster has no byte bound":
    # ``\X`` runs over as many characters as the cluster holds, so no dmax
    # bounds it and the scan must start where it would without the jump.
    check re("\\X\\Z").semiEndDMax == -1
    check search("क्षि", re("\\X\\Z")).matchSpan == 6 .. 12
    check search("क्षि", re("\\X")).matchSpan == 0 .. 6

  test "a dot is one character wide in grapheme or word mode too":
    check re(".\\Z").semiEndDMax == 4
    check re("(?y{g}).\\Z").semiEndDMax == 4
    check re("(?y{w}).\\Z").semiEndDMax == 4
    check search("क्षि", re("(?y{g}).\\Z")).matchSpan == 9 .. 12
    check search("क्षि", re("(?y{w}).\\Z")).matchSpan == 9 .. 12

  test "a class of ASCII members and \\h are one byte wide":
    # As Oniguruma's ``anchor_dmax`` reads them.  Measured 4, the jump
    # started on the stray lead, whose sequence covered the match (libonig
    # 6.9.10's answers).
    check re("[a-z]\\Z").semiEndDMax == 1
    check re("[[:ascii:]]\\Z").semiEndDMax == 1
    check re("\\h\\Z").semiEndDMax == 1
    check re("[^a]\\Z").semiEndDMax == 4
    check re("[aé]\\Z").semiEndDMax == 4
    check re("(?i)[ab]\\Z").semiEndDMax > 1
    check re("(?iI)[ab]\\Z").semiEndDMax == 1
    check search("\xF0a", re("[a-z]\\Z")).matchSpan == 1 .. 2
    check search("\xF0abo", re("[ab]o\\z")).matchSpan == 2 .. 4
    check search("ab\x81fofooo\xF0o", re("[ab]?\\z")).matchSpan == 11 .. 11
    check search("x\xC3\xA9\x01 \xC3\x01b", re("\\x01\\h\\Z")).matchSpan == 6 .. 8
    check search("x\xE9a", re("$(?:a{0}|(?=a)\\h$(?!x))\\Z")).matchSpan == 3 .. 3

  test "an anchor in a repeat that runs at least once is the end":
    # Oniguruma keeps the body's anchors for a lower bound of 1 or more, and
    # jumps; walked, the truncated last character stepped past the end.
    for p in ["(\\z){2}", "(\\Z){1,3}", "(\\z)+", "(?:(\\z)){1,2}"]:
      check re(p).semiEndAnchored or re(p).semiEndBuf
      check search("a\xC3", re(p)).matchSpan == 2 .. 2
    check search("\xC3", re("(?!x)(?!x)(\\z){2}")).matchSpan == 1 .. 1
    check search("\xF0\xE9b", re("\\K(?!x)(\\Z){1,3}")).matchSpan == 3 .. 3
    check not re("(\\z)?").semiEndAnchored
    check not re("(\\z)?").semiEndBuf
    check not re("(\\z){0,2}").semiEndBuf

suite "caseFoldBytesAt folds as Oniguruma's mbc_case_fold does":
  # Rows read off libonig 6.9.10's ``ONIGENC_MBC_CASE_FOLD`` for UTF-8: the
  # bytes, where the character has to end, (?I), then how far it moved and
  # what it folded to.  "past the end" is reni's: libonig reads on there.
  proc fold(s: string, e: int, asciiOnly = false): (int, string) =
    var p = 0
    var buf: FoldBytes
    let n = caseFoldBytesAt(s, p, e, asciiOnly, buf)
    var folded = "past the end"
    if n >= 0:
      folded = newString(n)
      for i in 0 ..< n:
        folded[i] = buf[i]
    (p, folded)

  test "a whole character folds to its full case fold":
    check fold("ſ", 2) == (2, "s")
    check fold("\u212A", 3) == (3, "k")
    check fold("ß", 2) == (2, "ss")
    check fold("ẞ", 3) == (3, "ss")
    check fold("\u00B5", 2) == (2, "\u03BC")
    check fold("é", 2) == (2, "é")

  test "a cut one is read from the bytes before the end, and moved past whole":
    check fold("ſ", 1) == (2, "å")
    check fold("ã", 1) == (2, "ã")
    check fold("\xC3", 1) == (2, "ã")
    check fold("\xE2", 1) == (3, "past the end")
    check fold("\u212A", 1) == (3, "\u212A")
    check fold("ẞ", 2) == (3, "ẞ")

  test "a byte that leads nothing reads as its own code point":
    check fold("\xB5", 1) == (1, "\u03BC")
    check fold("\xDF", 1) == (2, "ss")

  test "an overlong ASCII letter folds from upper case only":
    check fold("\xC1\x93", 2) == (2, "s")
    check fold("\xC1\xB3", 2) == (2, "\xC1\xB3")

  test "under (?I) only an ASCII code point folds":
    check fold("\xC1\x93", 2, asciiOnly = true) == (2, "s")
    check fold("Ó", 2, asciiOnly = true) == (2, "Ó")
    check fold("\u212A", 3, asciiOnly = true) == (3, "\u212A")

suite "foldsUnevenly finds what Oniguruma unravels into branches":
  proc uneven(s: string): bool =
    foldsUnevenly(s.toRunes)

  test "a character with a fold of several":
    check uneven("ß")
    check uneven("aẞ")
    check uneven("ﬃ")
    check uneven("ᾀ")

  test "a run that folds to such a fold":
    check uneven("ss")
    check uneven("ſS")
    check uneven("xst")
    check uneven("ffi")
    check uneven("ἀι")

  test "characters that fold one for one":
    check not uneven("s")
    check not uneven("ſ")
    check not uneven("sk")
    check not uneven("\u212Ak")
    check not uneven("")

suite "case folding widens what a pattern character can consume":
  # Under ``(?i)`` a character matches a fold equivalent with a wider encoding
  # (``k`` ↔ U+212A KELVIN SIGN) and the whole of its multi-character fold
  # (``ΐ`` ↔ ``ι``+``◌̈``+``◌́``, six bytes).  Both the ``\Z`` jump and the
  # lookbehind start positions are derived from that width.

  test "a multi-character fold is reachable from the \\Z anchor":
    check search("\xCE\xB9\xCC\x88\xCC\x81", re("(?i)ΐ\\Z")).matchSpan == 0 .. 6
    check search("i\xCC\x87", re("(?i)İ\\Z")).matchSpan == 0 .. 3
    check search("եւ", re("(?i)և\\Z")).matchSpan == 0 .. 4
    check search("ss", re("(?i)ß\\Z")).matchSpan == 0 .. 2

  test "so is a fold equivalent with a wider encoding":
    check search("\xE2\x84\xAA", re("(?i)k\\Z")).matchSpan == 0 .. 3
    check search("\xC5\xBF", re("(?i)s\\Z")).matchSpan == 0 .. 2

  test "the widest ſ or K is a 4-byte overlong form":
    # The decode reads ``\xF0\x80\x85\xBF`` as ſ and ``\xF0\x82\x84\xAA`` as K,
    # and Oniguruma 6.9.10 folds both: every row below is its answer.
    const LongS = "\xF0\x80\x85\xBF"
    const Kelvin = "\xF0\x82\x84\xAA"
    check re("(?i)s\\Z").semiEndDMax == 4
    check search(LongS, re("(?i)s\\Z")).matchSpan == 0 .. 4
    check search(Kelvin, re("(?i)k\\Z")).matchSpan == 0 .. 4
    check search(LongS & LongS, re("(?i)s{2}\\Z")).matchSpan == 0 .. 8
    check search("x" & LongS, re("(?i)xs\\Z")).matchSpan == 0 .. 5
    check search(LongS & "x", re("(?<=(?i)s)x")).matchSpan == 4 .. 5
    check search(Kelvin & "x", re("(?<=(?i)k)x")).matchSpan == 4 .. 5
    check search("a" & LongS & "x", re("(?<=(?i)as)x")).matchSpan == 5 .. 6
    check search(LongS & "x", re("(?<=(?i)s|ab)x")).matchSpan == 4 .. 5
    check not search(LongS & "x", re("(?<!(?i)s)x")).found

  test "an s in a fold pair keeps a canonical bound":
    # Oniguruma matches a pair that starts a multi-character fold (``ff``,
    # ``st``) against canonical text only.  A wider bound starts the ``\Z``
    # scan on a stray lead byte before the match, which then swallows its
    # start.  Every row is Oniguruma 6.9.10's answer.  (The pair's bound as a
    # whole is still wider than Oniguruma's except for ``ff``: ``st`` is 5.)
    check re("(?i)ff\\Z").semiEndDMax == 3
    check search("\xF0aff", re("(?i)ff\\Z")).matchSpan == 2 .. 4
    check search("\xF0\xEF\xAC\x80", re("(?i)ff\\Z")).matchSpan == 1 .. 4
    check search("\xF0axff", re("(?i)xff\\Z")).matchSpan == 2 .. 5
    check search("\xF0aff", re("(?i)(?:ff|ab)\\Z")).matchSpan == 2 .. 4
    check search("\xF0aa\xEF\xAC\x86", re("(?i)st\\Z")).matchSpan == 3 .. 6
    # A ``k`` or ``s`` beside the pair, outside it, still takes a 4-byte form.
    const Pair = "ff\xF0\x82\x84\xAA\xF0\x80\x85\xBF"
    check search(Pair, re("(?i)ffks\\Z")).matchSpan == 0 .. 10
    check search(Pair & "x", re("(?<=(?i)ffks)x")).matchSpan == 10 .. 11
    # A look-behind folds a string one character for one, pairs too.
    const LongS = "\xF0\x80\x85\xBF"
    check search(LongS & LongS & "x", re("(?<=(?i)ss)x")).matchSpan == 8 .. 9
    check search(LongS & LongS & "x", re("(?<=(?i)ss|ab)x")).matchSpan == 8 .. 9
    check not search(LongS & LongS & "x", re("(?<!(?i)ss)x")).found

  test "(?I) folds nothing above U+007F":
    # Not ſ, K or a pair, and a non-ASCII character matches itself alone, so
    # every character is as wide as its own encoding.  Every row is
    # Oniguruma 6.9.10's answer.
    check re("(?iI)s\\Z").semiEndDMax == 1
    check re("(?iI)ff\\Z").semiEndDMax == 2
    check re("(?iI)é\\Z").semiEndDMax == 2
    check search("\xF0s", re("(?iI)s\\Z")).matchSpan == 1 .. 2
    check search("\xF0aas", re("(?iI)s\\Z")).matchSpan == 3 .. 4
    check search("\xF0k", re("(?iI)k\\Z")).matchSpan == 1 .. 2
    check search("\xF0aff", re("(?iI)ff\\Z")).matchSpan == 2 .. 4
    check search("\xF0aé", re("(?iI)é\\Z")).matchSpan == 2 .. 4
    check search("\xF0axé", re("(?iI)xé\\Z")).matchSpan == 2 .. 5
    check search("\xF0aß", re("(?iI)ß\\Z")).matchSpan == 2 .. 4
    check search("\xF0aK", re("(?iI)K\\Z")).matchSpan == 2 .. 5
    check search("ffx", re("(?iI)(?<=ff)x")).matchSpan == 2 .. 3
    check search("\xC5\xBFx", re("(?iI)(?<!s)x")).matchSpan == 2 .. 3
    # A non-ASCII look-behind body is fixed-length, so the start is two bytes
    # back, not one character: an overlong ``é`` there does not count.
    check search("éx", re("(?iI)(?<=é)x")).matchSpan == 2 .. 3
    check search("éax", re("(?iI)(?<=éa|b)x")).matchSpan == 3 .. 4
    check not search("\xE0\x83\xA9x", re("(?iI)(?<=é)x")).found
    check search("\xE0\x83\xA9x", re("(?iI)(?<!é)x")).matchSpan == 3 .. 4

  test "an ASCII literal keeps its narrow bound":
    check re("(?i)a\\Z").semiEndDMax == 1
    check re("a\\Z").semiEndDMax == 1

  test "a lookbehind of a folding character is not fixed-length by its fold equivalents":
    # Inside a look-behind Oniguruma folds one character for one, so the
    # widths that differ are those of a fold equivalent: ``ſ`` for ``s``,
    # ``ẞ`` for ``ß``, U+1FD3 for ``ΐ``.  Every row is Oniguruma 6.9.10's
    # answer.
    check search("\xE1\xBF\x93x", re("(?<=(?i)ΐ)x")).matchSpan == 3 .. 4
    check search("\xC5\xBFx", re("(?<=(?i)s)x")).matchSpan == 2 .. 3
    check search("\xE2\x84\xAAx", re("(?<=(?i)k)x")).matchSpan == 3 .. 4
    check search("ẞx", re("(?<=(?i)ß)x")).matchSpan == 3 .. 4
    check search("ßx", re("(?<=(?i)ẞ)x")).matchSpan == 2 .. 3

  test "a lookbehind applies no multi-character fold":
    # Not a fold source's expansion, nor one subject character for a pair,
    # either way round, in a string or a literal (``unravel_cf_look_behind_add``).
    check not search("\xCE\xB9\xCC\x88\xCC\x81x", re("(?<=(?i)ΐ)x")).found
    check not search("ßx", re("(?<=(?i)ss)x")).found
    check not search("ssx", re("(?<=(?i)ß)x")).found
    check not search("ssx", re("(?i)(?<=aß|ß)x")).found
    check not search("ﬁx", re("(?i)(?<=fi)x")).found
    check search("ssx", re("(?i)(?<!ß)x")).matchSpan == 2 .. 3
    check search("ßx", re("(?i)(?<!ss)x")).matchSpan == 2 .. 3
    # So a pair there is fixed-length, and a fold source one character wide
    # (``ß``, ``ẞ``, or a 4-byte overlong form of either).
    check search("FIx", re("(?i)(?<=fi)x")).matchSpan == 2 .. 3
    let fi = re("(?i)fi")
    check lengthBounds(fi.ast, fi.flags, behind = true) ==
      LenBounds(maxLen: 2, fixedLen: 2)
    let sharpS = re("(?i)ß")
    check lengthBounds(sharpS.ast, sharpS.flags, behind = true) ==
      LenBounds(maxLen: 4, fixedLen: -1)
    check search("\xF0\x81\xBA\x9Ex", re("(?i)(?<=ẞ)x")).matchSpan == 4 .. 5
    # A look-behind inside a look-ahead is read the same way.
    check not search("ssx", re("(?i)(?=(?<=ß)x)")).found
    # A group written inside one keeps the reading where a call runs it.
    check not search("ẞxss", re("(?i)(?<=(ß))x\\g<1>")).found
    check search("ẞxẞ", re("(?i)(?<=(ß))x\\g<1>")).matchSpan == 3 .. 7

  test "a fold source in a lookbehind is a class or its own bytes":
    # A class of the characters sharing its fold, read leniently, where
    # another does (``ß`` and ``ẞ``, ``ﬅ`` and ``ﬆ``); its own bytes where
    # none does (``ﬁ``, ``ŉ``).  Oniguruma 6.9.10's answers.
    check search("\xE0\x83\x9Fx", re("(?i)(?<=ß)x")).matchSpan == 3 .. 4
    check search("\xF0\x8F\xAC\x86x", re("(?i)(?<=ﬅ)x")).matchSpan == 4 .. 5
    check search("ﬆx", re("(?i)(?<=ﬅ)x")).matchSpan == 3 .. 4
    check not search("\xF0\x8F\xAC\x81x", re("(?i)(?<=ﬁ)x")).found
    check not search("\xF0\x8F\xAC\x81x", re("(?i)(?<=aﬁ|ﬁ)x")).found
    check not search("\xE0\x85\x89x", re("(?i)(?<=ŉ)x")).found
    check search("\xF0\x8F\xAC\x81x", re("(?i)(?<!ﬁ)x")).matchSpan == 4 .. 5
    check search("ﬁx", re("(?i)(?<=ﬁ)x")).matchSpan == 3 .. 4
    # Any of the 104 fold sources, not only those the matcher expands: ``ﬓ``
    # shares its fold with none, ``ᾀ`` with ``ᾈ``.
    check not search("\xF0\x8F\xAC\x93x", re("(?i)(?<=ﬓ)x")).found
    check not search("a\xF0\x8F\xAC\x93x", re("(?i)(?<=aﬓ)x")).found
    check search("aﬓx", re("(?i)(?<=aﬓ)x")).matchSpan == 4 .. 5
    check search("\xF0\x81\xBE\x88x", re("(?i)(?<=ᾀ)x")).matchSpan == 4 .. 5

suite "the reverse fold reads a run of literals, groups and all":
  # One subject character can stand for two or three pattern characters
  # (``ﬀ`` for ``ff``), and what makes a run a run is that the characters are
  # literals next to each other.  A plain ``(?:...)`` around some of them
  # says nothing about the language, so it may not break the run either --
  # Oniguruma 6.9.10 folds through one, and every case below was checked
  # against it.

  const Ff = "\u{FB00}" ## ﬀ, the one character that folds to ``ff``.

  test "a non-capturing group does not break the run":
    for pattern in [
      "(?i)ff", "(?i)f(?:f)", "(?i)(?:f)f", "(?i)(?:f)(?:f)", "(?i)(?:ff)",
      "(?i)f(?:(?:f))", "(?i)(?:f(?:f))", "(?i)a|f(?:f)",
    ]:
      check search(Ff, re(pattern)).matchSpan == 0 .. 3
    # Three characters, and the group may fall at either seam.
    for pattern in ["(?i)ffi", "(?i)ff(?:i)", "(?i)f(?:fi)", "(?i)(?:ff)i"]:
      check search("\u{FB03}", re(pattern)).matchSpan == 0 .. 3

  test "but everything that is not a plain group does":
    # Each of these is ``NONE`` in Oniguruma too.  A capture, a class, a
    # quantifier, an atomic or flag scope, an assertion or an empty group
    # all keep the two characters apart.
    for pattern in [
      "(?i)(f)(f)", "(?i)[f][f]", "(?i)f[f]", "(?i)f{2}", "(?i)f+", "(?i)(f)+",
      "(?i)ff?", "(?i)(?:f){1}", "(?i)f(?>f)", "(?i)f(?i:f)", "(?i)f(?m:f)",
      "(?i)f(?=f)f", "(?i)f\\Kf", "(?i)f(?:)f",
    ]:
      check not search(Ff, re(pattern)).found
    # The expansion has to be consumed whole: ``ffi`` is three characters and
    # two of them are not a match for ﬃ.
    check not search("\u{FB03}", re("(?i)ff")).found

  test "an unnamed capture demoted to a group still breaks it":
    # A named capture anywhere demotes the unnamed ones to ``(?:...)``, but
    # they were written as captures and Oniguruma keeps folding out of them.
    # So the group flattening has to happen before the demotion, not after.
    check not search("z" & Ff, re("(?i)(?<x>z)(f)(f)")).found
    check search("z" & Ff, re("(?i)(?<x>z)ff")).matchSpan == 0 .. 4
    check search("z" & Ff, re("(?i)(?<x>z)f(?:f)")).matchSpan == 0 .. 4

  test "the length analysis follows the run through the groups":
    # A run that can be matched by one wider character is no longer
    # fixed-length, so the ``\Z`` scan may not skip the only position it can
    # start from.  It used to depend on the two ``f``s being written as bare
    # neighbours.  A look-behind folds one character for one, so there the
    # run takes no ``ﬀ`` however it is written (Oniguruma 6.9.10).
    for pattern in ["(?<=(?i)ff)x", "(?<=(?i)f(?:f))x", "(?<=(?i)(?:f)(?:f))x"]:
      check not search(Ff & "x", re(pattern)).found
    for pattern in ["(?i)ff\\Z", "(?i)f(?:f)\\Z", "(?i)(?:ff)\\Z"]:
      check search("x" & Ff, re(pattern)).matchSpan == 1 .. 4
    # Three characters: the window has to leave room for the fold width.
    for pattern in ["(?i)ffi\\Z", "(?i)f(?:fi)\\Z"]:
      check search("x" & "\u{FB03}", re(pattern)).matchSpan == 1 .. 4

  test "flattening a group leaves a pattern that folds nothing alone":
    # The wrapper goes whether or not ``(?i)`` is on, so the ordinary
    # readings have to survive it.
    check search("abc", re("a(?:b)c")).matchSpan == 0 .. 3
    check search("abc", re("(?:a)(?:b)(?:c)")).matchSpan == 0 .. 3
    check not search("ac", re("a(?:b)c")).found
    check search("abc", re("a(?:b|x)c")).matchSpan == 0 .. 3
    check search("axc", re("a(?:b|x)c")).matchSpan == 0 .. 3
    check search("abbc", re("a(?:b){2}c")).matchSpan == 0 .. 4
    check search("ab", re("(?:a)(?:b)")).matchSpan == 0 .. 2
    # A backreference still counts the captures it always did.
    check search("abab", re("(?:x)?(ab)\\1")).matchSpan == 0 .. 4

  test "a fold reached part way into an ASCII run":
    # An ASCII run compares as bytes, so the wider character has to pull it
    # back onto the character walk wherever it falls.  Checked against
    # Oniguruma 6.9.10.
    check search("ma\xC3\x9F", re("(?i)mass")).matchSpan == 0 .. 4
    check search("ma\xC3\x9Fx", re("(?i)mass")).matchSpan == 0 .. 4
    check search("a\xC3\x9Fx", re("(?i)assx")).matchSpan == 0 .. 4
    check search("as\xE2\x84\xAA", re("(?i)ask")).matchSpan == 0 .. 5
    check search("a\xC5\xBFs", re("(?i)ass")).matchSpan == 0 .. 4
    check search("x\xEF\xAC\x83", re("(?i)xffi")).matchSpan == 0 .. 4
    check not search("ma\xC3\x9F", re("(?i)mast")).found

suite "extractFirstChar does not look past a consuming ^ subtree":
  # A subtree such as (^a*) reports fcLineStart yet can consume input, so the
  # following child's byte is not the pattern's first byte.  Using it as a
  # scan hint skipped every valid start position.

  test "capture containing ^ and a quantifier still matches":
    let m = search("aab", re("(^a*)b"))
    check m.found
    check m.matchSpan == 0 .. 3
    check m.boundaries[1].a == 0
    check m.boundaries[1].b == 2

  test "hint is fcLineStart, not the byte after the subtree":
    let r = re("(^a*)b")
    check r.firstCharInfo.kind == fcLineStart

  test "per-alternative hints are sound too":
    let m = search("aab", re("z|(^a*)b"))
    check m.found
    check m.matchSpan == 0 .. 3

  test "a bare ^ is still looked past for a byte hint":
    let r = re("^(a)b")
    check r.firstCharInfo.kind == fcByte
    check r.firstCharInfo.byte == uint8('a')

suite "a character's length comes from its lead byte alone":
  # Oniguruma reads the length out of a table indexed by the lead byte and
  # never checks the bytes after it.  ``encLen`` is that table, and the
  # matcher, both scan loops and the first-byte hints are all defined in
  # terms of it.

  test "a stray continuation byte is a character of its own":
    check search("\x0A\x85", re("\\N")).matchSpan == 1 .. 2
    check search("\x80", re("[^a]")).matchSpan == 0 .. 1
    check search("\xFF", re("\\w")).matchSpan == 0 .. 1

  test "the bytes after a lead byte are not checked":
    # 0xE3 declares three bytes, so "a" is swallowed into the character at 0.
    check search("\xE3\x81\x61", re(".")).matchSpan == 0 .. 3
    check not search("\xE3\x81\x61", re("[a]")).found

  test "0xF5 and up begin nothing, so they are one byte":
    check search("\xF5\x80\x80\x80", re(".")).matchSpan == 0 .. 1
    check search("\xF8", re(".")).matchSpan == 0 .. 1

  test "a sequence truncated by the end of the subject is no character":
    check not search("\xE0\x83", re(".")).found
    check not search("\xC0", re("\\X")).found
    check search("\x61\xC0", re("a")).matchSpan == 0 .. 1
    check not search("\x61\xC0", re("a.")).found

  test "the scan steps a whole character at a time":
    # 0xC0 declares two bytes, so offset 1 is inside it and never tried.
    check not search("\xC0\x31", re("[0-9]")).found
    check search("\xC0\xC0\x31", re("[0-9]")).matchSpan == 2 .. 3

suite "a class picks its container by encoded length":
  # A compiled class keeps its members below U+0080 in a byte set and the
  # rest in a code-point range list, and chooses between them by the
  # character's *length*, not its value.  So an overlong sequence that spells
  # an ASCII code point reaches the range list, which cannot hold it.

  test "an overlong sequence matches no ASCII class member":
    # "\xC0\xB1" spells U+0031 to the decoder, yet no ASCII class sees it.
    check not search("\xC0\xB1", re("[0-9]")).found
    check not search("\xC0\xB1", re("\\d")).found
    check not search("\xC0\xB1", re("\\h")).found
    check not search("\xC0\xB1", re("[[:xdigit:]]")).found
    check not search("\xC0\xB1", re("[[:ascii:]]")).found
    check not search("\xC0\xB1", re("\\x{31}")).found

  test "but negation still applies over the miss":
    check search("\xC0\xB1", re("[^1]")).matchSpan == 0 .. 2
    check search("\xC0\xB1", re("\\D")).matchSpan == 0 .. 2
    check search("\xC0\xB1", re("[^a]")).matchSpan == 0 .. 2

  test "an overlong sequence above U+007F does reach the ranges":
    # "\xE0\x83\xA9" spells U+00E9, which the range list can hold.
    check search("\xE0\x83\xA9", re("[\xC3\xA9]")).matchSpan == 0 .. 3
    check search("\xE0\x83\xA9", re("\\p{L}")).matchSpan == 0 .. 3
    check search("\xE0\x83\xA9", re("[[:alpha:]]")).matchSpan == 0 .. 3

  test "a one-byte character above U+007F reaches neither container":
    check not search("\x85", re("[\\x{85}]")).found
    check not search("\x80", re("[[:^ascii:]]")).found
    check not search("\xFE", re("[[:alpha:]]")).found

  test "except through a range written across the ASCII boundary":
    # Oniguruma fills the byte set up to 0xFF when the range starts below
    # U+0080, so [a-ÿ] accepts a stray 0xFF byte that [ÿ] rejects.
    check search("\xFF", re("[a-\xC3\xBF]")).matchSpan == 0 .. 1
    check search("\x80", re("[a-\xC3\xBF]")).matchSpan == 0 .. 1
    check not search("\xFF", re("[\xC3\xBF]")).found
    check not search("\x80", re("[\\x{80}-\\x{FF}]")).found

  test "\\w and \\W read the code point instead of a container":
    # OP_WORD tests the decoded value directly, so it disagrees with the
    # class spelling of the same thing.  Oniguruma does too.
    check search("\xC0\xB1", re("\\w")).matchSpan == 0 .. 2
    check not search("\xC0\xB1", re("[\\w]")).found
    check not search("\xC0\xB1", re("[[:word:]]")).found
    # 0xFE is U+00FE, a letter, so \\W rejects it while \\W accepts 0x80.
    check not search("\xFE", re("\\W")).found
    check search("\x80", re("\\W")).matchSpan == 0 .. 1

suite "a case-sensitive literal is compared as bytes":
  test "an overlong spelling of the same code point does not match":
    check not search("\xC0\xB1", re("1")).found
    check not search("\xE0\x83\xA9", re("\xC3\xA9")).found

  test "but (?i) compares code points, through the class containers":
    check search("\xE0\x83\xA9", re("(?i)\xC3\xA9")).matchSpan == 0 .. 3
    check not search("\xC1\xA1", re("(?i)a")).found

  test "a literal prefix is searched for as bytes, so it may start mid-character":
    # Oniguruma's exact-string optimization ignores character boundaries.
    check search("\xC0\x31", re("1")).matchSpan == 1 .. 2
    check search("\xC0\x61\x62", re("ab")).matchSpan == 1 .. 3
    # A pattern that gets no such prefix walks characters instead.
    check not search("\xC0\x31", re("[1]")).found
    check not search("\xC0\x31", re("1|2")).found

  test "the prefix is found past what consumes nothing, as Oniguruma's is":
    # Oniguruma carries the exact string past a node of length 0, so ``f``
    # at 1, inside the three bytes ``\xE9`` declares, is still tried there.
    for p in [
      "(\\b)?f", "(\\b)*f", "(\\b)??f", "(\\b|)f", "()f", "(?:)f", "(?i:)f", "(^)?f",
      "(\\B)?f", "((?=f))f", "((?!x))f", "(?:(*FAIL)|)f", "a{0}f", "(a{0})f", "()+f",
      "(?:(\\b)?)+f", "(?<n>\\b)?f", "(\\b)?\\Kf", "(\\b)?(?:f|f)", "(?>f)",
      "(?>(\\b)?f)",
    ]:
      check search("\xE9foo", re(p)).matchSpan == 1 .. 2
    check search("\xE9foo", re("(\\b)?fo")).matchSpan == 1 .. 3
    check search("\xE9foo", re("(?>f)o")).matchSpan == 1 .. 3
    check search("\xE9\xC3\xA9", re("(\\b)?\xC3\xA9")).matchSpan == 1 .. 3
    check search("\xE9foo", re("(\\<)?f", {rfWordBeginEnd})).matchSpan == 1 .. 2
    # Not past a node that may consume, nor where the anchor itself fails
    # there (``\xE9fo`` decodes to a word character).
    for p in [
      "(\\b)?(?:f|g)", "(a)?f", "x?f", "(\\b)f", "(\\b)+f", "(?i)(\\b)?f", "(\\b)?f\\1"
    ]:
      check not search("\xE9foo", re(p)).found

  test "an alternation keeps its prefix only where Oniguruma's slots agree":
    # Oniguruma merges a branch that is one string (``sb``) only with another
    # such branch, and a string read in a list (``sm``) only with another;
    # a leading positive look-ahead's string fits both.
    for p in [
      "f|f",
      "(f)|f",
      "f+|f",
      "(?>f)|f",
      "fo|f",
      "()f|()f",
      "\\bf|\\Bf",
      "(\\b)?f|()f",
      "f()|f()",
      "(?=f)f|f",
      "f|(?=f)f",
      "(?=f)f|\\bf",
      "()(?=f)f|f",
      "((?=f))f|f",
      "(\\b)?f|(?=f)f",
      "(?:f|f)|f",
      "f(?i)|f",
      # A trailing ``(?i:)`` makes a list, and so does a ``(?:...)`` reni
      # splices into a string; one that is the whole branch does not.
      "f()|f(?i:)",
      "f(?-i:)|f()",
      "(?:f(?i))|f()",
      "f(?:o)|()fo",
      "(?:f)o|fo()",
      "(?:f)(?:o)|f(?:o)",
      "(?:fo)|fo",
      # A leading look-ahead's string survives the inner merge.
      "(?=f)(?:f|f())",
      "(?=f)(?:()f|f)",
      "(?=f)(?:f|f())o",
      "(?=f)(?:f|f())|(?=f)f",
    ]:
      check search("\xE9foo", re(p)).matchSpan.a == 1
    for p in [
      "()f|f", "f|()f", "(?:)f|f", "(?i:)f|f", "a{0}f|f", "(\\b)?f|f", "(?:()f|f)o",
      "()fo|fa", "\\bf|f", "^f|f", "(?!x)f|f", "f$|f", "f\\b|f", "f|f()", "foo|fo(o)",
      "f+o|fo", "(\\bf)|(f)", "(?:f|\\bf)|f", "()f|()f|f", "(?:(?=f)|)f|f",
      "(?=[f])f|f", "(?=g)f|f", "f(?i:)|f", "(?:f(?i))|f", "f(?:o)|fo", "(?:f)o|fo",
      "(?:f)(?:o)|fo", "f(?:o)()|fo",
    ]:
      check not search("\xE9foo", re(p)).found

  test "a character written as a code is a string node of its own":
    # Oniguruma gives ``\t``, ``\xHH``, ``\x{..}`` and octal escapes a string
    # node each, and starts another after one: ``f\x6f`` is a list.  ``\.``
    # stays in the string.
    for p in [
      r"f\x6f|()fo", r"\x66o|()fo", r"\x66\x6f|()fo", r"\x{66 6f}|()fo", r"f\146|()fo",
      r"f\o{146}|()fo", r"\x66oo|()foo", r"\bf\x6f|f\x6f", r"(?!g)f\b|\x66o",
    ]:
      check search("\xE9foo", re(p)).matchSpan.a == 1
    check search("\xE9f.o", re(r"f\.|f\.")).matchSpan == 1 .. 3
    check search("\xE9f\to", re(r"\bf\t|f\t")).matchSpan == 1 .. 3
    for p in [r"f\x6f|fo", r"\x66o|fo", r"\x{66 6f}|fo", r"f\146|fo", r"\x66oo|foo"]:
      check not search("\xE9foo", re(p)).found
    check not search("\xE9f.o", re(r"f\.|()f\.")).found

  test "a repeat of a parted string stays a repeat of a list":
    check search("\xE9fofo", re(r"(?:(?:f)o){2}|\bfofo")).matchSpan == 1 .. 5
    check search("\xE9fofo", re("(?:f(?:o)){2}|()fofo")).matchSpan == 1 .. 5
    check not search("\xE9fofo", re("(?:f(?:o)){2}|fofo")).found
    # Read as that repeat by the optimizer port only: the matcher and the
    # search hints take it written out, as for the same repeat without the
    # parts.
    check re(r"(?:e\x20){2}t").leadLit.str == "e e t"
    check re(r"(?:(?:f)o){2}x").leadLit.str == "fofox"
    check search("a e e t", re(r"(?:e\x20){2}t")).matchSpan == 2 .. 7
    # A repeat of such a repeat stays one.
    check search("\xE9fofofofo", re(r"(?:(?:(?:f)o){2}){2}|\bfofofofo")).matchSpan ==
      1 .. 9

  test "a leading look-ahead keeps its string, and only its own":
    check search("\xE9foo", re(r"(?=f)(?:(?:f|\bf)|f)")).matchSpan == 1 .. 2
    check search("\xE9foo", re(r"(?=f)(?:f|(?:f|\bf))")).matchSpan == 1 .. 2
    # The branch after the look-ahead lost its string in the inner merge:
    # only ``sb`` holds the look-ahead's, which ``^f`` (``sm``) does not meet.
    check not search("\xE9foo", re("(?=f)(?:()f|f)|^f")).found
    # What follows the look-ahead is measured in full, so the string a
    # fixed distance on keeps its place: no early stop at ``[a-z]``.
    for p in ["(?=a)(?:[a-z]|axyz)zzzz", "(?=a)(?:[a-z]|\\w\\w\\w\\w)zzzz"]:
      check search("\xE9azzzz", re(p)).matchSpan == 1 .. 6
    check search("\xE9azzzz", re("((?=a))(?:[a-z]|axyz)zzz")).matchSpan == 1 .. 5

  test "nested look-aheads compile in linear time":
    var p = "f"
    for _ in 1 .. 60:
      p = "(?=" & p & ")f|f"
    check search("xfoo", re(p)).matchSpan == 1 .. 2

  test "a list keeps the string Oniguruma rates best, not the leading one":
    # A later string at a fixed distance wins (``oo`` over ``f``), and
    # Oniguruma steps ``dmin`` characters to the first place it may sit,
    # which jumps past the ``oo`` at 2: no start inside ``\xE9``.
    for p in [
      "()f|f(o|p)foobar", "()f|f(?=foo)o?", "(f)(o(o))|()(f)f+", "()f|f(?:(?:f)o){2}",
      "(?:f)(?:(?:f)o){2}|()f", "((f)(o(o)))", "()((f)(o(o)))", "(\\b)?f((?>o)\\x6f)",
    ]:
      check not search("\xE9foo", re(p)).found
    check not search("\xE9ofoo", re("(?>o)((?:fo)())")).found
    check search("\xE9foo", re("()(o)|(o)(}())")).matchSpan == 3 .. 4
    # One a variable distance away loses to the leading one, and a class of
    # one-byte members is one byte wide.
    check search("\xE9foo", re("of*|o.fo")).matchSpan == 2 .. 3
    check search("\xE9foo", re("(o)f*|o[fo]fo")).matchSpan == 3 .. 4

  test "a leading look-ahead's string is the prefix":
    for p in ["(?=f)(?i)f|f", "(?=f)(?:f|g)", "(?=f)\\w", "(?=f).", "f|(?:(?=f)o)"]:
      check search("\xE9foo", re(p)).matchSpan == 1 .. 2

  test "a group holding a list is spliced into the list past its first element":
    # As Oniguruma's parser does: ``()(?:(?=f)o)`` is the list
    # ``()``, ``(?=f)``, ``o``, where the look-ahead's string leads.
    check search("\xE9foo", re("f|()(?:(?=f)o)")).matchSpan == 1 .. 2
    check not search("\xE9foo", re("f|(?:(?=f)o)()")).found
    # A demoted capture is not spliced: Oniguruma replaces it by its body
    # after parsing, a list of its own.
    check not search("\xE9ofoo", re("(?<z>)o((?=f)fo)")).found
    check not search("\xE9ofoo", re("o((?=f)fo)")).found

  test "strings that meet across a splice join":
    # ``reduce_string_list``: ``o`` and ``ff`` are one string ``off``, which
    # rates above the leading ``fo``; with ``()`` between, they stay apart.
    check not search("\xE9foo", re("fo[a-z](?:(?=o)o)ff|fo()")).found
    check search("\xE9foo", re("fo[a-z](?:(?=o)o)()ff|fo()")).matchSpan == 1 .. 3
    # A written-out repeat (``o{2}``) joins nothing: Oniguruma writes it out
    # after joining.
    check search("\xC3foo", re("(?:fo|f\u00E9)o(?:(?=o)o)o{2}|(?=f)(?:fo|f\u00E9)")).matchSpan ==
      1 .. 3

  test "a later string is searched for at its distance, as Oniguruma does":
    # Oniguruma rates the later ``longstring`` best, 4 bytes past the start,
    # and tries the start 4 bytes before a hit, at a character head by the
    # continuation bits around it: the ``f`` inside ``\xE9``'s bytes is one.
    let r = re("foo(?:a|b)longstring")
    check not r.literalScan
    check r.distExact.active and r.distExact.bytes == "longstring"
    check (r.distExact.dmin, r.distExact.dmax) == (4, 4)
    check search("xx fooalongstring", r).matchSpan == 3 .. 17
    check search("\xE9fooalongstring fooblongstring", r).matchSpan == 1 .. 15
    var spans: seq[string]
    for m in findAll("\xE9fooalongstring fooblongstring fooalongstring", r):
      spans.add($m.matchSpan.a & ".." & $m.matchSpan.b)
    check spans == @["1..15", "16..30", "31..45"]
    # Each answer below is libonig 6.9.10's.
    check search("\xE9fofoobar", re("f(o|p)foobar")).matchSpan == 1 .. 9
    check search("\xC3abcefghij", re("ab[cd]efghij")).matchSpan == 1 .. 10
    check search("\xE9fopxyzabc", re("fo(o|p)xyzabc")).matchSpan == 1 .. 10
    check search("\xC3foofoobar", re("f(?:o|p)ofoobar")).matchSpan == 1 .. 10
    check search("\xC3foo", re("(?:f|g)oo")).matchSpan == 1 .. 4
    check search("\xC3foo", re("[f]oo")).matchSpan == 1 .. 4
    check search("\xE9foo", re("f?o")).matchSpan == 1 .. 3
    check search("\xE9\nabcefgh", re("^ab(c|d)efgh")).matchSpan == 2 .. 9
    # The step of ``dmin`` characters from the scan position jumps past a
    # hit a character walk would try: ``oo`` at 2, one past ``\xE9``'s start.
    check not search("\xE9foo", re("[f]oo")).found
    check not search("\xE9foo", re("[f]x?oo")).found
    check search("\xE9fooo", re("[f]o?oo")).matchSpan == 1 .. 5
    # The required-byte region moves the loop only where its chain lands on
    # the stop and no hit stands off the chain past it: from 2 the step
    # 2 -> 3 -> 7 jumps the ``o`` at 6 that the loop from 1 finds.
    check search("b\x80o\xF0abo", re("(?:ab|cd)o")).matchSpan == 4 .. 7

  test "a POSIX or property class of ASCII members is one byte wide":
    # Oniguruma builds these as classes of one-byte members, so a string
    # after one sits one byte in.  Measured 1..4 bytes, the window opened
    # on the stray ``\xF0`` at 3, whose declared length stepped past the
    # start at 6.  libonig 6.9.10's answers.
    for p in [
      "\\p{ASCII}xy", "\\P{^ASCII}xy", "[[:ascii:]]xy", "[[:xdigit:]]xy",
      "\\p{XDigit}xy", "\\p{AHex}xy", "[\\w&&\\p{ASCII}]xy",
    ]:
      let r = re(p)
      check r.distExact.active and (r.distExact.dmin, r.distExact.dmax) == (1, 1)
    check search("b\xE9-\xF0-x-xy\xF0", re("\\p{ASCII}xy")).matchSpan == 6 .. 9
    check search("b\xE9-\xF0-x-xy\xF0", re("\\P{^ASCII}xy")).matchSpan == 6 .. 9
    check search("b\xE9-\xF0-x-axy\xF0", re("\\p{AHex}xy")).matchSpan == 7 .. 10
    check search("b\xE9-\xF0-x-axy\xF0", re("[[:xdigit:]]xy")).matchSpan == 7 .. 10
    check search("b\xE9-\xF0-x-axy\xF0", re("[\\w&&\\p{ASCII}]xy")).matchSpan == 7 .. 10
    check search("x\xF0\xF0\xE2\xE2b!x", re("[[:ascii:]]!x")).matchSpan == 5 .. 8
    check search("\xE9aaxbcdef", re("a[[:ascii:]]bcdef")).matchSpan == 2 .. 9
    # A negation of every character past ASCII, nested, holds ASCII members
    # only.  It still takes a stray ``\x80``, so it gets no byte map.
    check re("[\\w&&[^\\p{^ASCII}]]xy").distExact.dmax == 1
    check search("x\x80\x80-\xE9\xF0  yxy\xC3y\xE2", re("[\\w&&[^\\p{^ASCII}]]xy")).matchSpan ==
      8 .. 11
    check search(
      "\xF0 \xE2\xC3xaxy\xF0\xE2a", re("[\\x00-\\x7f&&\\w][\\w&&[^\\p{^ASCII}]]xy")
    ).matchSpan == 4 .. 8
    check search("\x80", re("[^\\p{^ASCII}]")).matchSpan == 0 .. 1
    # The rest of the POSIX classes and the properties reach past ASCII.
    check re("[[:alpha:]]xy").distExact.dmax == 4
    check re("\\p{Greek}xy").distExact.dmax == 4
    check re("[[:^ascii:]]xy").distExact.dmax == 4
    check re("\\P{ASCII}xy").distExact.dmax == 4

  test "a byte map that rates above the string walks characters":
    # ``[f]`` at 0..0 rates 200/6 = 33 against the one-byte ``o`` 1..2 bytes
    # in at 60 * 500 / 1000 = 30: Oniguruma looks for ``f`` by a character
    # walk (``map_search``), which never lands inside ``\xE9``.
    for (p, subject) in [
      ("[f]o?o", "\xE9foo"),
      ("[f]o??o", "\xE9foo"),
      ("[f](?:o|)o", "\xE9foo"),
      ("[f]x?o", "\xE9fxo"),
      ("(?:f|\\bf)o?o", "\xE9foo"),
    ]:
      check not search(subject, re(p)).found
    # A map past the start is searched for at its distance as a string is.
    let r = re("..[f]")
    check r.distExact.isMap and r.distExact.map == {uint8('f')}
    # A map of a rare control character beats a string at the start too:
    # ``\x01`` rates 200/1, at 0..0 or 1..1 (``a[\x01]``).  Each answer
    # below is libonig 6.9.10's.
    for (p, subject) in [
      ("\\x01", "\xC3\x01"),
      ("()\\x01", "\xC3\x01"),
      ("(?:)\\x01", "\xC3\x01"),
      ("(\\b)?\\x01", "\xC3\x01"),
      ("a[\\x01]", "\xE2a\x01"),
      ("(?:)a[\\x01]", "\xE2a\x01"),
    ]:
      check not re(p).literalScan
      check not search(subject, re(p)).found
    # A longer string still wins.
    check re("()\\x01\\x02\\x03\\x04").literalScan
    check search("\xC3a\x01", re("()a\\x01")).matchSpan == 1 .. 3

  test "a later string past an unbounded length still fills an empty slot":
    # ``fo`` sits at an unbounded distance, but beats the ``[a-zA-Z]`` map,
    # whose value is over 200 (``200 / value`` is 0): Oniguruma walks
    # characters rather than looking for the map at 1..4.  libonig 6.9.10.
    check not re(".[a-zA-Z]x*fo").distExact.active
    check search("\xF0b\xF0\xA9\xA9xfoof", re(".[a-zA-Z]x*fo")).matchSpan == 4 .. 8
    check search("\xC3\xE2\xE2\xC3Zfoofoo \xA9Z", re(".[a-zA-Z]x*foo")).matchSpan ==
      6 .. 11

  test "a one-byte distance string":
    # Found by ``memchr``; ``findNeedle`` takes two bytes or more.  libonig
    # 6.9.10's answers.
    check re("..o").distExact.bytes == "o"
    check search("\xE9xfoo", re("..o")).matchSpan == 0 .. 5
    check search("xyzo", re("..o")).matchSpan == 1 .. 4
    check not search("\xE9\xA9xo", re("..o")).found

  test "an absent function has no upper bound to the optimizer":
    # Oniguruma builds ``(?~)`` and ``(?~X)`` around a ``\O*`` loop, and the
    # range cutter ``(?~|X)`` around a repeat: the ``a`` after them sits at
    # an unbounded distance, not at the start, so the scan walks characters
    # and never tries the ``a`` inside ``\xC0``'s bytes.  ``(?~|)`` is zero
    # width.  libonig 6.9.10's answers.
    check not search("\xC0a\n", re("(?~)a")).found
    check not search("\xC0a\n", re("(?~|b)a")).found
    check search("\xC0a\n", re("(?~|)a")).matchSpan == 1 .. 2
    check search("xa", re("(?~)a")).matchSpan == 1 .. 2

  test "the distance search jumps to the starts a match can begin at":
    # Starts the first byte or ``\G`` rules out are not tried, and the
    # stretches between the allowed ones are jumped.  Each answer below is
    # libonig 6.9.10's.
    let r = re("[QZ].the")
    check r.distExact.active and r.distExact.bytes == "the"
    let filler = "where the other thing is said to be on the road ".repeat(2000)
    check not search(filler, r).found
    check search(filler & "Zxthe", r).matchSpan == filler.len .. filler.len + 5
    check search("xx\xE3xQthe Zxthe", r).matchSpan == 9 .. 14
    check search("xZxthe", re("\\G[QZ].the"), start = 1).matchSpan == 1 .. 6
    check not search("xZxthe", re("\\G[QZ].the")).found
    # The ``Q`` inside the bytes ``\xE3`` declares is a start the loop from
    # 0 steps over: no jump lands on it.
    for (p, subject) in [
      ("[QZ].the", "xx\xE3Qxthe"), ("[QZ]th", "\xE3Qthe"), ("[QZ].the", "\xE3Qxthe")
    ]:
      check re(p).distExact.active
      check not search(subject, re(p)).found
    check search("\xE3Qxthe Zxth", re("[QZ].th")).matchSpan == 7 .. 11

  test "a look-behind drops the distance search":
    # The loop tries a start inside the bytes a stray lead declares, where
    # reni's look-behind reads the byte before that start and Oniguruma's
    # steps back to the lead.  With the loop, ``(?<=.)[ab]xy`` found 2..5 on
    # "\xE2\x82bxy", where libonig 6.9.10 finds nothing.
    for p in [
      "(?<=.)[ab]xy", "(?<=\\W)[ab]xy", "(?<=.)(?:b|c)xy", "(?<=Q).the", "[ab]x(?<=x)y"
    ]:
      check not re(p).distExact.active
    check re("[ab]xy").distExact.active
    check re("(?=.)[ab]xy").distExact.active
    for p in ["(?<=.)[ab]xy", "(?<=\\W)[ab]xy", "(?<=.)(?:b|c)xy"]:
      check not search("\xE2\x82bxy", re(p)).found
    # The character walk's answers, which libonig 6.9.10 gives too.
    check search("\xE2\x82 bxy", re("(?<=.)[ab]xy")).matchSpan == 3 .. 6
    check search("xQ\xE3the Qythe", re("(?<=Q).the")).matchSpan == 8 .. 12
    check not search("\xE3Qxthe", re("(?<=Q).the")).found

  test "an alternation branch read for its length alone":
    # Merged away, a branch still drops the distance search where its
    # lengths in Oniguruma may differ: ``(?i:st)`` also stands for ``\uFB06``.
    # ``(?i:b)`` and ``\R`` keep it.  libonig 6.9.10's answers.
    check not re("(?:|(?i:st))[fo]").distExact.active
    check not re("(?:.|(?i:st))fo").distExact.active
    check re("(?:.|(?i:b))fo").distExact.active
    check re("(?:.|\\R)fo").distExact.active
    check search("i\xF0ff\xC3\x9FBox\xE9", re("(?:|(?i:st))[fo]")).matchSpan == 7 .. 8
    check not search("\xF0ff\xE2\xF0\xC4\xB0x", re("(?:\u00E9?|(?i:st))x")).found

  test "the ASCII options keep the distance search where they change nothing":
    # They used to drop it for the whole pattern.  A string or a class of
    # code points reads the same under them, and ``rfIgnoreCaseAscii``
    # without ``rfIgnoreCase`` folds nothing.  Each answer below is libonig
    # 6.9.10's, with the matching ``ONIG_OPTION_*_IS_ASCII`` options.
    let ascii = {rfAsciiPosix, rfIgnoreCaseAscii}
    for fl in [{rfAsciiPosix}, {rfIgnoreCaseAscii}, ascii, {rfAsciiWord}]:
      check re("[a-z]shing", fl).distExact.active
      check re(".{0,2}(Tom|Sawyer|Huckleberry|Finn)", fl).distExact.active
    check search("\xC3abcab\xE4\xB8\xE4\xB8", re("[a-z]{1,3}ab", {rfIgnoreCaseAscii})).matchSpan ==
      1 .. 6
    check search("c9\xF0aq", re("[a-z]q\\b", {rfAsciiDigit})).matchSpan == 3 .. 5
    # ``rfIgnoreCase`` still drops it.
    check not re("[a-z]shing", {rfIgnoreCase, rfIgnoreCaseAscii}).distExact.active

  test "under its ASCII option a type is a class of ASCII members":
    # Oniguruma parses ``\d`` and ``\s`` under their option, and a class
    # holding them or a POSIX bracket, as a class of one-byte members
    # (``add_ctype_to_cc`` with ``ASCII_LIMIT``): a byte map, one byte wide.
    # ``\w`` stays one to four bytes, and so does a type the options leave
    # alone.  A property is not ported and drops the search.  libonig 6.9.10's
    # answers.
    check (
      re("\\dxy", {rfAsciiDigit}).distExact.dmin,
      re("\\dxy", {rfAsciiDigit}).distExact.dmax,
    ) == (1, 1)
    check re("\\dxy").distExact.dmax == 4
    check re("\\dxy", {rfAsciiSpace}).distExact.dmax == 4
    check re("\\wxy", {rfAsciiWord}).distExact.dmax == 4
    check re("[\\d[:alpha:]]xy", {rfAsciiPosix}).distExact.dmax == 1
    check re("[^\\d]xy", {rfAsciiPosix}).distExact.dmax == 4
    check not re("\\p{L}xy", {rfAsciiPosix}).distExact.active
    check re("\\s[a-zA-Z]{0,12}ing\\s", {rfAsciiPosix, rfIgnoreCaseAscii}).distExact.active
    check search("\xE3\x80\x80\xF0aq\xE3\x80\x80\tn", re("\\d?q\\b", {rfAsciiPosix})).matchSpan ==
      5 .. 6
    check search("\xF0\xC3\ting\x80", re("[\\s]?ing.", {rfAsciiPosix})).matchSpan ==
      2 .. 7
    check search(
      "x\xF0\xFFaqing9aqyg", re("[\\s]{0,2}[a-z]?ing\\d", {rfAsciiDigit, rfAsciiSpace})
    ).matchSpan == 4 .. 9
    check search("g\xF0x\xF0xyingingy", re("\\s?ing[a-z]", {rfAsciiWord})).matchSpan ==
      9 .. 13

  test "the optimizer narrows a class atom under the ASCII options as the matcher does":
    # [asciiOptClass] copies the matcher's narrowing (it cannot import
    # unicode_utils).  A map of ASCII members must hold the bytes
    # [matchCcAtom] accepts and nothing past ASCII; a wide answer must have a
    # member past ASCII.  Under every subset of the four options.
    const opts = [rfAsciiPosix, rfAsciiWord, rfAsciiDigit, rfAsciiSpace]
    var atoms: seq[CcAtom]
    for ct in [
      ctWord, ctNotWord, ctDigit, ctNotDigit, ctSpace, ctNotSpace, ctHexDigit,
      ctNotHexDigit,
    ]:
      atoms.add CcAtom(kind: ccCharType, charType: ct)
    for pc in PosixClassName:
      atoms.add CcAtom(kind: ccPosix, posixClass: pc)
      atoms.add CcAtom(kind: ccNegPosix, posixClass: pc)
    var wideCps: seq[int32]
    for cp in 0x80'i32 .. 0x3100'i32:
      wideCps.add cp
    for cp in [0xFF10'i32, 0xFF21, 0xFF41, 0x1D7CE, 0x10400, 0x20000]:
      wideCps.add cp
    for mask in 0 ..< 16:
      var flags: RegexFlags
      for i, o in opts:
        if (mask shr i and 1) == 1:
          flags.incl o
      if flags == {}:
        continue
      for atom in atoms:
        let node = Node(kind: nkCharClass, atoms: @[atom])
        var bytes: set[uint8]
        let got = asciiOptClass(node, flags, bytes)
        check got != aocUnknown
        case got
        of aocAscii:
          for b in 0'u8 .. 0x7F'u8:
            if matchCcAtom(Rune(int32(b)), atom, flags) != (b in bytes):
              checkpoint $atom.kind & " " & $flags & " byte " & $b
              fail()
              break
          for cp in wideCps:
            if matchCcAtom(Rune(cp), atom, flags):
              checkpoint $atom.kind & " " & $flags & " cp " & $cp
              fail()
              break
        of aocWide:
          var any = false
          for cp in wideCps:
            if matchCcAtom(Rune(cp), atom, flags):
              any = true
              break
          if not any:
            checkpoint $atom.kind & " " & $flags & " has no wide member"
            fail()
        of aocUnknown:
          discard

  test "a repeat that may be skipped is measured as an alternation branch":
    # The walk gives up on ``(?i:st)`` without measuring it; read as 0..0,
    # the later string was placed at the wrong distance.  The body is now
    # read for its length alone, as a merged-away branch: ``(?i:st)`` drops
    # the distance search, ``(?i:\u00E9)`` keeps it at Oniguruma's distance.
    # libonig 6.9.10's answers.
    check not re(".(?i:st)?x").distExact.active
    check not re("[ab](?i:\u00DF)*xyz").distExact.active
    check re("(?i:\u00E9)?\\wx").distExact.active
    # Unbounded, the repeat ends the walk and keeps the string before it.
    check re("(?:|a)xyz\\X*").distExact.active
    check search("aazaSftb \xF0\x9Ftxyz\r\nxyz\xC3\x9Ffooy", re("(?:|a)xyz\\X*")).matchSpan ==
      12 .. 26
    check search("\xE9xyz\xE2\xC3\nSye\xCC\x81\xEF\xAC\x86xsst", re(".(?i:st)?x")).matchSpan ==
      10 .. 16
    check not search(
      "\xEF\xAC\x86\xE1\xBA\xE2\xF0\x9Fyxyz\xF0\xE1", re("(?i:\u00E9)?\\wx")
    ).found
    check not search(
      "xyz\xC3\xA9\xE2\x82xyzb\xF0\x9Fzssx\xC3axyzz\xE2\x84\xAA",
      re("[ab](?i:\u00DF)*xyz"),
      7,
    ).found

  test "a backreference drops the distance search":
    # Unbounded in the port, bounded by its group in Oniguruma, which
    # walks on past it to the later ``xyz``.  libonig 6.9.10's answers.
    check not re("\\w(a?)[ab]\\1xyz").distExact.active
    check not re("\\w(?<n>a?)[ab]\\k<n>xyz").distExact.active
    check not re("(a)(?:|\\1)[ab]x").distExact.active
    check search("\xE9aax\xC3aax", re("(a)(?:|\\1)[ab]x")).matchSpan == 1 .. 4
    let s = "\xE1\xBA\xE2c\xE1\nxaxyz\naa\na\x80"
    check search(s, re("\\w(a?)[ab]\\1xyz")).matchSpan == 4 .. 11
    check search(s, re("\\w(?<n>a?)[ab]\\k<n>xyz")).matchSpan == 4 .. 11
    check not search(
      "\xE2\xC3\xE1\xBA\x9Exx\x80\xC3c\xC3\xA9\xE1\xBAabx", re("(a?)[ab]\\1[ab]x")
    ).found

  test "a pattern anchored at the end jumps there, not by the distance search":
    let r = re("[ab]xyz\\z")
    check not r.distExact.active
    check search("bxyz ".repeat(1000) & "axyz", r).matchSpan == 5000 .. 5004

  test "dense hits hand the search to the engine's scan":
    # Past 16 rounds of the loop that advance less than 16 bytes each, the
    # engine's scan takes the rest of the search; its match stands where the
    # bytes up to it hold their chains, and past a malformed byte the loop
    # runs on from just before it.  libonig 6.9.10's answers.
    let r = re("f(o|p)foobar")
    check r.distExact.active and r.distExact.handoff
    check not re("\\Gf(o|p)foobar").distExact.handoff
    check not re("(?:\\G|x)f(o|p)foobar").distExact.handoff
    let pre = "xfoobar ".repeat(500)
    check search(pre & "fofoobar \xE9fofoobar", r).matchSpan == 4000 .. 4008
    check search(pre & "\xE9fofoobar", r).matchSpan == 4001 .. 4009
    check search(pre & "\xE9\x80 fofoobar", r).matchSpan == 4003 .. 4011
    check not search(pre & "\xE9foofoobar", r).found
    var spans: seq[string]
    for m in findAll(pre & "\xE9fofoobar " & pre & "fofoobar\xE9fofoobar", r):
      spans.add($m.matchSpan.a & ".." & $m.matchSpan.b)
    check spans == @["4001..4009", "8010..8018", "8019..8027"]

  test "a refused hand-over leaves the loop its own steps":
    # The engine's scan tried starts the loop never tries; charged to the
    # loop's budget, counted from its start, they raised on a search that
    # finds nothing.  libonig 6.9.10: none.
    let r = re("[a-y]{1,5}!xy")
    check r.distExact.active and r.distExact.handoff
    let tail = "abcdefghijklmnopqrstuvwxy".repeat(60_000)
    check not search("Z!xy".repeat(30) & "\xE9" & tail, r).found
    check not search("Z!xy".repeat(30) & "Z" & tail, r).found

  test "the hand-over steps over at most three continuation bytes":
    # Kept off a character's middle, the checked stretch's end walked the
    # whole run of continuation bytes past it, and every search of a loop
    # before a long run paid its length: each of these 40 searches reaches
    # the run within its first 4 KB.  libonig 6.9.10: the 40 matches.
    let r = re("[ab]xyz\\s?q")
    check r.distExact.active and r.distExact.handoff
    let unit = "bxyz ".repeat(20) & "bxyzq"
    let s = unit.repeat(40) & "\x80".repeat(10_000_000)
    let t = cpuTime()
    var n = 0
    for m in findAll(s, r):
      check m.matchSpan.a == n * unit.len + 100
      inc n
    check n == 40
    check cpuTime() - t < 0.2

  test "the hand-over's scan stops short of a malformed byte":
    # A search after dense hits checks the chains ahead before it scans, and
    # scans no start whose match it would refuse; scanned to its first
    # match, each search of a loop read on to the subject's end, where a
    # stray lead hid every match from the scan.  libonig 6.9.10's answers.
    let r = re("[ab]xy")
    check r.distExact.active and r.distExact.handoff
    let ctx = newMatchContext()
    var m: Match
    let s = "cxy".repeat(20) & "axy"
    searchFoldInto(ctx, s, r, m, 0, lastStart = 59)
    check not m.found
    searchFoldInto(ctx, s, r, m, 0, lastStart = 60)
    check m.found and m.matchSpan == 60 .. 63
    searchFoldInto(ctx, s, r, m, 0)
    check m.found and m.matchSpan == 60 .. 63
    var spans: seq[int]
    for m in findAll(("cxy".repeat(20) & "\xE9axy").repeat(3), r):
      spans.add m.matchSpan.a
    check spans == @[61, 125, 189]

  test "a limit the hand-over's scan raises leaves the search to the loop":
    # The engine's scan tries every start in the ``abab`` stretch past the
    # last hit, where the body runs out of steps; the loop tries only the
    # starts in a hit's window, so the search raises no more after dense
    # hits than after sparse ones.  libonig 6.9.10: none, then LIMIT when a
    # hit's window covers the stretch.  ``.?`` before the string keeps the
    # required-byte region off, which would hold the search in the loop.
    let r = re("(?:(?:\\w|\\w\\w){1,4}){1,8}.?xyz")
    check r.distExact.active and r.distExact.handoff
    check not r.requiredByte.regionOk
    for n in [1, 40]:
      let pre = " -xyz".repeat(n) & "abab".repeat(500)
      check not search(pre & "q", r, stepLimit = 100_000).found
      expect RegexLimitError:
        discard search(pre & "q-xyz", r, stepLimit = 100_000)

  test "the hand-over's stretches share one step budget":
    # Each stretch counts its own budget, and every one of these spends
    # most of the limit on its ``abab`` run: summed against one budget from
    # the hand-over's start, the take-over leaves the rest to the loop
    # before the end.  With a budget a stretch, it scanned the whole subject
    # and spent a limit for each stretch.
    let r = re("(?:(?:\\w|\\w\\w){1,4}){1,8}.?xyz")
    check r.distExact.active and r.distExact.handoff
    var s = " ".repeat(70000)
    for off in [0, 4096, 12288, 28672, 61440]:
      for j in 0 ..< 12:
        s[off + 10 + j] = (if j mod 2 == 0: 'a' else: 'b')
    s.add "-!xyz"
    let ctx = newMatchContext()
    var m: Match
    let resume =
      takeOver(ctx, s, r, m, 0, 3_000_000, DefaultMaxRecursionDepth, false, {})
    check not m.found and resume > 0 and resume < 61440
    check not search(s, r, stepLimit = 3_000_000).found

  test "the loop skips the starts the required-byte region rules out":
    # Every ``!`` in the long stretch follows a ``-``, which the region chain
    # rules out, so no start before the last ``!`` is tried, as the engine's
    # scan skips them.  Without the region the loop tried each start of
    # every hit's window and ran out of steps (libonig 6.9.10 does too).
    let r = re("(?:(?:\\w|\\w\\w){1,4}){1,8}[.,]!xyz")
    check r.distExact.active and r.requiredByte.regionOk
    let s = "a!xyz".repeat(20) & "abababababababababab-!xyz ".repeat(40)
    check not search(s, r).found
    check search(s & "ab.!xyz", r).matchSpan == 1140 .. 1147

  test "chainsHold reads chains as the scalar walk does":
    proc model(s: string, first, last: int): bool =
      var i = first
      while i < last:
        let b = s[i].uint8
        if (b and 0xC0'u8) == 0x80'u8 or b >= 0xF5'u8:
          return false
        let n = encLen(b)
        if i + n > last:
          return false
        for k in 1 ..< n:
          if (s[i + k].uint8 and 0xC0'u8) != 0x80'u8:
            return false
        i += n
      true

    const pieces = [
      "a", "fo ", "\u00E9", "\u65E5", "\u{1F600}", "\x80", "\xC3", "\xE6\x97",
      "\xF0\x9F\x98", "\xF5", "\xF4\x80\x80\x80", "\xF7", "\xC0\x80", "\xFF",
      "\xED\xA0\x80",
    ]
    var seed = 12345'u32
    proc next(seed: var uint32, n: int): int =
      seed = seed * 1103515245'u32 + 12345'u32
      int((seed shr 8) mod uint32(n))

    for round in 0 ..< 20000:
      var s = ""
      for k in 0 ..< next(seed, 24):
        s.add pieces[next(seed, if next(seed, 4) == 0: pieces.len else: 5)]
      let first =
        if s.len == 0:
          0
        else:
          next(seed, s.len + 1)
      let last = first + next(seed, s.len - first + 1)
      check chainsHold(s, first, last) == model(s, first, last)

  test "a lead string a character scan looks for":
    # Where the port does not follow Oniguruma's optimizer (a condition
    # here), the scan walks characters and looks for the leading ``ab``
    # whole; a hit inside a character resumes the search past it, rather
    # than trying every ``a`` before it, which once took quadratic time.
    # libonig 6.9.10 finds 4001..4010, a start inside ``\xC3``'s bytes,
    # which the character walk steps over.  The answer below is this
    # scan's; the speed is what this pins.
    let r = re("(ab)[cd]efghij(?(1)|)")
    check not r.literalScan and not r.distExact.active
    check r.leadLit.kind == rlString and r.altScan
    let subject = "a ".repeat(2000) & "\xC3abcefghij abcefghij"
    check search(subject, r).matchSpan == 4011 .. 4020

  test "a backreference is compared as bytes too":
    check search("\xC0\xB1\xC0\xB1", re("(.)\\1")).matchSpan == 0 .. 4
    check not search("\xC3\xA9\xE0\x83\xA9", re("(.)\\1")).found

  test "a run longer than the bulk-compare threshold is compared the same way":
    # A long run goes through ``memcmp``, a short one through a byte loop.
    let long = "abcdefghijklmnopqrst" # 20 bytes
    check search("xx" & long & "yy", re(long)).matchSpan == 2 .. 22
    check not search("xx" & long[0 ..^ 2] & "Zyy", re(long)).found
    check not search("Zbcdefghijklmnopqrst", re(long)).found
    check not search("abcdefghijklmnopqrsZ", re(long)).found
    # A run that reaches the threshold only with its multibyte characters.
    let wide = "日本語日本語" # 18 bytes
    check search("x" & wide, re(wide)).matchSpan == 1 .. 19
    # A subject of the run's own length, differing in one byte, so the
    # comparison itself has to reject it rather than the length check.
    check not search(wide[0 ..^ 4] & "\xE8\xAA\x9A", re(wide)).found
    check not search("x" & wide[0 ..^ 4] & "\xE8\xAA\x9A", re(wide)).found

  test "a run that runs off the end of the subject does not match":
    check not search("abcdefghijklmnop", re("abcdefghijklmnopq")).found
    check not search("abc", re("abcd")).found
    # Nor off the end of a narrowed subject: (?~|...) caps where it may read.
    check not search("abcdef", re("(?~|cd)abcdef")).found

  test "segmentation steps back over the same characters the matcher does":
    # The character before offset 2 is the stray ``\x80``, U+0080, a GCB
    # Control that GB4 breaks after — not the ``a`` a raw continuation-byte
    # walk would land on.
    var spans: seq[string]
    for m in findAll("a\x80\xCC\x81", re("\\X")):
      spans.add($m.matchSpan.a & ".." & $m.matchSpan.b)
    check spans == @["0..1", "1..2", "2..4"]

suite "the hints and the scans agree by construction":
  # The soundness property the whole first-byte machinery has to keep: the
  # scan may never skip a position at which a match begins.  Checked against
  # a brute-force walk of the same character chain, over every one- and
  # two-byte subject.

  # Every skip the forward scan makes is keyed on one of two things: the
  # anchor the pattern carries, or the first character it can begin with.  So
  # the patterns these invariants run over are *generated* from those two
  # axes instead of listed.  A list has to be remembered: the ``\Z`` skip
  # went in while the four-byte test below still had no ``\Z`` pattern, and
  # the skip could jump off the character chain unnoticed.  Generating means
  # a skip added for a new anchor is covered the day it lands.
  const Bodies = [
    "",
    "1",
    "a",
    "\xC3\xA9",
    "\\d",
    "\\D",
    "\\w",
    "\\W",
    "\\s",
    "\\S",
    "\\h",
    "\\H",
    ".",
    "\\N",
    "\\R",
    "\\X",
    "[0-9]",
    "[a-z]",
    "[^a]",
    "[^0-9]",
    "[[:ascii:]]",
    "[[:^ascii:]]",
    "[[:alpha:]]",
    "[[:xdigit:]]",
    "[a-\xC3\xBF]",
    "\\x{85}",
    "[\\x{85}]",
    "\\p{L}",
    "a|1",
    "\\d+",
    "(?i)A",
    "(?i)[A-Z]",
    "(?i)ff",
    "..",
    "\\s*",
    # Alternations whose branches carry *different* first-byte hints, so the
    # branch filter is live here and a branch it wrongly passes over shows up
    # as a disagreement with the brute-force walk (which runs a hintless AST,
    # see ``hintless``).
    "a|\xC3\xA9|1",
    "\\d|\\s|[^a]",
    # Inverted ``{n,m}`` swaps its bounds, so the body is optional and no
    # leaf in front of it may be read as leading or as a literal prefix.
    "\xC3\xA9{2,0}",
    "[^a]{2,0}",
  ]

  const Anchors = [
    "",
    "\\z",
    "\\Z",
    "$",
    "^",
    "\\b",
    "\\B",
    "(?m)^",
    "(?m)$",
    "\\A",
    # Consumes nothing, so the scans read the body's first byte past it.
    "(\\b)?",
  ]
    ## ``\G`` is deliberately absent: it is defined against the position the
    ## search *started* from, so ``matchAt`` at any other position asks a
    ## different question and neither invariant below can read the answer.

  proc generatedPatterns(
      bodies: openArray[string] = Bodies, pairBodies: openArray[string] = Bodies
  ): seq[string] =
    ## ``Anchors`` x ``bodies``, with the anchor on each side.  An anchor that
    ## trails is what drives the ``\Z`` skip; one that leads is what drives
    ## the ``^`` skip.
    for a in Anchors:
      for b in bodies:
        if a.len == 0 and b.len == 0:
          continue
        result.add(a & b)
        if a.len > 0 and b.len > 0:
          result.add(b & a)
    # Then both at once, over ``pairBodies``.  A pattern anchored on one side
    # exercises one skip; the two skips only *meet* when a pattern carries
    # both, because the leading anchor re-bases the walk that the trailing
    # anchor's window starts from.  This axis multiplies by the square of
    # ``Anchors``, so a caller with a large subject set passes a smaller
    # ``pairBodies``.
    for lead in Anchors:
      if lead.len == 0:
        continue
      for tail in Anchors:
        if tail.len == 0:
          continue
        for b in pairBodies:
          result.add(lead & b & tail)

  let Patterns = generatedPatterns()

  proc withoutAltHints(n: Node) =
    ## Clear the alternation branch filter's hints in place.
    if n == nil:
      return
    if n.kind == nkAlternation:
      n.altFirst = @[]
      n.altMask = nil
    for c in n.childNodes:
      withoutAltHints(c)

  proc hintless(pattern: string): Regex =
    ## ``re`` with the branch filter's hints stripped, for the brute-force
    ## oracles below.  An oracle that ran the same ``altFirst`` through the
    ## same matcher could not check the filter: a hint that passes over a
    ## branch the pattern needs would be passed over by both sides, and the
    ## two would still agree.  These oracles must stay filter-independent.
    result = re(pattern)
    withoutAltHints(result.ast)

  proc semiEndWindowStart(subject: string, rx: Regex): int =
    ## Where ``onig_search`` begins for a ``\Z``-anchored pattern:
    ## ``min_semi_end - dmax``, adjusted right to a character head.
    ##
    ## The test spells this out rather than reading it off the engine because
    ## it is the *model* of which positions the scan visits, and on malformed
    ## input there is no subject-only rule to derive it from -- the window
    ## starts wherever the arithmetic lands, on the chain from 0 or not, and
    ## the walk that follows is the chain from there.  The skip-independent
    ## statement of the same property is the well-formed test above; this one
    ## is the model, and the differential run against Oniguruma is the
    ## backstop for both.
    if not rx.semiEndAnchored or subject.len == 0:
      return 0
    let dmax = rx.semiEndDMax
    if dmax < 0:
      return 0
    var preEnd = subject.len - 1
    while preEnd > 0 and (subject[preEnd].uint8 and 0xC0'u8) == 0x80'u8:
      dec preEnd
    let minSemiEnd =
      if rx.semiEndBuf:
        subject.len
      elif subject[preEnd] == '\n':
        if preEnd == 0:
          return 0
        preEnd
      else:
        subject.len
    if minSemiEnd <= dmax:
      return 0
    result = minSemiEnd - dmax
    if result < subject.len:
      # Right-adjust to a character head, past the end if the lead declares
      # more bytes than are left: then no start is left.
      var q = result
      while q > 0 and (subject[q].uint8 and 0xC0'u8) == 0x80'u8:
        dec q
      if q < result:
        result = q + encLen(subject[q].uint8)

  proc bruteForce(subject: string, rx: Regex): Match =
    ## Walk the character chain from the window start and take the first
    ## position that matches.  See [semiEndWindowStart] for why the walk does
    ## not simply begin at 0.
    var p = semiEndWindowStart(subject, rx)
    while p <= subject.len:
      let m = matchAt(subject, rx, p)
      if m.found:
        return m
      if p >= subject.len:
        break
      # Unclamped, as ``onig_search`` steps: a sequence truncated by the
      # end steps over the end position, which only an anchor's jump
      # reaches then.
      p = p + encLen(subject[p].uint8)
    result.found = false

  proc bruteForceBackward(subject: string, rx: Regex): Match =
    ## Walk back from the end with Oniguruma's ``ONIGENC_STEP_BACK(.., 1)``
    ## and take the first position that matches.
    ##
    ## This is deliberately not ``bruteForce`` read in reverse.  Oniguruma
    ## steps forward along the ``encLen`` chain and back along the
    ## continuation-byte rule, and on malformed input the two visit different
    ## positions -- so ``search`` and ``searchBackward`` may disagree about
    ## whether a match exists at all, exactly as ``onig_search`` does.
    var p = subject.len
    while true:
      let m = matchAt(subject, rx, p)
      if m.found:
        return m
      if p <= 0:
        break
      var q = p - 1
      while q > 0 and (subject[q].uint8 and 0xC0'u8) == 0x80'u8:
        dec q
      p = q
    result.found = false

  proc subjects(): seq[string] =
    const Bytes = [
      '\x00', '\x0A', '\x31', '\x61', '\x7F', '\x80', '\xA9', '\xBF', '\xC0', '\xC1',
      '\xC2', '\xC3', '\xDF', '\xE0', '\xE3', '\xEF', '\xF0', '\xF4', '\xF5', '\xF8',
      '\xFE', '\xFF',
    ]
    for b in Bytes:
      result.add($b)
      for b2 in Bytes:
        result.add($b & $b2)

  proc wellFormedSubjects(): seq[string] =
    ## Well-formed UTF-8 only, so every character start is on the chain and
    ## the scan owes the caller *every* matching position -- no model of
    ## which ones it visits is needed to check it.  The pieces are the ones
    ## the skips key on: a newline for ``^``, an end for ``\Z``, wide
    ## characters for the character walk, and ﬀ / ß for the case folds whose
    ## width the length analysis has to bound.
    const Pieces =
      ["", "a", "1", "\n", " ", "\u{00E9}", "\u{3042}", "\u{FB00}", "\u{00DF}"]
    for p1 in Pieces:
      for p2 in Pieces:
        result.add(p1 & p2)
        for p3 in Pieces:
          result.add(p1 & p2 & p3)

  test "search agrees with matchAt at every position, on well-formed input":
    # The property every skip has to keep, stated without reference to how
    # the scan walks: ``search`` returns the first position ``matchAt``
    # accepts.  A skip that jumps too far fails this whatever it keys on,
    # which is what makes it worth having next to the brute-force walk --
    # that one has to be taught about each new skip, and this one does not.
    for pattern in Patterns:
      let rx = re(pattern)
      let plain = hintless(pattern)
      for subject in wellFormedSubjects():
        var want = -1
        for p in 0 .. subject.len:
          # On well-formed input a match can only begin at a character start.
          if p < subject.len and (subject[p].uint8 and 0xC0'u8) == 0x80'u8:
            continue
          if matchAt(subject, plain, p).found:
            want = p
            break
        let got = search(subject, rx)
        check got.found == (want >= 0)
        if got.found and want >= 0:
          check got.matchSpan.a == want

  test "search never skips a position a brute-force walk would match":
    for pattern in Patterns:
      let rx = re(pattern)
      # The literal byte search deliberately reaches positions off the chain,
      # so it is a superset and only checked one way below.
      if rx.literalScan:
        continue
      let plain = hintless(pattern)
      for subject in subjects():
        let got = search(subject, rx)
        let want = bruteForce(subject, plain)
        check got.found == want.found
        if got.found and want.found:
          check got.matchSpan == want.matchSpan

  test "a literal scan only ever reaches more positions, never fewer":
    for pattern in Patterns:
      let rx = re(pattern)
      if not rx.literalScan:
        continue
      let plain = hintless(pattern)
      for subject in subjects():
        if bruteForce(subject, plain).found:
          check search(subject, rx).found

  test "searchBackward walks back the way Oniguruma steps back":
    # The backward scan owes the caller Oniguruma's positions, not the
    # forward scan's.  It is *not* checked against ``search`` here: the two
    # visit different positions on malformed input, and so do Oniguruma's.
    for pattern in Patterns:
      let rx = re(pattern)
      # The literal byte search reaches positions off either rule, so it is a
      # superset and only checked one way.
      if rx.literalScan:
        continue
      let plain = hintless(pattern)
      for subject in subjects():
        let got = searchBackward(subject, rx)
        let want = bruteForceBackward(subject, plain)
        check got.found == want.found
        if got.found and want.found:
          check got.matchSpan == want.matchSpan

  test "a literal backward scan only ever reaches more positions, never fewer":
    for pattern in Patterns:
      let rx = re(pattern)
      if not rx.literalScan:
        continue
      let plain = hintless(pattern)
      for subject in subjects():
        if bruteForceBackward(subject, plain).found:
          check searchBackward(subject, rx).found

  test "the end of the subject is reached past a truncated sequence by a jump":
    # A sequence truncated by the end declares more bytes than are there,
    # and stepping by the declared length jumps over ``subject.len``, as in
    # ``onig_search``.  ``\z`` and ``\Z`` jump to the end themselves;
    # ``$`` gets no jump (``ANCR_END_LINE``) and so no match (libonig
    # 6.9.10).
    for pattern in ["\\z", "\\Z", "$"]:
      let rx = re(pattern)
      for subject in ["a\xC0", "a\xE3\x81", "\x00\x00\xC0", "\xF0\x9F"]:
        if pattern == "$":
          check not search(subject, rx).found
        else:
          check search(subject, rx).matchSpan == subject.len .. subject.len
    # ``\b`` holds at the end after a word character, and the forward and
    # backward scans have to agree that the position is reachable.
    let wb = re("\\b")
    for subject in ["\x00\x00\xC0", "a\xC0"]:
      check searchBackward(subject, wb).matchSpan == subject.len .. subject.len
      check search(subject, wb, start = subject.len).matchSpan ==
        subject.len .. subject.len

  test "a zero-width match at a truncated tail stays inside the subject":
    # ``replace`` and ``split`` slice at the position ``nextRunePos`` hands
    # back, so it may never point past the end: it used to, and both raised.
    for pattern in ["x*", "\\N*", "\\G", "\\b", "\\B", "^", "(?m)^"]:
      let rx = re(pattern)
      for subject in ["a\xC0", "a\xE3\x81", "\xC0", "ab\xF0\x9F\x98"]:
        for m in findAll(subject, rx):
          check m.matchSpan.b <= subject.len
        discard replace(subject, rx, "-")
        discard split(subject, rx)

  test "findAll steps to the positions search would start at":
    # ``nextRunePos`` and ``nextScanPos`` share the length rule, so a
    # zero-width match never skips a position ``search`` would visit.
    for pattern in ["\\N*", "\\N", "a*", "[^a]*"]:
      let rx = re(pattern)
      for subject in subjects():
        var n = 0
        for m in findAll(subject, rx):
          check m.matchSpan.a >= 0
          check m.matchSpan.b <= subject.len
          inc n
          # A zero-width match must not stall: the iterator advances by
          # ``nextRunePos``, which follows the same length rule as the scan.
          check n <= subject.len + 1

  test "the ^ skip lands on a position the character walk visits":
    # ``^`` jumps to the next line instead of trying every position.  A
    # ``'\n'`` can sit inside the span its lead byte declares, so the byte
    # after it need not be on the chain the walk visits; landing there
    # reported matches at mid-character offsets that the backward scan --
    # which makes no such skip -- never offered.
    check not search("A\xE0\n\nB", re("^$")).found
    check not search("A\xE0\n\nB", re("^\\s*$")).found
    check not search("A\xE0\nB", re("^[^A]")).found
    # The skip still has to reach the line starts that are on the chain.
    check search("A\xE0\xB1\xB1\n\nB", re("^$")).matchSpan == 5 .. 5
    check search("ab\ncd", re("(?m)^c")).matchSpan == 3 .. 4

  test "the scans agree on subjects long enough to hide a newline":
    # Reaching the ``^`` skip's failure needs a lead byte, a ``'\n'`` inside
    # the span it declares, and a failed attempt at an earlier position --
    # three bytes more than ``subjects()`` offers.
    const Bytes =
      ['\x0A', '\x61', '\x41', '\x31', '\x80', '\xC0', '\xC3', '\xE0', '\xF0']
    # Generated the same way, over a small body set: this loop already runs
    # over 9^4 subjects, so it takes the anchors -- where the skips live --
    # and only a handful of bodies to go with them.
    let linePatterns =
      generatedPatterns(["", "a", ".", "\\w", "\\s*", "[^A]"], ["", "\\s*", "[^A]"])
    for pattern in linePatterns:
      let rx = re(pattern)
      let plain = hintless(pattern)
      for b0 in Bytes:
        for b1 in Bytes:
          for b2 in Bytes:
            for b3 in Bytes:
              let subject = $b0 & $b1 & $b2 & $b3
              let got = search(subject, rx)
              if not rx.literalScan:
                let want = bruteForce(subject, plain)
                check got.found == want.found
                if got.found and want.found:
                  check got.matchSpan == want.matchSpan
              if not rx.literalScan:
                let wantBack = bruteForceBackward(subject, plain)
                let gotBack = searchBackward(subject, rx)
                check gotBack.found == wantBack.found
                if gotBack.found and wantBack.found:
                  check gotBack.matchSpan == wantBack.matchSpan

suite "backward stepping and zero-width iteration":
  test "prevCharStart gives Oniguruma's answer, not the forward chain's":
    # The forward ``encLen`` chain over "\xC0\xC3\xA9" runs 0 -> 2 -> 3, so the
    # character ending at 3 is the lone byte 0xA9, not a word char.  Stepping
    # back lands on 1 instead and validates it, because 1 + encLen(0xC3) == 3 —
    # this is ``left_adjust_char_head``, and the engine keeps its answer.
    const S = "\xC0\xC3\xA9"
    check search(S, re("(?<=\\w)")).found
    check matchAt(S, re("\\b"), 3).found

  test "\\b reads the sequence before pos past it, as Oniguruma does":
    # In "\xC0\xC2\xA9" nothing ends at offset 2.  ``\b`` reads the character
    # before it as Oniguruma does (``onigPrevCode``): from the lead at 1,
    # through the bytes it declares, past 2, so U+00A9, not a word char.
    # The character at 2 is the lone byte 0xA9, not a word char either, so
    # ``\b`` does not hold (libonig 6.9.10).  Look-behind asks another
    # question -- the character it consumes must *end* at 2 -- and matches
    # neither.
    const S = "\xC0\xC2\xA9"
    check not matchAt(S, re("\\b"), 2).found
    check not matchAt(S, re("(?<=\\w)"), 2).found

  test "onigPrevCode's memo gives the walk's answer in any query order":
    # Past a character's length the walk back goes through ``PrevHead``.
    # Queries jump back and forth over long continuation runs and run
    # heads; each must land where the plain walk does.
    proc plainHead(s: string, pos: int): int =
      result = pos - 1
      while result > 0 and (s[result].uint8 and 0xC0'u8) == 0x80'u8:
        dec result

    var rng = 12345'u32
    proc next(): int =
      rng = rng * 1664525'u32 + 1013904223'u32
      int(rng shr 8)

    const Bytes = ['\x80', '\xBF', '\xA9', '\xC3', '\xE3', '\xF0', 'a', ' ']
    for round in 0 ..< 200:
      var s = ""
      for i in 0 ..< 1 + next() mod 60:
        # Mostly continuation bytes, so runs grow past the near walk.
        s.add(
          if next() mod 4 == 0:
            Bytes[next() mod Bytes.len]
          else:
            '\x80'
        )
      var memo: PrevHead
      for q in 0 ..< 80:
        let pos = 1 + next() mod s.len
        check onigPrevCode(s, pos, memo) == onigCodeAt(s, plainHead(s, pos))

  test "\\b over a long continuation run is linear":
    # Each test walked the whole run back before the memo: 80 KB took
    # 868 ms, quadratic.  A step limit counts no such walk, so the check is
    # the time itself, with a wide margin.
    let s = "\x80".repeat(400_000)
    let t = cpuTime()
    check not search(s, re("x*\\b")).found
    check not search(s, re("\\b[^a]")).found
    check cpuTime() - t < 2.0

  test "grapheme and word segmentation step back the same way":
    # The look-back scans inside \X and (?y{w}) used to walk continuation
    # bytes raw and could start decoding at an offset no forward walk visits.
    # The point here is that malformed input is handled without a crash or an
    # out-of-range span; on these subjects the two scans also happen to agree,
    # which they are not obliged to do in general.
    const Subjects = [
      "\xC0\xC3\xA9a", "\xC0\x80\xE2\x80\x8D\xC0",
      "\xF0\x9F\x87\xA6\xC0\xF0\x9F\x87\xA7",
    ]
    for s in Subjects:
      for rx in [re("\\X"), re("(?y{w})\\X"), re("\\y"), re("\\Y")]:
        # No crash, no out-of-range span, and forward and backward agree.
        let m = search(s, rx)
        if m.found:
          check m.matchSpan.a >= 0
          check m.matchSpan.b <= s.len
        check m.found == searchBackward(s, rx).found

  test "a zero-width match past the scan start is yielded once":
    var spans: seq[Span]
    for m in findAll("ab", re("\\b")):
      spans.add m.matchSpan
    check spans == @[Span(a: 0, b: 0), Span(a: 2, b: 2)]

  test "zero-width iteration matches Oniguruma's findAll/replace/split":
    check replace("ab", re("\\b"), "-") == "-ab-"
    check split("ab", re("\\b")) == @["", "ab", ""]
    check replace("abc", re("(?=b)"), "-") == "a-bc"
    check split("abc", re("(?=b)")) == @["a", "bc"]

# Regression for the worker-thread stack overflow: deep delegation must raise
# RegexLimitError before it exhausts the thread's native stack. A worker
# stack is 2 MiB against the main thread's 8 MiB, and under
# --exceptions:setjmp a delegation level costs ~10 KB, so this used to
# segfault instead of raising.
#
# The outcome crosses the thread boundary as an enum written through a pointer
# to a main-thread local: under --mm:refc each thread owns its heap and frees
# it at thread exit, so a string assigned on the worker would dangle by the
# time the main thread read it.
type
  DeepQuantOutcome = enum
    dqMatched
    dqNoMatch
    dqLimit
    dqUnexpected

  DeepQuantArg = tuple[reps: int, maxDepth: int, outcome: ptr DeepQuantOutcome]

proc deepQuantOnThread(arg: DeepQuantArg) {.thread.} =
  {.cast(gcsafe).}:
    try:
      # A subroutine call per subject character. Subexpression calls run as
      # loop turns holding no native frame, so unlike the still-delegated
      # shapes below this is paced by ``maxRecursionDepth``, not by the
      # byte-budget guard.
      let m = search(
        "a".repeat(arg.reps),
        re("(a(?1)?)"),
        stepLimit = 0,
        maxRecursionDepth = arg.maxDepth,
      )
      arg.outcome[] = if m.found: dqMatched else: dqNoMatch
    except RegexLimitError:
      arg.outcome[] = dqLimit
    except CatchableError:
      arg.outcome[] = dqUnexpected

proc outcomeAt(reps: int, maxDepth: int = DefaultMaxRecursionDepth): DeepQuantOutcome =
  var t: Thread[DeepQuantArg]
  result = dqUnexpected
  createThread(
    t, deepQuantOnThread, (reps: reps, maxDepth: maxDepth, outcome: addr result)
  )
  joinThread(t)

proc deepFullOnThread(arg: DeepQuantArg) {.thread.} =
  {.cast(gcsafe).}:
    try:
      # Fully anchored, so only a full-depth nesting can match: a depth cap
      # below the nesting answers no-match instead of raising.
      let m = search(
        "a".repeat(arg.reps),
        re("\\A(a(?1)?)\\z"),
        stepLimit = 0,
        maxRecursionDepth = arg.maxDepth,
      )
      arg.outcome[] = if m.found: dqMatched else: dqNoMatch
    except RegexLimitError:
      arg.outcome[] = dqLimit
    except CatchableError:
      arg.outcome[] = dqUnexpected

proc outcomeFullAt(
    reps: int, maxDepth: int = DefaultMaxRecursionDepth
): DeepQuantOutcome =
  var t: Thread[DeepQuantArg]
  result = dqUnexpected
  createThread(
    t, deepFullOnThread, (reps: reps, maxDepth: maxDepth, outcome: addr result)
  )
  joinThread(t)

suite "call depth guard on a worker thread":
  test "a shallow recursion still matches":
    # Under a tiny budget even 20 delegation levels exceed it, so keep the
    # "still matches" shape inside the budget on every build.
    when engine.MaxStackBytes <= 64 * 1024:
      check outcomeAt(5) == dqMatched
    else:
      check outcomeAt(20) == dqMatched

  test "deep recursion is bounded by maxRecursionDepth, not the native stack":
    # Subexpression calls hold no native frame per level, so 2000 levels fit
    # every worker stack on every build: the depth cap answers instead of the
    # byte budget. A stack overflow takes the whole test binary down, so
    # reaching the checks at all is most of the assertion; the anchored pair
    # pins the cap itself (a silent no-match past it, never a raise).
    check outcomeAt(2000, maxDepth = 2000) == dqMatched
    check outcomeFullAt(2000, maxDepth = 2000) == dqMatched
    check outcomeFullAt(2000, maxDepth = 100) == dqNoMatch

  test "a shallow delegation already exceeds a small stack budget":
    # MaxStackBytes is a compile-time budget, so this only pins the
    # first-interval probing when built small (e.g.
    # -d:reniMaxStackBytes=16384): a few re-entry levels already exceed
    # such a budget, and the guard must raise before the native stack is
    # gone. Sampling every sixteenth level from the start would let the
    # overrun precede the first reading instead. Under the default budget
    # this shape matches, which the other guard tests already cover. No
    # construct holds a native frame per repetition anymore, so the probe
    # uses pattern-nested lookaheads: 60 closed re-entries.
    when engine.MaxStackBytes <= 64 * 1024:
      var pat = "a"
      for i in 0 ..< 60:
        pat = "(?=" & pat & ")"
      expect RegexLimitError:
        discard search("a", re(pat), stepLimit = 0)

# These shapes once held a native frame per quantifier repetition -- one frame
# chain per subject character -- and only the byte budget in ``runMachine``
# stood between them and a stack overflow. Every construct runs in the loop
# now, so they match at any repetition count on a 2 MiB worker thread; what
# the suite pins is that none of them regresses into holding native stack
# again.
type DelegatedArg = tuple[pattern: string, reps: int, outcome: ptr DeepQuantOutcome]

proc delegatedOnThread(arg: DelegatedArg) {.thread.} =
  {.cast(gcsafe).}:
    try:
      let m = search("a".repeat(arg.reps) & "b", re(arg.pattern), stepLimit = 0)
      arg.outcome[] = if m.found: dqMatched else: dqNoMatch
    except RegexLimitError:
      arg.outcome[] = dqLimit
    except CatchableError:
      arg.outcome[] = dqUnexpected

proc delegatedOutcome(pattern: string, reps: int): DeepQuantOutcome =
  var t: Thread[DelegatedArg]
  result = dqUnexpected
  createThread(
    t, delegatedOnThread, (pattern: pattern, reps: reps, outcome: addr result)
  )
  joinThread(t)

suite "a delegated construct in a quantifier body stays inside the budget":
  test "a range marker in a quantifier body matches a long subject":
    # ``(?~|x)`` in a sequence used to be walked by ``matchSeqCont`` through
    # a delegate site of its own (~6 native frames a level), so 10_000
    # repetitions exceeded the budget by design. The loop answers consecutive
    # markers inline now, holding no native frame per repetition.
    check delegatedOutcome("(?:(?~|x)a)*b", 10_000) == dqMatched

  test "an alternation lookbehind repeats without overflowing the stack":
    # The last delegated shape: its fixed alternatives used to be retried
    # from a native loop counter, so 10_000 levels could not fit any budget.
    # The remainder lives in a heap entry now, holding no native frame per
    # repetition.  A ``(?:...)`` that opens a condition's body is the one
    # place a repeat still sits on the look-behind (Oniguruma's
    # ``group_head``): the group passes through, entering no frame of its own.
    check delegatedOutcome("(?:()(?(1)(?:(?<=a|xy))?a))*b", 10_000) == dqMatched
    check delegatedOutcome("(?:((?<=a|xy))?a)*b", 10_000) == dqMatched

  test "delegated shapes match well inside the budget":
    # Small repetition counts match on every build: no remaining shape holds
    # a native frame per repetition, so no guard is left to fire early here.
    for reps in [10, 100]:
      check delegatedOutcome("(?:(?~|x)a)*b", reps) == dqMatched
      check delegatedOutcome("(?:()(?(1)(?:(?<=a|xy))?a))*b", reps) == dqMatched
      check delegatedOutcome("(?:((?<=a|xy))?a)*b", reps) == dqMatched

  test "a group around a lookbehind repeats without overflowing the stack":
    # ``runCont`` used to walk continuation-chain links by native recursion,
    # so one capture group around the lookbehind cost ~8 native frames per
    # repetition against the six the depth guard budgets per level. Nothing
    # in the loop walks the chain natively anymore, so this matches on every
    # build; the depth guard below now only paces direct ``runCont`` callers.
    check delegatedOutcome("(?:((?<=a|xy))a)*b", 400) == dqMatched

suite "lookbehind repeats in the loop rather than on the native stack":
  test "a negative lookbehind in a quantifier body matches a long subject":
    # Every repetition used to hold a ``matchLookaround`` frame open, so this
    # answered ``RegexLimitError`` at best and segfaulted at worst. Neither a
    # match nor a rejection needs a frame: the predicate keeps nothing.
    let m = search("a".repeat(20_000) & "b", re("(?:(?<!xy)a)*b"), stepLimit = 0)
    check m.found
    check m.boundaries[0] == 0 .. 20_001

  test "a variable-length positive lookbehind in a quantifier body does too":
    let m = search("a".repeat(20_000) & "b", re("(?:(?<=a?)a)*b"), stepLimit = 0)
    check m.found
    check m.boundaries[0] == 0 .. 20_001

  test "and on a 2 MiB worker stack":
    check delegatedOutcome("(?:(?<!xy)a)*b", 20_000) == dqMatched
    check delegatedOutcome("(?:(?<=a?)a)*b", 20_000) == dqMatched

  test "the loop answers the same lookbehinds as the recursive matcher did":
    check search("xab", re("(?<=x)ab")).found
    check not search("yab", re("(?<=x)ab")).found
    check search("ab", re("(?<!x)ab")).found
    check not search("xab", re("(?<!x)ab"), start = 1).found
    check search("aab", re("(?<=a+)b")).found
    check not search("b", re("(?<=a+)b")).found
    # Captures a positive lookbehind body writes survive it, as a lookahead's do.
    let m = search("xab", re("(?<=(x))ab"))
    check m.found
    check m.boundaries[1] == 0 .. 1
    # A negative lookbehind keeps nothing, not even a matching body's captures.
    # It may not hold a capture itself, but a body it calls may.
    let n = search("ab", re("(?<!\\g<1>)ab(?:(y)){0}"))
    check n.found
    check n.boundaries[1].a < 0

suite "a greedy repeat of a single-way leaf is a scan, not a choice per rep":
  test "the backtrack stack does not grow with the subject":
    # The general greedy path pushes a choice, a continuation frame and a
    # capture snapshot per repetition; a single-way leaf body needs none of
    # them, only the position each repetition ended at.
    let ctx = newMatchContext()
    var m: Match
    check searchIntoCtx(ctx, "a".repeat(50_000) & "b", re("a*b"), m, stepLimit = 0)
    check ctx.scratchCaps.choices <= 16
    check ctx.scratchCaps.frames <= 16

  test "the step limit bounds the scan and not only the verdict":
    # The run is charged in one go, so the limit has to clamp the scan too:
    # charging afterwards raises on the same input, but only after reading the
    # whole subject.
    let ctx = newMatchContext()
    var m: Match
    expect RegexLimitError:
      discard searchIntoCtx(ctx, "a".repeat(200_000), re("\\w+"), m, stepLimit = 10)
    # One byte past the budget is what it takes to charge over the limit.
    check ctx.stepsUsed == 11
    # Classes, character types and a counted cap wider than the budget all
    # take the scan, and none carries a literal the prefilter could refuse the
    # subject on before a step is charged.
    for pattern in ["[a-z]+", "\\w{1,100000}", "\\S*"]:
      expect RegexLimitError:
        discard searchIntoCtx(ctx, "a".repeat(200_000), re(pattern), m, stepLimit = 10)
      check ctx.stepsUsed == 11

  test "a run the budget covers is charged one step per repetition":
    # A span the budget pays for has to come back whole, and cost what the
    # per-repetition loop charged for it. A literal body never reaches the
    # scan, so every pattern here carries a class or a character type.
    let ctx = newMatchContext()
    var m: Match
    check searchIntoCtx(ctx, "aaaa" & "b", re("\\w+b"), m, stepLimit = 100)
    check m.boundaries[0] == 0 .. 5
    # Exactly on the budget: the last repetition is the last step it can pay.
    check searchIntoCtx(ctx, "aaaa", re("^[a-z]+$"), m, stepLimit = 0)
    let exact = ctx.stepsUsed
    check searchIntoCtx(ctx, "aaaa", re("^[a-z]+$"), m, stepLimit = exact)
    check m.boundaries[0] == 0 .. 4
    check ctx.stepsUsed == exact
    # One step short and it raises.
    expect RegexLimitError:
      discard searchIntoCtx(ctx, "aaaa", re("^[a-z]+$"), m, stepLimit = exact - 1)
    # The literal body goes the per-repetition way: its count is the one the
    # scan has to reproduce.
    check searchIntoCtx(ctx, "aaaa", re("^a+$"), m, stepLimit = 0)
    check ctx.stepsUsed == exact
    # Unlimited stays unlimited -- the budget must not overflow into a clamp.
    check searchIntoCtx(ctx, "a".repeat(50_000) & "b", re("\\S+b"), m, stepLimit = 0)
    check m.boundaries[0] == 0 .. 50_001

  test "it still gives repetitions back one at a time":
    check search("aaa", re("a*a")).boundaries[0] == 0 .. 3
    check search("aaaa", re("^a{2,3}a$")).found
    check not search("aaaaa", re("^a{2,3}a$")).found
    check search("abcbc", re("[a-c]*c")).boundaries[0] == 0 .. 5
    check search("12345", re("\\d*5")).boundaries[0] == 0 .. 5
    check search("aaab", re("a*ab")).boundaries[0] == 0 .. 4
    check not search("aa", re("a{3,}")).found
    # A counted cap bounds the scan, not only the loop behind it.
    check search("aaaaa", re("\\w{3}")).boundaries[0] == 0 .. 3
    check not search("aaaaa", re("^[a-z]{2,3}$")).found
    check search("aaaa", re("a{3,}")).boundaries[0] == 0 .. 4
    # Zero-width body: one repetition, then the continuation.
    check search("b", re("(?:)*b")).found

  test "a repetition over malformed bytes is given back one at a time":
    # The differential above quantifies only ``\d+`` and ``\s*``, neither of
    # which matches a stray 0x80..0xBF byte, so no generated pattern builds a
    # run *over* malformed input and then forces a give-back.  A stray
    # continuation byte decodes as a code point of its own, and each
    # repetition has to end where the decoder said it ended -- give back two
    # characters at once and the count desynchronises from the position it
    # counts, reporting the wrong span and then indexing out of range.
    check search("\x0A\x85", re("[^a]*(.)")).boundaries[1] == 1 .. 2
    check search("\x80\x80", re("\\W*(\\S)")).boundaries[1] == 1 .. 2
    check search("\x85\xE3\x81\x82x", re("[^a]*(x)")).boundaries[1] == 4 .. 5

  test "handing a repetition back undoes what ran after it":
    # The repetitions write only ``pos``, but the continuation is not so
    # bounded: ``\K`` moves the match start and nothing pushes an undo for it,
    # so the entry has to carry the scalars the way the general path's snapshot
    # does. With only ``pos`` rolled back, a ``\K`` on the branch that failed
    # kept its ``keepStart`` and moved the reported start of the branch that
    # matched.
    check search("aaa", re("a{1,3}(?i)a|\\b\\Kab")).boundaries[0] == 0 .. 3
    check search("abcaaaaaaaaaaaa", re("a{1,3}(?i)a|\\b\\Kab")).boundaries[0] == 3 .. 7
    # The flags a continuation changed have to come back too.
    check search("aab", re("a*(?i:B)")).boundaries[0] == 0 .. 3

  test "a body with two ways to match keeps the general path":
    # Under (?i) ``ß`` also matches ``ss``, so the repetition has to be
    # re-driven on backtracking and must not take the scan.
    check search("ßss", re("(?i)ß*$")).boundaries[0] == 0 .. 4
    check search("aAa", re("(?i)a*$")).boundaries[0] == 0 .. 3
    check search("ss", re("(?i)ß*ss")).boundaries[0] == 0 .. 2

  test "grapheme repetition still steps by grapheme":
    check search("áb", re("\\X*b")).found

suite "the step budget of a search":
  test "a search runs past the limit while every attempt stays inside it":
    # ``steps`` counts the whole search.  Passing ``stepLimit`` reruns the
    # attempt under its budget, which the bytes the search moved have grown.
    let ctx = newMatchContext()
    var m: Match
    var subject = ""
    for i in 0 ..< 200:
      subject.add "w" & $i & " "
    let reruns = ctx.stepReruns
    check not searchIntoCtx(ctx, subject, re("(\\w+)\\s+\\1\\b"), m, stepLimit = 50)
    check ctx.stepsUsed > 50
    check ctx.stepReruns > reruns

  test "an attempt a lagging stepLimit stopped runs again whole":
    # After the cheap attempts on ``x``, ``stepLimit`` still holds what the
    # first attempt was allowed, short of what the attempt at 30 may take.
    # A repeat of a sequence of runs takes each run's scan as the whole run,
    # so going on from a scan that stopped there would end ``[a-z]+`` early
    # and start the match at 79.  Without the lead chain, which would
    # refuse the starts on ``x`` by their bytes and leave no attempt there.
    let ctx = newMatchContext()
    var m: Match
    let subject = "x ".repeat(15) & "a".repeat(70) & "1 b2!"
    var r = re("(?:[a-z]+\\d\\s*)+!")
    privateAccess(Regex)
    check r.leadChain != nil
    r.leadChain = nil
    check searchIntoCtx(ctx, subject, r, m, stepLimit = 0)
    check m.boundaries[0] == 30 .. 105
    let reruns = ctx.stepReruns
    check searchIntoCtx(ctx, subject, r, m, stepLimit = 100)
    check m.boundaries[0] == 30 .. 105
    check ctx.stepReruns > reruns

  test "a find-longest search reruns its attempts and keeps the longest match":
    # Every position is tried, and the attempts from 30 on pass the lagging
    # ``stepLimit`` one after another, the one at 30 holding the longest
    # match.  A rerun finds the same matches in the same order, so what the
    # cut-short run recorded stands.
    let ctx = newMatchContext()
    var m: Match
    let subject = "x ".repeat(15) & "a".repeat(70) & "1 b2!"
    let r = re("(?:([a-z]+)\\d\\s*)+!", {rfFindLongest})
    for limit in [0, 150]:
      checkpoint $limit
      let reruns = ctx.stepReruns
      check searchIntoCtx(ctx, subject, r, m, stepLimit = limit)
      check m.boundaries.len == 2
      check m.boundaries[0] == 30 .. 105
      check m.boundaries[1] == 102 .. 103
      check (ctx.stepReruns > reruns) == (limit > 0)

  test "an attempt in the search's first block of bytes runs once":
    # The attempt at 0 charges a few steps, and the one at 2 gives up.  At
    # 160,000 a block is 100 bytes, so every attempt of this 43-byte search is
    # in the first and its budget is the limit: ``stepLimit`` does not lag
    # and the give-up is not run again.  Earned a byte at a time, as below a
    # limit of 3,200, the attempt at 2 is owed the steps the one at 0 charged,
    # and pays the limit a second time to collect them.
    let subject = "ab" & "a".repeat(40) & "!"
    let r = re("(?:a|aa)+$")
    let ctx = newMatchContext()
    var m: Match
    let reruns = ctx.stepReruns
    expect RegexLimitError:
      discard searchIntoCtx(ctx, subject, r, m, stepLimit = 160_000)
    check ctx.stepsUsed == 160_001
    check ctx.stepReruns == reruns
    expect RegexLimitError:
      discard searchIntoCtx(ctx, subject, r, m, stepLimit = 1_000)
    check ctx.stepsUsed > 1_001
    check ctx.stepReruns > reruns

  test "the search earns its bytes in whole blocks":
    # At 16,000 a block is 10 bytes and earns 1,000 steps; the start has
    # moved from 40, either way.
    privateAccess(MatchContext)
    let ctx = newMatchContext()
    ctx.attemptStepLimit = 16_000
    ctx.budgetOrigin = 40
    check stepBudget(ctx, 0, 40) == 16_000
    # In the first block the budget is the limit, whatever went before.
    check stepBudget(ctx, 5, 49) == 16_000
    check stepBudget(ctx, 5, 31) == 16_000
    # One block earned: the attempt's own limit is the lesser.
    check stepBudget(ctx, 5, 50) == 16_005
    # Two blocks, 25 bytes: the search's is.
    check stepBudget(ctx, 5_000, 65) == 18_000
    check stepBudget(ctx, 5_000, 15) == 18_000
    # Below a limit of 3,200 a block is one byte.
    ctx.attemptStepLimit = 1_000
    check stepBudget(ctx, 5, 41) == 1_005
    check stepBudget(ctx, 500, 43) == 1_300
    ctx.attemptStepLimit = 3_199
    check stepBudget(ctx, 500, 43) == 3_499
    # At 3,200 a block is two bytes: of the 3 moved, 2 count.
    ctx.attemptStepLimit = 3_200
    check stepBudget(ctx, 500, 43) == 3_400
    # Unlimited stays unlimited.
    ctx.attemptStepLimit = int.high
    check stepBudget(ctx, 5_000, 65) == int.high

  test "a search the required byte refuses charges nothing":
    # The quick reject returns before any attempt; the count of the search
    # before it must not show through.
    let ctx = newMatchContext()
    var m: Match
    check searchIntoCtx(ctx, "aaaa", re("^[a-z]+$"), m)
    check ctx.stepsUsed > 0
    # ``a+b`` requires an ``a``, which ``xyz`` lacks.
    check not searchIntoCtx(ctx, "xyz", re("a+b"), m)
    check ctx.stepsUsed == 0
    check searchIntoCtx(ctx, "aaaa", re("^[a-z]+$"), m)
    check not searchBackwardIntoCtx(ctx, "xyz", re("a+b"), m)
    check ctx.stepsUsed == 0

  test "the budget is measured from where the search starts":
    # The run of ``a`` costs about 2 million steps, more than the limit plus
    # what its own 1,000 bytes earn.  Searched from the start of the subject,
    # the 20,000 bytes of ``x`` before it earn the rest; searched from where
    # the run begins, they earn nothing.  Any limit from the run's first
    # attempt, about 4,000 steps, to the run less what its bytes earn, about
    # 1.9 million, would do; the default pays for the run by itself.  The
    # ``!`` after the run lets the presence test through, and no digit
    # follows it.
    let ctx = newMatchContext()
    var m: Match
    let r = re("(?:a|b)*[!?]\\d")
    const limit = 1_000_000
    let forward = "x".repeat(20_000) & "a".repeat(1_000) & "!"
    check not searchIntoCtx(ctx, forward, r, m, stepLimit = limit)
    expect RegexLimitError:
      discard searchIntoCtx(ctx, forward, r, m, start = 20_000, stepLimit = limit)
    let backward = "a".repeat(1_000) & "!" & "x".repeat(20_000)
    check not searchBackwardIntoCtx(ctx, backward, r, m, stepLimit = limit)
    expect RegexLimitError:
      discard
        searchBackwardIntoCtx(ctx, backward, r, m, start = 1_000, stepLimit = limit)

suite "a greedy repeat retreats to the byte its continuation requires":
  # ``annotateContinuations`` writes ``quantFollowByte`` where the
  # continuation can begin with exactly one ASCII character, and
  # ``retreatToFollowByte`` then skips every give-back whose stop position
  # does not hold it.  The failure mode is the one C24's rewrite has: a
  # continuation that can begin with something the walk did not state, so a
  # position that *could* have matched is skipped and the match is lost.
  # Every case below therefore names the answer the unfiltered give-back
  # gives.

  test "it lands on the last position holding the byte":
    check search("x \"abc\" y", re("\".*\"")).boundaries[0] == 2 .. 7
    # Several occurrences: greedy still takes the furthest.
    check search("x \"a\"b\"c\" y", re("\".*\"")).boundaries[0] == 2 .. 9
    # None past the run's start: no give-back succeeds and the attempt fails.
    check not search("x \"abc y", re("\".*\"")).found
    check search("zaxxbxxbz", re("a.*b")).boundaries[0] == 1 .. 8

  test "the repeat's minimum still bounds the retreat":
    # The body has to overlap the continuation, or ``annotateContinuations``
    # rewrites the repeat to possessive and no give-back is offered at all.
    check search("aaaab", re("[ab]{2,}b")).boundaries[0] == 0 .. 5
    check search("aab", re("[ab]{2,}b")).boundaries[0] == 0 .. 3
    check not search("aaab", re("[ab]{5,}b")).found
    # The byte occurs below the minimum only: the retreat must not reach it.
    check not search("baaa", re("[ab]{2,}b")).found

  test "a multibyte tail is walked by its stored positions":
    # Past the ASCII run each repetition has a position of its own, and a
    # multibyte lead byte is never the ASCII byte the continuation wants.
    check search("ab本cd本e", re("[^!]*e")).boundaries[0] == 0 .. 11
    check search("本本x", re(".*x")).boundaries[0] == 0 .. 7
    check search("a本b本b", re("a.*b")).boundaries[0] == 0 .. 9

  test "the end of the subject is not a position the continuation can use":
    # The retreat starts one repetition below the run's end, so the position
    # past the last byte -- where the continuation has nothing to consume --
    # is never a candidate.
    check not search("aaa", re(".*b")).found
    check search("aaab", re(".*b")).boundaries[0] == 0 .. 4
    # Every give-back rejected but the first: the retreat lands on zero.
    check search("ba", re(".*b")).boundaries[0] == 0 .. 1

  test "a continuation with more than one first character states no byte":
    # ``\s*=`` can begin with a space or with ``=``, so no byte is written.
    # Neither is in ``[a-z]``, so the repeat is made possessive instead (the
    # suite below checks it); a set is read only where the body overlaps.
    check search("ab  = ef", re("[a-z]*\\s*=")).boundaries[0] == 0 .. 5
    # A singleton the body cannot match is the possessive rewrite's case, not
    # this one: ``\w`` and ``=`` are disjoint, so no give-back is left to skip.
    check search("ab cd=ef", re("\\w*=")).boundaries[0] == 3 .. 6
    # A non-ASCII continuation states no byte either: a literal past ASCII
    # states no first character at all (the suite below checks it).
    check search("ab本cd本", re(".*本")).boundaries[0] == 0 .. 10

  test "what ran after the skipped give-backs is still undone":
    # The retreat replaces dispatches that would have failed, so the scalars a
    # continuation moved must roll back exactly as they did before.  ``\K`` is
    # zero-width, so it leaves the follow byte in place and still moves the
    # reported start.
    check search("aaab", re(".*\\Kb")).boundaries[0] == 3 .. 4
    # The retreat lands on the last ``b``, ``\K`` moves the start there, ``c``
    # fails, and the next retreat has to report the earlier ``b``, not it.
    check search("abcb", re(".*\\Kbc")).boundaries[0] == 1 .. 3
    check search("abzbc", re(".*\\Kbc")).boundaries[0] == 3 .. 5

  test "folding turns the annotation off":
    # ``annotateContinuations`` does not run at all under case folding, and
    # below a flag group it descends with ``mayRewrite`` off, so neither the
    # rewrite nor the follow byte is claimed there.  ``a*A`` keeps every
    # give-back either way.
    check search("aaa", re("(?i)a*A")).boundaries[0] == 0 .. 3
    check search("aaa", re("(?i:a*A)")).boundaries[0] == 0 .. 3
    check search("aaa", re("a*A", {rfIgnoreCase})).boundaries[0] == 0 .. 3
    check not search("aaa", re("(?:(?i)a*)A")).found

suite "a greedy repeat retreats to the bytes a set states":
  # Where the continuation can begin with more than one character but not
  # with every ASCII byte, ``annotateContinuations`` names a ``FollowSet``
  # in ``quantFollowByte``, and the retreat skips the give-backs whose stop
  # position holds a byte outside it.  The same failure mode as above: a
  # skipped position that could have matched.  Every answer below is the
  # one the give-backs gave before the set (checked against 468db10).

  proc followOf(pattern: string): (int16, seq[FollowSet]) =
    ## The first greedy repeat's ``quantFollowByte`` in ``pattern``, and the
    ## pattern's sets.
    privateAccess(Regex)
    let r = re(pattern)
    proc walk(n: Node): Node =
      if n == nil:
        return nil
      if n.kind == nkQuantifier and n.quantKind == qkGreedy:
        return n
      for c in n.childNodes:
        let q = walk(c)
        if q != nil:
          return q

    (walk(r.ast).quantFollowByte, r.followSets)

  test "several first characters name a set, past ASCII included":
    let (follow, sets) = followOf(".*[^A-Z]")
    check follow == int16(FollowSetBase)
    check sets.len == 1
    check 'A'.uint8 notin sets[0].bytes and 'Z'.uint8 notin sets[0].bytes
    check '1'.uint8 in sets[0].bytes and '\n'.uint8 in sets[0].bytes
    # Every byte from 0x80 up, whatever the continuation accepts there.
    for b in 0x80'u8 .. 0xFF'u8:
      check b in sets[0].bytes
    let (f2, s2) = followOf(".*[A-Z]")
    check f2 == int16(FollowSetBase)
    check 'a'.uint8 notin s2[0].bytes and 0xE6'u8 in s2[0].bytes

  test "a set that admits every ASCII byte is not written":
    check followOf("[a-z]*[\\x00-\\x7F]")[0] == -1
    # One ASCII byte keeps the byte, which ``memrchr`` reads faster.
    check followOf(".*b")[0] == int16('b')

  test "one ASCII byte with characters past ASCII names a set":
    let (follow, sets) = followOf(".*[本x]")
    check follow == int16(FollowSetBase)
    check sets.len == 1
    check sets[0].bytes == {'x'.uint8} + {0x80'u8 .. 0xFF'u8}
    check search("x本ay", re(".*[本x]")).boundaries[0] == 0 .. 4
    # A literal past ASCII states no first character, so nothing is named.
    check followOf(".*本") == (-1'i16, newSeq[FollowSet]())

  test "a continuation the body cannot begin is possessive, not a set":
    proc firstQuant(n: Node): Node =
      if n == nil:
        return nil
      if n.kind == nkQuantifier:
        return n
      for c in n.childNodes:
        let q = firstQuant(c)
        if q != nil:
          return q

    let q = firstQuant(re("[a-z]*\\s*=").ast)
    check q.quantKind == qkPossessive
    check q.quantFollowByte == -1

  test "past the cap a repeat keeps every give-back":
    # Distinct sets ``[^xy]``, one per branch, more than ``MaxFollowSets``.
    privateAccess(Regex)
    var branches: seq[string]
    for x in 'a' .. 'z':
      for y in succ(x) .. 'z':
        branches.add ".*[^" & x & y & "]"
    check branches.len > 256
    let r = re(branches.join("|"))
    check r.followSets.len == 256
    var follows: seq[int16]
    proc walk(n: Node) =
      if n == nil:
        return
      if n.kind == nkQuantifier and n.quantKind == qkGreedy:
        follows.add n.quantFollowByte
      for c in n.childNodes:
        walk(c)

    walk(r.ast)
    check follows.len == branches.len
    check follows[255] == int16(FollowSetBase + 255)
    check follows[256] == -1 and follows[^1] == -1
    check search("abab", r).boundaries[0] == 0 .. 4

  test "one set is stored once":
    let (follow, sets) = followOf(".*[^A-Z]|x.*[^A-Z]")
    check follow == int16(FollowSetBase)
    check sets.len == 1

  test "it lands on the last position whose byte is in the set":
    check search("AA1A", re(".*[^A-Z]")).boundaries[0] == 0 .. 3
    check not search("AAAA", re(".*[^A-Z]")).found
    check search("ab12cd", re("\\w+\\d")).boundaries[0] == 0 .. 4
    # Every start reads the run to the end and back: rebar's quadratic.
    var spans: seq[Span]
    for m in findAll("A".repeat(100), re(".*[^A-Z]|[A-Z]")):
      spans.add m.boundaries[0]
    check spans.len == 100
    check spans[0] == 0 .. 1 and spans[99] == 99 .. 100

  test "the repeat's minimum still bounds the retreat":
    check search("AA1A", re("[A-Z0-9]{2,}[^A-Z]")).boundaries[0] == 0 .. 3
    # The only admitted byte is below the minimum.
    check not search("A1AA", re("[A-Z0-9]{2,}[^A-Z]")).found

  test "a multibyte tail is walked by its stored positions":
    check search("本AA", re(".*[^A-Z]")).boundaries[0] == 0 .. 3
    check search("A本A", re(".*[^A-Z]")).boundaries[0] == 0 .. 4
    check search("a\u2003b", re("\\w+\\s")).boundaries[0] == 0 .. 4
    check search("x本y本z", re(".*\\p{Han}")).boundaries[0] == 0 .. 8

  test "a malformed byte past ASCII is never skipped":
    check search("\xC1\x81AA", re(".*[^A-Z]")).boundaries[0] == 0 .. 2
    check search("A\xC1\x81A", re("A.*[^B-Z]")).boundaries[0] == 0 .. 4

suite "a lazy repeat of a single-way leaf is a scan, not a choice per rep":
  # The mirror image of the greedy scan above.  Greedy takes every repetition
  # it can and hands them back; lazy takes as few as it can and adds them, so
  # the general path pushes a choice and re-enters the dispatch once per
  # character the body steps over.  Where the compiler can name the leaf the
  # continuation must match, the matcher walks the body forward to the next
  # position that leaf admits instead, and pushes one choice for the run.

  proc lazyScanned(pattern: string, flags: RegexFlags = {}): bool =
    ## Whether any lazy repeat in ``pattern`` carries the annotation the scan
    ## is gated on.  What the gates refuse is not visible in an answer -- both
    ## paths answer the same thing -- so read the annotation itself.
    proc walk(n: Node): bool =
      if n == nil:
        return false
      if n.kind == nkQuantifier and n.quantKind == qkLazy and n.quantNextLeaf != nil:
        return true
      for c in n.childNodes:
        if walk(c):
          return true
      false

    walk(re(pattern, flags).ast)

  test "the backtrack stack does not grow with the subject":
    let ctx = newMatchContext()
    var m: Match
    check searchIntoCtx(ctx, "a".repeat(50_000) & "b", re("a*?b"), m, stepLimit = 0)
    check m.boundaries[0] == 0 .. 50_001
    check ctx.scratchCaps.choices <= 16
    check ctx.scratchCaps.frames <= 16

  test "it still takes as few repetitions as it can":
    check search("aaa", re("a*?a")).boundaries[0] == 0 .. 1
    check search("aaaaab", re("a{2,4}?b")).boundaries[0] == 1 .. 6
    check search("aaab", re("a{0,2}?b")).boundaries[0] == 1 .. 4
    check search("aaaab", re("a{3,}?b")).boundaries[0] == 0 .. 5
    check search("12345", re("\\d*?5")).boundaries[0] == 0 .. 5
    check search("abcbc", re("[a-c]*?c")).boundaries[0] == 0 .. 3
    check search("b", re("a*?b")).boundaries[0] == 0 .. 1
    check not search("aaa", re("a*?b")).found

  test "the scan resumes past a position the continuation refused":
    # ``b`` admits position 1, where ``bc`` does not match; the retry has to
    # carry on from there rather than give up or start over.
    check search("xbxbc", re("\\w*?bc")).boundaries[0] == 0 .. 5
    check search("say \"hi\" there", re("\"[^\"]*?\"")).boundaries[0] == 4 .. 8

  test "a scan that cannot reach a minimum or a later position fails":
    # ``qmin`` is not reached: the scan must not start from an under-filled
    # count and hand the continuation repetitions the body never matched.
    check not search("aab", re("a{3,}?b")).found
    # The first leaf the scan admits is refused by the rest of the
    # continuation, and no later repetition reaches another admissible
    # position, so the choice has to be popped and the match fail.
    check not search("abcby", re("\\w*?[b]cx")).found
    # ``maxRep`` is reached before the leaf admits anything.
    check not search("aab", re("a{2}?c")).found

  test "a repetition over malformed bytes still ends where the decoder said":
    check search("\x80\x80x", re("[^a]*?(.)x")).boundaries[1] == 1 .. 2
    # The first case's continuation leaf is ``.``, which the annotation
    # refuses, so only the general path runs.  A leaf the scan does read has
    # to stop where the decoder said too: a stray continuation byte decodes
    # as a code point of its own, and the scan counts those same steps.
    check search("\x80\x80x", re("[^a]*?(x)")).boundaries[1] == 2 .. 3

  test "resuming the scan undoes what ran after it":
    # The repetitions write only ``pos``; the continuation is not so bounded,
    # so the entry carries the scalars the way the general path's snapshot
    # does.  Here ``\K`` moves the match start at a position the continuation
    # then refuses, and the start it reports must not survive into the one
    # that matches.
    check search("xbxbc", re("\\w*?\\Kbc")).boundaries[0] == 3 .. 5
    check search("abcaaaaaaaaaaaa", re("a{1,3}?(?i)a|\\b\\Kab")).boundaries[0] == 3 .. 5

  test "a body or a leaf with two ways to match keeps the general path":
    # Under (?i) ``a`` also matches ``A`` and ``ß`` matches ``ss``, so one
    # variant no longer decides the body or the leaf test.  A ``(?i)`` that
    # spans the pattern is lifted into the flags the annotation is chosen
    # under, which refuse it there.  One further in is an isolated flag group,
    # and a scoped ``(?i:...)`` restores the flags on its way out, so neither
    # reaches those flags: it is the matcher's own check on the flags in force
    # that refuses these, and the annotation is there.
    check not lazyScanned("(?i)a*?B")
    check lazyScanned("x(?i)a*?B")
    check search("xaab", re("x(?i)a*?B")).boundaries[0] == 0 .. 4
    check search("aab", re("(?i)a*?B")).boundaries[0] == 0 .. 3
    check search("aAab", re("(?i)a*?b")).boundaries[0] == 0 .. 4
    check search("\xC3\x9Fss", re("(?i)\xC3\x9F*?ss")).boundaries[0] == 0 .. 2
    check search("aab", re("(?i:a*?B)")).boundaries[0] == 0 .. 3

  test "the runtime gates keep what the annotation cannot see":
    # The scan steps the body with one way per repetition, so a body with two
    # ways has to stay on the general path even where the continuation leaf is
    # known: committing to the first branch steps over the match.
    check lazyScanned("(?:abcd|a)*?bc")
    check search("abcdbx", re("(?:abcd|a)*?bc")).boundaries[0] == 0 .. 3
    # Under (?i) a class is not one test, and the scan's leaf test reads the
    # fold variant rather than the plain byte.  The annotation is there, so
    # only the gates keep this case off the scan.
    check lazyScanned("x(?i)a*?[b]")
    check search("xaab", re("x(?i)a*?[b]")).boundaries[0] == 0 .. 4
    check search("aab", re("(?i)a*?[b]")).boundaries[0] == 0 .. 3

  test "the leaf has to be one the continuation cannot get past":
    check lazyScanned("a*?b")
    check lazyScanned("(a*?)b") # a capture finishes into its own continuation
    check lazyScanned("(?:a*?|x)b") # and so does an alternation branch
    check lazyScanned("(?>a*?bc)") # ``bc`` is inside the atomic group, not past it
    check search("aabc", re("(?>a*?bc)")).boundaries[0] == 0 .. 4
    # A run of literals is one leaf too, just a wider test.
    check lazyScanned("<!--.*?--\x3ex")
    check search("<!--a--\x3eb<!--c--\x3ex", re("<!--.*?--\x3ex")).boundaries[0] ==
      0 .. 18
    # A positive look-ahead demands its own first character at the very
    # position the scan would stop at, so its leaf is required there even
    # though the assertion consumes nothing.
    check lazyScanned("a*?(?=b)")
    check search("aab", re("a*?(?=b)")).boundaries[0] == 0 .. 2
    check lazyScanned("a*?(?=b)c")
    check not search("aabc", re("a*?(?=b)c")).found # ``b`` and ``c`` at once
    check lazyScanned("a*?(?=\\Kb)") # ``\\K`` rolls back with the failed position
    check search("aab", re("a*?(?=\\Kb)")).boundaries[0] == 2 .. 2
    # Anything zero-width that can hold at a position without fixing its
    # character still claims nothing.
    check not lazyScanned("a*?(?!b)")
    check not lazyScanned("a*?(?<=a)")
    check not lazyScanned("a*?(?=b|c)") # two ways in, so no one leaf
    check not lazyScanned("a*?(?=b*)") # a body that need not consume
    check not lazyScanned("a*?") # nothing follows
    check not lazyScanned("a*?$") # nothing that consumes does
    check not lazyScanned("a*?.") # ``.`` is no character test
    check not lazyScanned("a*?(?:b|c)") # an alternation is not one leaf either
    check not lazyScanned("a*?b*") # nor is a repeat that need not match
    # Zero-width is read past, not stopped at: the leaf is what follows it.
    # Only ``nkAnchor`` used to be, which left an empty group blocking.
    check lazyScanned("a*?(?:)b")
    check search("aab", re("a*?(?:)b")).boundaries[0] == 0 .. 3
    check lazyScanned("a*?b{0,0}c")
    check search("aac", re("a*?b{0,0}c")).boundaries[0] == 0 .. 3
    # So is a switch whose body consumes nothing first.  One whose body can
    # consume first is a second way in, even where it may match empty.
    check lazyScanned("\\w*?(?m:\\b)x")
    check search("ab x", re("\\w*?(?m:\\b)x")).boundaries[0] == 3 .. 4
    check not lazyScanned("a*?(?m:b?)c")
    check search("aabc", re("a*?(?m:b?)c")).boundaries[0] == 0 .. 4
    # An ``X?`` runs its body once, so a lazy repeat inside it hands over to
    # what follows the ``X?``.
    check lazyScanned("(?:xa*?)?y")
    check search("xaay", re("(?:xa*?)?y")).boundaries[0] == 0 .. 4

  test "a construct that cuts the backtracking keeps the general path":
    # Inside ``(?>...)`` a repeat that stopped later than it does today could
    # not be asked to stop earlier again, so the scan must not reach past the
    # group's end.
    check not lazyScanned("(?>a*?)b")
    check search("aab", re("(?>a*?)b")).boundaries[0] == 2 .. 3
    check not lazyScanned("(?=a*?)b")
    # A flag group's end restores the flags the leaf would then be read under.
    check not lazyScanned("(?s:a*?)b")
    # ``\\g<...>`` makes a group body's continuation the call site's, so what
    # follows the group lexically proves nothing about what follows the body.
    check not lazyScanned("(a*?)b\\g<1>")
    check lazyScanned("(a*?b)c") # ... but the sibling inside it is still safe
    check search("aabaa", re("(a*?)b\\g<1>")).boundaries[0] == 0 .. 3

suite "the lazy scan agrees with a walk of one repetition at a time":
  # The machine's lazy arm and ``concatAnswer`` run one scan,
  # [lazyScanAdvance], so checking ``concatAnswer`` against the machine no
  # longer covers it.  The reference here is the walk the machine ran before
  # the two shared it: one repetition of the body through ``matchWithCont``
  # at a time, the next leaf tested before each.  Both run from every start,
  # and must agree on the answer, the position, the count, the steps
  # charged, and where a step limit raises.

  proc walkReference(
      ctx: MatchContext, body, nextLeaf: Node, count: var int, maxRep: int
  ): bool =
    privateAccess(MatchContext)
    while true:
      if ctx.pos < ctx.subjectEnd and leadLeafEnd(ctx, nextLeaf) >= 0:
        return true
      if maxRep >= 0 and count >= maxRep:
        return false
      let before = ctx.pos
      if not matchWithCont(ctx, body, TrueCont):
        ctx.pos = before
        return false
      if ctx.pos == before:
        return false
      inc count

  proc lazyNodes(n: Node, acc: var seq[Node]) =
    if n == nil:
      return
    if n.kind == nkQuantifier and n.quantKind == qkLazy and n.quantNextLeaf != nil:
      acc.add n
    for c in n.childNodes:
      lazyNodes(c, acc)

  proc compareScan(
      pattern: string,
      subject: string,
      flags: RegexFlags = {},
      inForce: Option[RegexFlags] = none(RegexFlags),
      lookLimit = -1,
  ): int =
    ## The starts, counts and limits the scan and the walk differ at; -1
    ## when ``pattern`` has no lazy repeat the scan would run.
    privateAccess(MatchContext)
    var r = re(pattern, flags)
    var nodes: seq[Node]
    lazyNodes(r.ast, nodes)
    if nodes.len == 0:
      return -1
    let ctx = newMatchContext(r.captureCount)
    for node in nodes:
      let body = node.quantBody
      let nextLeaf = node.quantNextLeaf
      for stepLimit in [0, 1, 2, 3, 5, 8, 13, 40]:
        for start in 0 .. subject.len:
          for (count0, maxRep) in [
            (0, node.quantMax), (0, -1), (0, 0), (0, 1), (0, 3), (2, 4), (1, -1)
          ]:
            var answers: array[2, (bool, int, int, int, bool)]
            for side in 0 .. 1:
              resetForRegex(ctx, subject, addr r, stepLimit, DefaultMaxRecursionDepth)
              resetForPosition(ctx, start, start)
              if inForce.isSome:
                ctx.flags = inForce.get
              if lookLimit >= 0:
                ctx.lookLimit = lookLimit
              ctx.steps = 0
              var count = count0
              var found = false
              var raised = false
              try:
                found =
                  if side == 0:
                    lazyScanAdvance(ctx, body, nextLeaf, count, maxRep)
                  else:
                    walkReference(ctx, body, nextLeaf, count, maxRep)
              except RegexLimitError:
                raised = true
              # A false leaves ``pos`` and ``count`` to the caller, which
              # restores both; a raise leaves only the steps.
              answers[side] =
                if raised:
                  (false, -1, -1, ctx.steps, true)
                elif found:
                  (true, ctx.pos, count, ctx.steps, false)
                else:
                  (false, -1, -1, ctx.steps, false)
            if answers[0] != answers[1]:
              inc result
              echo pattern,
                " on ",
                subject.escape,
                " from ",
                start,
                " count ",
                count0,
                " max ",
                maxRep,
                " limit ",
                stepLimit,
                ": ",
                answers[0],
                " vs ",
                answers[1]

  const Subjects = [
    "", "x", "ab {c}", "a b c {d} e {f}", "aaa{ab {", " { {{  {", "line\nnext {x}\n {",
    "caf\xC3\xA9 {\xE6\x97\xA5 {", "\x80 {\xC3 {\xF0\x9F {", "--x-->--->x",
    "aaaaaaaaaaaaaaaaaaaab",
  ]

  test "a string as the next leaf":
    for subject in Subjects:
      check compareScan(".*? \\{", subject) == 0
      check compareScan("[^}]*? \\{", subject) == 0
      check compareScan("\\w*?ab", subject) == 0
      check compareScan("[a-z]*?\\{x", subject) == 0 # the body refuses the first byte
      check compareScan("[ {]*?\\{\\{", subject) == 0 # the body takes it
      check compareScan("<!--.*?-->", subject) == 0
      check compareScan(".*?\xC3\xA9 ", subject) == 0 # a first byte past ASCII
      check compareScan(".{2,5}? \\{", subject) == 0
      check compareScan(".*? \\{", subject, {rfMultiline}) == 0

  test "a literal, a class and a type as the next leaf":
    for subject in Subjects:
      check compareScan(".*?\\{", subject) == 0
      check compareScan("a*?b", subject) == 0
      check compareScan(".*?[{}]", subject) == 0
      check compareScan(".*?\\s", subject) == 0
      check compareScan("\\S*?\xC3\xA9", subject) == 0
      check compareScan(".*?\xC3\xA9", subject) == 0 # the run passes every ASCII byte
      check compareScan(".*?\xE6\x97\xA5", subject) == 0
      check compareScan(".{0,3}?\\x{E9}", subject) == 0
      check compareScan("[^\\n]*?\\n", subject) == 0

  test "the flags in force, not the pattern's, decide the run":
    # The machine scans under ``ctx.flags``, which a flag group moves away
    # from the flags the gates were bound under; ``.`` takes ``\n`` under
    # ``(?m)`` only.
    for subject in Subjects:
      check compareScan(".*? \\{", subject, inForce = some({rfMultiline})) == 0
      check compareScan(
        ".*? \\{", subject, {rfMultiline}, inForce = some(RegexFlags({}))
      ) == 0
      check compareScan("\\w*?ab", subject, inForce = some({rfAsciiWord})) == 0

  test "a count past int32 is stored at its top, not raised on":
    # An unbounded repeat over a subject past 2 GiB, which no test can hold.
    check storedCount(0) == 0
    check storedCount(int(int32.high)) == int32.high
    when sizeof(int) > 4: # a 32-bit ``int`` cannot hold the count
      check storedCount(int(int32.high) + 1) == int32.high

  test "a look-behind window bounds the run":
    for subject in Subjects:
      for limit in 0 .. subject.len:
        check compareScan(".*? \\{", subject, lookLimit = limit) == 0
        check compareScan("a*?b", subject, lookLimit = limit) == 0

  test "the scan answers where the machine reaches it":
    # Shapes ``concatAnswer`` never takes, each run by the machine; an
    # alternation branch no subject here holds (``|\\x{10FFFF}{2}``) keeps the oracle's
    # body off the scan, so it repeats one ``matchWithCont`` at a time.
    const shapes = [
      # the header part of rebar's unstructured-to-json/extract: a lazy class
      # inside a capture inside a repeated alternation group
      (
        "((?:(?:\\[[^\\]]*?\\]|\\([^\\)]*?\\)): )*)(.*?) \\{([^\\}]*)\\}",
        "((?:(?:\\[(?:[^\\]]|\\x{10FFFF}{2})*?\\]|\\((?:[^\\)]|\\x{10FFFF}{2})*?\\)): )*)((?:.|\\x{10FFFF}{2})*?) \\{([^\\}]*)\\}",
      ),
      ("(?:x|(.*?) \\{)!", "(?:x|((?:.|\\x{10FFFF}{2})*?) \\{)!"),
      ("a(?m).*? \\{", "a(?m)(?:.|\\x{10FFFF}{2})*? \\{"),
      ("(?<=a.*? \\{)x", "(?<=a(?:.|\\x{10FFFF}{2})*? \\{)x"),
      ("(?<=\\{.{0,3}? \\{)x", "(?<=\\{(?:.|\\x{10FFFF}{2}){0,3}? \\{)x"),
      ("(?=.*? \\{)\\w+", "(?=(?:.|\\x{10FFFF}{2})*? \\{)\\w+"),
      (
        "(?:\\x{10FFFF}|(\\w*?)\xC3\xA9 \\{)",
        "(?:\\x{10FFFF}|((?:\\w|\\x{10FFFF}{2})*?)\xC3\xA9 \\{)",
      ),
      (
        "(?:\\x{10FFFF}|(\\w*?)\xC3\xA9)",
        "(?:\\x{10FFFF}|((?:\\w|\\x{10FFFF}{2})*?)\xC3\xA9)",
      ),
      (
        "(?:\\x{10FFFF}|\\S*? \\{(\\d))",
        "(?:\\x{10FFFF}|(?:\\S|\\x{10FFFF}{2})*? \\{(\\d))",
      ),
      ("([ab]*?)ab\\1", "((?:[ab]|\\x{10FFFF}{2})*?)ab\\1"),
    ]
    const subjects = [
      "[1:2]: (3): msg here {src:1}",
      "x! a b {! a {",
      "a\nb {x",
      "aa {x a\n {x",
      "\xC3\xA9 {x caf\xC3\xA9 {",
      "{ab {x{ {x",
      "abab abaab",
      "\x80a \xC3 {1",
      # these two need repetitions before the string: a run, then the rest
      "x {1 xyz {2",
      "aaba",
    ]
    for (pattern, oracle) in shapes:
      var hit, miss: seq[Node]
      lazyNodes(re(pattern).ast, hit)
      lazyNodes(re(oracle).ast, miss)
      check hit.len > 0
      for n in miss: # annotated, but the body is no leaf
        check n.quantBody.kind notin
          {nkString, nkLiteral, nkEscapedLiteral, nkCharClass, nkCharType}
      let r = re(pattern)
      let o = re(oracle)
      check not (r.ast.kind == nkConcat and r.ast.concatAnswer)
      for subject in subjects:
        for start in 0 .. subject.len:
          let a = search(subject, r, start)
          let b = search(subject, o, start)
          check a.found == b.found
          if a.found and b.found:
            check a.boundaries == b.boundaries
    # The answers after a run, pinned: the oracle alone would not show that a
    # subject reached one.
    let d = search("xyz {2", re("(?:\\x{10FFFF}|\\S*? \\{(\\d))"))
    check d.found and d.boundaries == @[Span(a: 0, b: 6), Span(a: 5, b: 6)]
    let g = search("aaba", re("([ab]*?)ab\\1"))
    check g.found and g.boundaries == @[Span(a: 0, b: 4), Span(a: 0, b: 1)]

suite "the ASCII class bitset and the atom walk agree by construction":
  # ``classAdvance`` answers a one-byte class member test from a bitset the
  # compiler precomputed, instead of walking the class's atoms.  The bitset is
  # sound only because of one claim, made by [exactAsciiClassSet]: below
  # U+0080 every atom reads the same whatever the ASCII-restriction flags say,
  # so the set is *exact* there and a negated class may complement it.  That
  # claim is the whole safety argument, and it is the kind that decays quietly
  # -- an atom kind that does read a flag below U+0080 breaks it with every
  # existing test still green.
  #
  # So the invariant is checked against the walk the bitset replaced, run
  # directly: [matchCcAtom] over the class's own atoms is what the matcher
  # would have called, and the suite asserts byte for byte that the compiled
  # pattern agrees with it.  The oracle needs the flags in hand, so each
  # prefix carries its own; under ``(?i)`` the bitset is not consulted at all
  # (the matcher gates it on the flag's absence) and folding puts the answer
  # out of [matchCcAtom]'s reach, so those prefixes are cross-checked against
  # the nested spelling ``[[C]]`` instead, which parses to a different tree
  # and matches the same thing.

  const ClassBodies = [
    "a",
    "az",
    "a-z",
    "0-9",
    "A-Za-z0-9_",
    " ",
    " \\n",
    "\\t\\r\\f\\v",
    "-",
    "\\d",
    "\\D",
    "\\w",
    "\\W",
    "\\s",
    "\\S",
    "\\h",
    "\\H",
    "[:alpha:]",
    "[:^alpha:]",
    "[:alnum:]",
    "[:space:]",
    "[:punct:]",
    "[:ascii:]",
    "[:^ascii:]",
    "[:xdigit:]",
    "[:upper:]",
    "[:lower:]",
    "[:word:]",
    "[:cntrl:]",
    "[:graph:]",
    "[:print:]",
    "[:blank:]",
    "\\w\\s",
    "0-9[:alpha:]",
    "a-z\\d_",
    "\\D\\S",
    # Ranges that cross the ASCII boundary: the byte container fills to 0xFF,
    # not to 0x7F, and the low half still has to read the same both ways.
    "a-\xC3\xBF",
    "\x00-\xC2\x85",
    "\\x{41}-\\x{5A}",
    # The atom kinds the bitset only started admitting once the exactness
    # probe could clear them: a property, whose ASCII half has to be shown
    # flag-invariant one byte at a time, and the two composites, which are
    # exact only if every part they are built from is.
    "\\p{Word}",
    "\\p{Space}",
    "\\p{Alpha}",
    "\\P{Alpha}",
    "[a-z]",
    "[^a-z]",
    "a-z&&[:alpha:]",
    "\\p{Word}&&[^0-9]",
  ]

  const FlagPrefixes = [
    ("", {}),
    ("(?i)", {rfIgnoreCase}),
    ("(?I)", {rfIgnoreCaseAscii}),
    ("(?iI)", {rfIgnoreCase, rfIgnoreCaseAscii}),
    ("(?W)", {rfAsciiWord}),
    ("(?D)", {rfAsciiDigit}),
    ("(?S)", {rfAsciiSpace}),
    ("(?P)", {rfAsciiPosix}),
    ("(?W)(?D)(?S)(?P)", {rfAsciiWord, rfAsciiDigit, rfAsciiSpace, rfAsciiPosix}),
    (
      "(?i)(?W)(?D)(?S)(?P)",
      {rfIgnoreCase, rfAsciiWord, rfAsciiDigit, rfAsciiSpace, rfAsciiPosix},
    ),
    (
      "(?iI)(?W)(?D)(?S)(?P)",
      {
        rfIgnoreCase, rfIgnoreCaseAscii, rfAsciiWord, rfAsciiDigit, rfAsciiSpace,
        rfAsciiPosix,
      },
    ),
  ]
    ## Every flag a class atom can read.  ``(?W)``/``(?D)``/``(?S)``/``(?P)``
    ## are the ASCII restrictions the exactness claim is about; ``(?i)`` is the
    ## one the fast path steps aside for.  ``(?I)`` alone is not: it narrows a
    ## fold that ``(?i)`` has to turn on first, so it folds nothing by itself
    ## and leaves the bitset answering -- which is why its row carries
    ## ``rfIgnoreCaseAscii`` alone and is cross-checked against the atom walk
    ## like the unfolded rows, not against the nested spelling.
    ##
    ## Ignore-case-ASCII is spelled ``(?iI)``, not ``(?i)(?I)``.  Oniguruma
    ## takes only the combined form -- it rejects the split one as an invalid
    ## group option -- so the combined form is the one a conformance
    ## expectation can be written against, and it stays correct if reni ever
    ## follows suit and rejects the split spelling too.
    ##
    ## This axis was held out for a while: a fold bug made the pair disagree
    ## on its own, ``[A-Z]`` missing ``y`` where ``[[A-Z]]`` matched it, so it
    ## was not a same-semantics oracle under these flags and could say nothing
    ## about the bitset.  That is fixed; the axis is back.

  proc firstCharClass(node: Node): Node =
    ## The first ``nkCharClass`` in the tree, or nil.
    if node == nil:
      return nil
    if node.kind == nkCharClass:
      return node
    for child in node.childNodes:
      let found = firstCharClass(child)
      if found != nil:
        return found
    nil

  proc unannotate(node: Node) =
    ## Clear ``asciiSetOk`` everywhere in the tree, so [classBitmapAnswers]
    ## turns every class down and the matcher has to reach ``classHasByte``.
    if node == nil:
      return
    if node.kind == nkCharClass:
      node.asciiSetOk = false
    for child in node.childNodes:
      unannotate(child)

  proc withoutBitset(pattern: string): Regex =
    ## The same pattern compiled and then stripped of its annotation.  The
    ## oracle for the unfolded rows has to stay the *engine's* atom walk: a
    ## reimplementation over ``cls.atoms`` would agree with a ``classHasByte``
    ## that had drifted, and since [exactAsciiClassSet] annotates both ``[C]``
    ## and ``[[C]]`` there is no spelling left that reaches the slow path on
    ## its own.  ``re()`` builds a fresh tree per call, so nothing else sees
    ## this one.
    result = re(pattern)
    unannotate(result.ast)

  test "the bitset really is what answers these classes":
    # Guards the differential below: if the compiler stops annotating them,
    # the comparison still passes while comparing nothing.
    for body in ClassBodies:
      for caret in ["", "^"]:
        for spelling in ["[" & caret & body & "]", "[" & caret & "[" & body & "]]"]:
          let cls = firstCharClass(re(spelling).ast)
          require cls != nil
          checkpoint("spelling=" & spelling)
          check cls.asciiSetOk

  test "only a property atom can read an ASCII restriction below U+0080":
    # What lets [exactAsciiClassSet] skip the probe for every other atom kind.
    # ``matchPosixClass`` answers ASCII from its table above its ``asciiOnly``
    # argument, and so do ``isWordChar`` / ``isDigitChar`` / ``isSpaceChar``;
    # a literal and a range never see a restriction flag at all.  Move any of
    # those ASCII short-circuits and the skip becomes unsound with the rest of
    # the suite still green, so the reading is asserted here directly.
    const Restrict = {rfAsciiWord, rfAsciiDigit, rfAsciiSpace, rfAsciiPosix}
    const NonPropBodies = [
      "a", "a-z", "\\w", "\\W", "\\d", "\\D", "\\s", "\\S", "\\h", "\\H", "\\R",
      "[:word:]", "[:^word:]", "[:digit:]", "[:space:]", "[:alpha:]", "[:alnum:]",
      "[:ascii:]", "[:^ascii:]", "[:punct:]", "[:graph:]", "[:print:]", "[:cntrl:]",
      "[:blank:]", "[:lower:]", "[:upper:]", "[:xdigit:]",
    ]
    for body in NonPropBodies:
      let cls = firstCharClass(re("[" & body & "]").ast)
      require cls != nil
      for atom in cls.atoms:
        require atom.kind notin {ccUnicodeProp, ccNegUnicodeProp}
        for b in 0 .. 127:
          let r = Rune(int32(b))
          if matchCcAtom(r, atom, {}) != matchCcAtom(r, atom, Restrict):
            checkpoint("body=" & body & " byte=" & $b)
            fail()

  test "which rows the bitset actually answers is what the differential assumes":
    # The annotation above is only half the guard: [classBitmapAnswers] is the
    # gate both readers consult, and the differential's oracle depends on which
    # way it goes.  Without ``(?i)`` the bitset must answer, or the comparison
    # compares the atom walk with itself; under ``(?i)`` it must *not*, because
    # there the oracle is the nested spelling, which is only a second path as
    # long as neither spelling reaches the bitset.  Widen the gate to folded
    # input and both halves of those rows would run the same new code with the
    # suite still green -- so the assumption is pinned here instead.
    for (prefix, flags) in FlagPrefixes:
      for body in ClassBodies:
        for caret in ["", "^"]:
          let cls = firstCharClass(re(prefix & "[" & caret & body & "]").ast)
          require cls != nil
          for b in 0'u8 .. 127'u8:
            if classBitmapAnswers(cls, b, flags) != (rfIgnoreCase notin flags):
              checkpoint(
                "prefix=" & prefix & " body=" & body & " caret=" & caret & " byte=" & $b
              )
              fail()

  test "every ASCII byte reads the same through the bitset and through the atoms":
    for (prefix, flags) in FlagPrefixes:
      for body in ClassBodies:
        for caret in ["", "^"]:
          let spelling = prefix & "[" & caret & body & "]"
          let fast = re(spelling)
          require firstCharClass(fast.ast) != nil
          # Both oracles run the whole engine, so a divergence anywhere on the
          # slow path -- not only in the bitset -- shows up here.
          let slow =
            if rfIgnoreCase in flags:
              # Under a fold neither spelling reaches the bitset anyway, and
              # the nested one answers the same question through a different
              # tree, so it stays the second path here.
              re(prefix & "[" & caret & "[" & body & "]]")
            else:
              withoutBitset(spelling)
          for b in 0 .. 127:
            let subject = $chr(b)
            let viaBitset = search(subject, fast).found
            let viaAtoms = search(subject, slow).found
            if viaBitset != viaAtoms:
              checkpoint(
                "prefix=" & prefix & " body=" & body & " caret=" & caret & " byte=" & $b
              )
            check viaBitset == viaAtoms

  test "a class the bitset answers still reads non-ASCII through the atoms":
    # The bitset covers only b < 0x80; everything above it has to keep
    # reaching the range walk, negation included.
    check search("é", re("[^a-z]")).found
    check search("é", re("[a-\xC3\xBF]")).found
    check not search("\xC3\xBF", re("[a-z]")).found
    check search("日", re("[^\\d]")).found
    check search("日", re("[[:^ascii:]]")).found
    check not search("日", re("[[:ascii:]]")).found
suite "ASCII-only case folding is a restriction on both ends":
  # ``(?I)`` narrows ``(?i)`` to ASCII.  That is a statement about *pairs*: a
  # fold applies only when the subject and the character it folds to are both
  # ASCII.  Getting only the subject half right lets an ASCII subject reach its
  # non-ASCII variants -- ``k`` is a case fold of U+212A KELVIN SIGN and ``s``
  # of U+017F LATIN SMALL LETTER LONG S -- so ``[[:^ascii:]]`` would match
  # ``k``.  Every expectation here is Oniguruma 6.9.10's answer.
  #
  # Oniguruma rejects ``(?i)(?I)`` as an invalid group option and takes only
  # the combined ``(?iI)``, so that is the spelling these use.

  test "a range folds in both directions, not just toward the folded case":
    # ``simpleFold`` maps toward one case, so testing it against the range's
    # own endpoints answered only for a range written in that case: ``[a-z]``
    # matched ``Y`` while ``[A-Z]`` missed ``y``.
    check search("y", re("(?iI)[A-Z]")).found
    check search("Y", re("(?iI)[a-z]")).found
    check search("k", re("(?iI)[A-Z]")).found
    check search("K", re("(?iI)[a-z]")).found
    check search("y", re("(?iI)[0-9A-Z]")).found
    check search("y", re("(?iI)[\\x{41}-\\x{5A}]")).found
    # The unrestricted spelling has always held; it is here so a fix that
    # collapses the two arms cannot quietly change it.
    check search("y", re("(?i)[A-Z]")).found
    check search("Y", re("(?i)[a-z]")).found

  test "an ASCII subject does not reach its non-ASCII fold variants":
    check not search("k", re("(?iI)[\\x{212A}]")).found
    check not search("s", re("(?iI)[\\x{17F}]")).found
    check not search("k", re("(?iI)[\\x{2120}-\\x{2130}]")).found
    # Through a nested class and through a predicate atom, which fold on a
    # different path than a bare range does.
    check not search("k", re("(?iI)[[\\x{212A}]]")).found
    check not search("s", re("(?iI)[[\\x{17F}]]")).found
    check not search("k", re("(?iI)[[\\x{2120}-\\x{2130}]]")).found
    check not search("k", re("(?iI)[[:^ascii:]]")).found
    check not search("s", re("(?iI)[[:^ascii:]]")).found
    check not search("k", re("(?iI)[[^\\x{00}-\\x{7F}]]")).found
    # And the other direction: a non-ASCII subject reaches no ASCII member.
    check not search("\u212A", re("(?iI)[k]")).found
    check not search("å", re("(?iI)[Å]")).found

  test "plain (?i) still reaches them":
    check search("k", re("(?i)[\\x{212A}]")).found
    check search("s", re("(?i)[\\x{17F}]")).found
    check search("k", re("(?i)[\\x{2120}-\\x{2130}]")).found
    check search("k", re("(?i)[[\\x{212A}]]")).found
    check search("k", re("(?i)[[:^ascii:]]")).found
    check search("\u212A", re("(?i)[k]")).found
    check search("å", re("(?i)[Å]")).found

  test "the ASCII folds themselves keep working":
    check search("k", re("(?iI)[K]")).found
    check search("K", re("(?iI)[k]")).found
    check search("y", re("(?iI)[[A-Z]]")).found
    check search("k", re("(?iI)[[[:upper:]]]")).found
    check search("k", re("(?iI)[\\p{Lu}]")).found
    check search("a", re("(?iI)[\\p{Ll}]")).found
    check search("y", re("(?iI)Y")).found
    check not search("k", re("(?iI)[[:^word:]]")).found

  test "(?I) without (?i) folds nothing":
    check not search("y", re("(?I)[A-Z]")).found
    check not search("Y", re("(?I)[a-z]")).found
    check not search("k", re("(?I)[K]")).found

suite "an alternation passes over branches whose first byte cannot match":
  # Each alternative carries a first-byte hint, and the matcher skips a branch
  # whose hint excludes the byte in front of it.  The hint is a *superset* of
  # what the branch can start with, so a skip is only ever a branch that
  # provably could not have matched -- the invariant the whole thing rests on.
  # The generated differential above runs alternations with distinct hints
  # against a brute-force walk; the cases here are the ones a generator over
  # short subjects does not reach.

  proc altHints(pattern: string): int =
    ## How many hints the compiler stored for the pattern's first
    ## alternation, 0 when it stored none.
    proc find(n: Node): Node =
      if n == nil:
        return nil
      if n.kind == nkAlternation:
        return n
      for c in n.childNodes:
        let r = find(c)
        if r != nil:
          return r
      nil

    let a = find(re(pattern).ast)
    if a == nil: 0 else: a.altFirst.len

  test "a branch is only skipped when it could not have matched":
    # Every branch is reachable through the filter at the byte that starts it.
    let rx = re("(?:alpha|bravo|charlie|delta)")
    check search("xx alpha", rx).matchSpan == 3 .. 8
    check search("xx bravo", rx).matchSpan == 3 .. 8
    check search("xx charlie", rx).matchSpan == 3 .. 10
    check search("xx delta", rx).matchSpan == 3 .. 8
    # Order still decides: the first branch that matches wins, not the
    # longest or the last one the filter admitted.
    check search("abcd", re("(?:a|ab|abc)")).matchSpan == 0 .. 1
    check search("abcd", re("(?:abc|ab|a)")).matchSpan == 0 .. 3

  test "a zero-width branch survives the end of the subject":
    # At the end there is no byte to test.  A branch that must consume one
    # cannot match, but an empty branch still can -- and an empty branch
    # yields no byte hint, so the filter has to let it through.
    check search("", re("(?:abc|)")).matchSpan == 0 .. 0
    check search("z", re("z(?:abc|)")).matchSpan == 0 .. 1
    check search("z", re("z(?:abc|\\b)")).matchSpan == 0 .. 1
    check not search("z", re("z(?:abc|def)")).found

  test "a branch the analysis cannot read is always tried":
    # ``fcNone`` means "no hint", never "no match": a backreference leads a
    # branch the filter must not touch, and a leading lookahead or bare
    # anchor is read through to the byte that follows it.
    check search("ab", re("(?:(?=a)ab|zz)")).matchSpan == 0 .. 2
    check search("aa", re("(a)(?:\\1|zz)")).matchSpan == 0 .. 2
    check search("ab", re("(?:^ab|zz)")).matchSpan == 0 .. 2

  test "an (?i) switched on at match time skips nothing it should not":
    # Hints are computed as if ``(?i)`` were on, so they stay a superset when
    # the pattern turns it on partway through -- which no walk of the tree at
    # compile time sees at the alternation's own position.
    check search("abc", re("(?:(?i)ABC|zz)")).matchSpan == 0 .. 3
    check search("ABC", re("(?:(?i)abc|zz)")).matchSpan == 0 .. 3
    check search("ss", re("(?:(?i)\xC3\x9F|zz)")).matchSpan == 0 .. 2
    check search("\xC3\x9F", re("(?:(?i)ss|zz)")).matchSpan == 0 .. 2

  test "a malformed byte reaches the branch that admits it":
    # A stray continuation byte is a character of its own, and the hint for a
    # negated or non-ASCII branch has to keep every byte above 0x7F in.
    check search("\x80", re("(?:[^a]|zz)")).matchSpan == 0 .. 1
    check search("\x80", re("(?:\\W|zz)")).matchSpan == 0 .. 1
    check search("\xC3\xA9", re("(?:\xC3\xA9|zz)")).matchSpan == 0 .. 2
    check search("\xF5\x80\x80\x80", re("(?:.|zz)")).matchSpan == 0 .. 1

  test "hints are stored only when they can tell branches apart":
    # Branches that all carry the same hint can never be told apart: whatever
    # byte is in front, either all of them survive the test or none does.
    # Storing hints there would buy a lookup per branch per visit and nothing
    # else, so the compiler leaves them off -- and the matcher then runs the
    # path it ran before any of this existed.
    check altHints("(?:foo|fob|foc)") == 0
    check altHints("(?:a|a)") == 0
    check altHints("(?:\\w|\\w)") == 0
    check altHints("(?:foo|bar|baz)") == 3
    check altHints("(?:a|\\d)") == 2
    # A branch with no hint differs from one with a hint, so the pair is
    # still worth filtering: the hinted branch can be skipped, and the
    # unhinted one is still tried where only it can match.
    check altHints("(?:a|(?=x))") == 2
    check search("x", re("(?:a|(?=x))")).matchSpan == 0 .. 0
    # A leading lookahead is read through, so both branches here carry a hint
    # taken from the byte after it.
    check altHints("(?:a|(?=x)y)") == 2

  test "an alternation every branch of which is skipped fails at once":
    check not search("zzzz", re("(?:aaa|bbb|ccc)")).found
    check not search("zzzz", re("z(?:aaa|bbb|ccc)")).found
    # ...and does not disturb what follows it on the way back out.
    check search("zzzz", re("z(?:aaa|bbb|ccc)|zz")).matchSpan == 0 .. 2

  test "a branch passed over under a narrow end stays passed over on the way back":
    # ``(?~|b)`` narrows the subject end to the byte before ``b``.  At the
    # narrow end there is no byte in front of the matcher, so the ``b`` branch
    # cannot be admitted.  When the continuation widens the end with ``(?~|)``
    # and then fails, backtracking past the widening narrows the end again, so
    # the branch is still out: the end the hint decision was made under is the
    # end backtracking sees.  Oniguruma's answers; the match is at 1.
    check not search("b", re("\\A(?~|b)(?:|b)(?~|)\\z")).found
    check search("b", re("(?~|b)(?:|b)(?~|)\\z")).matchSpan == 1 .. 1
    # The passed-over branch need not be the one right after the first.
    check search("b", re("(?~|b)(?:|b|b)(?~|)\\z")).matchSpan == 1 .. 1
    # ``(?~)`` is not a clear: the limit stays narrow and the branch out.
    check search("b", re("(?~|b)(?:|b)(?~)\\z")).matchSpan == 1 .. 1

  proc maskedAlternations(n: Node, acc: var seq[Node]) =
    if n == nil:
      return
    if n.kind == nkAlternation and n.altMask != nil:
      acc.add n
    for c in n.childNodes:
      maskedAlternations(c, acc)

  proc lit(c: char): string =
    ## ``c`` as a literal: punctuation escaped.
    if c in {'a' .. 'z', 'A' .. 'Z', '0' .. '9'}:
      $c
    else:
      "\\" & c

  proc wideAlt(n: int, branch: proc(i: int): string): string =
    var parts: seq[string]
    for i in 0 ..< n:
      parts.add branch(i)
    "(?:" & parts.join("|") & ")"

  let MaskPatterns = [
    # One word, two, three; the last word part full.  Under ``(?i)``, since a
    # case-sensitive literal alternation takes a trie and no mask.
    "(?i)" &
      wideAlt(
        8,
        proc(i: int): string =
          $char(ord('a') + i) & "x",
      ),
    "(?i)" &
      wideAlt(
        70,
        proc(i: int): string =
          lit(char(ord('!') + i)) & "y",
      ),
    "(?i)" &
      wideAlt(
        130,
        proc(i: int): string =
          lit(char(ord('!') + i mod 90)) & $i,
      ),
    "(?i)" &
      wideAlt(
        128,
        proc(i: int): string =
          lit(char(ord('!') + i mod 90)) & $i,
      ),
    # Branches with no byte hint (zero-width, anchors, a look-ahead, a
    # backreference) sit among hinted ones, in both words.
    wideAlt(
      72,
      proc(i: int): string =
        case i mod 9
        of 0:
          ""
        of 1:
          "\\b"
        of 2:
          "(?=q)"
        of 3:
          "$"
        else:
          $char(ord('a') + i mod 26) & "[0-9]",
    ),
    # Sets, classes, (?i) and bytes past ASCII.
    "(?i)" &
      wideAlt(
        66,
        proc(i: int): string =
          case i mod 4
          of 0:
            "[a-f]" & $i
          of 1:
            "\\d" & $i
          of 2:
            "é" & $i
          else:
            $char(ord('k') + i mod 10) & "z",
      ),
  ]

  test "the branch mask admits what the hints admit, at every byte and start":
    # ``altMask`` is ``altFirst`` turned around, so the next branch it names
    # must be the one the hints name one by one -- at the subject's end too,
    # and from every start, across word boundaries.
    for pattern in MaskPatterns:
      var alts: seq[Node]
      maskedAlternations(re(pattern).ast, alts)
      check alts.len > 0
      # An empty subject, so the second-byte rows are never read.
      let ctx = newMatchContext()
      for a in alts:
        check a.altFirst.len == a.alternatives.len
        let mask = a.altMask
        for row in 0 .. 256:
          let hasByte = row < 256
          let b = uint8(row and 0xFF)
          for start in 0 .. a.alternatives.len + 1:
            let got = nextAltBranch(ctx, a, start, b, hasByte)
            a.altMask = nil
            let want = nextAltBranch(ctx, a, start, b, hasByte)
            a.altMask = mask
            if got != want:
              checkpoint pattern & " row " & $row & " start " & $start
            check got == want

  test "the second-byte rows pass over no branch a match needs":
    # Each pattern against the same pattern with every hint and mask
    # stripped ([hintless]), over subjects that put every branch's first
    # byte before every interesting second byte: ASCII, a fold's lead (ſ, K,
    # ß, ﬀ), a continuation byte, a stray lead, the subject's end.
    let branchSets = [
      @["ab", "ac", "ad", "ae", "af", "ag", "ah", "a"],
      @["sa", "ss", "st", "sk", "ka", "kk", "s", "k", "fi", "ff"],
      @["1\\d", "1[0-3]", "2\\d\\d", "2[4-9]", "1x", "2", "1", "3."],
      @[
        "a(?=b)", "a\\b", "a$", "ab?c", "a?b", "(?:ab){2}", "a|ad", "aé", "aß", "a\\d"
      ],
      @["(?m:a.)", "(?-i:aB)", "(?i:aC)", "a\\s", "a\\R", "a\\X", "a[^a]", "a."],
      @["ш1", "Шx", "шш", "жa", "ж", "a1", "a2", "a3"],
    ]
    let seconds = [
      "", "a", "b", "B", "s", "S", "k", "K", "1", "0", "9", "\n", "\r\n", " ", "x",
      "ſ", "K", "ß", "ﬀ", "ﬁ", "é", "ш", "Ш", "\x80", "\xC3", "\xF0",
    ]
    proc stripped(n: Node) =
      if n == nil:
        return
      if n.kind == nkAlternation:
        n.altFirst = @[]
        n.altMask = nil
        n.altTrie = nil
      for c in n.childNodes:
        stripped(c)

    proc hintless(pattern: string): Regex =
      result = re(pattern)
      stripped(result.ast)

    var checked = 0
    var withSecond = 0
    for set in branchSets:
      for prefix in ["", "(?i)", "(?iI)", "(?m)"]:
        let pattern = prefix & "(?:" & set.join("|") & ")"
        let rx = re(pattern)
        var alts: seq[Node]
        maskedAlternations(rx.ast, alts)
        # None where a trie answers instead (case-sensitive literals).
        check alts.len <= 1
        for a in alts:
          if a.altMask.second.len != 0:
            inc withSecond
        let plain = hintless(pattern)
        var firsts: seq[string]
        for c in 0 .. 127:
          firsts.add $char(c)
        for f in ["ſ", "K", "ß", "ﬀ", "é", "ш", "Ш", "ж", "\xC5", "\xE2"]:
          firsts.add f
        for f in firsts:
          for sec in seconds:
            for tail in ["", "c", "b", "d"]:
              let subject = "-" & f & sec & tail
              let got = search(subject, rx)
              let want = search(subject, plain)
              if got.found != want.found or got.found and got.matchSpan != want.matchSpan:
                checkpoint pattern & " on " & subject.escape
              check got.found == want.found
              if got.found and want.found:
                check got.matchSpan == want.matchSpan
              inc checked
    check checked > 0
    # Most of them read the second byte: the test checks the rows themselves.
    check withSecond >= 16

  test "a short alternation takes no mask":
    var alts: seq[Node]
    maskedAlternations(re("(?i)(?:ab|cd|ef|gh|ij|kl|mn)").ast, alts)
    check alts.len == 0
    maskedAlternations(re("(?i)(?:ab|cd|ef|gh|ij|kl|mn|op)").ast, alts)
    check alts.len == 1

  test "a literal alternation with a trie takes no mask":
    var alts: seq[Node]
    maskedAlternations(re("(?:ab|cd|ef|gh|ij|kl|mn|op)").ast, alts)
    check alts.len == 0

  test "a masked alternation keeps its order and finds branches past the first word":
    let rx = re(MaskPatterns[2])
    # Branch 120 (``?120``) matches here and no earlier branch does: the one
    # sharing its first byte, 30, spells ``?30``.
    let pick = $char(ord('!') + 120 mod 90) & "120"
    check search("--" & pick, rx).matchSpan == 2 .. 2 + pick.len
    # Order decides between two branches the mask both admits and both match
    # here: 9 (``*9``) and 99 (``*99``), one in each word.
    let lead = $char(ord('!') + 9)
    check search(lead & "99", rx).matchSpan == 0 .. 2
    # A zero-width branch matches at the end, where no hinted branch can.
    check search("", re(MaskPatterns[4])).matchSpan == 0 .. 0
    check search("zz", re(MaskPatterns[4])).matchSpan == 0 .. 0

suite "a look-behind branch the subject does not end with is passed over":
  # A look-behind branch has to end where the look-behind stands.  One whose
  # last consuming item is a string or a literal compared case-sensitively
  # ends with that item's bytes (``LookAlt.tail``), so where the subject
  # before the position does not, the matcher passes the branch over without
  # running it from any start.  The tail is only a necessary condition: the
  # cases below answer what the branch run from its starts answers, and the
  # last test runs the same patterns with every tail cleared.

  proc firstLookBehind(n: Node): Node =
    ## The first look-behind under ``n`` whose body is an alternation.
    if n == nil:
      return nil
    if n.kind == nkLookaround and n.lookKind in {lkBehind, lkNegBehind} and
        n.lookAlts.len > 0:
      return n
    for c in n.childNodes:
      let r = firstLookBehind(c)
      if r != nil:
        return r
    nil

  proc tails(pattern: string): seq[string] =
    let n = firstLookBehind(re(pattern).ast)
    if n != nil:
      for a in n.lookAlts:
        result.add a.tail

  proc clearTails(n: Node) =
    if n == nil:
      return
    if n.kind == nkLookaround:
      for a in n.lookAlts.mitems:
        a.tail = ""
    for c in n.childNodes:
      clearTails(c)

  test "the tail is the last string or literal a branch consumes":
    check tails(r"(?<!\Wfor|^for)\(") == @["for", "for"]
    # Zero-width items may follow it: they leave the end where it was.
    check tails(r"(?<=ab\b|c$|e(?<=e)|f(?i))x") == @["ab", "c", "e", "f"]
    # Groups that consume what their body consumes are looked through.
    check tails(r"(?<=(ab)|(?:c)|(?>d)|(?<n>e)|(?-i:g))x") == @[
      "ab", "c", "d", "e", "g"
    ]
    # Its bytes are the ones the literal is compared by.
    check tails("(?<=\xC3\xA9|\\x{e9}|\\n)x") == @["\xC3\xA9", "\xC3\xA9", "\n"]

  test "a branch that does not end in a case-sensitive string names none":
    check tails(r"(?<=ab*|a+|\w|[ab])x") == @["", "", "", ""]
    check tails(r"(?<=(?i:ab)|(?i:a)b|x)y") == @["", "b", "x"]
    check tails(r"(?i:(?<=ab|x))y") == @["", ""]
    check tails(r"(?i)(?<=ab|x)y") == @["", ""]

  test "a zero-width item after the tail still reads the subject":
    check search("ab c", re(r"(?<=ab\b|x) ")).matchSpan == 2 .. 3
    check not search("abc", re(r"(?<=ab\b|x)c")).found
    check search("ab\n", re(r"(?<=ab$|x)\n")).matchSpan == 2 .. 3
    check search("abc", re(r"(?<=ab(?<=b)|x)c")).matchSpan == 2 .. 3
    check not search("abc", re(r"(?<=ab(?<=a)|x)c")).found

  test "negative and divided positive look-behinds pass over the same branches":
    # The shapes of the C++ keyword list and of ``(?<=\Wfor \(|...)``.
    let neg = re(r"(?<!\Wfor|^for)\(")
    check not search("for(", neg).found
    check not search(" for(", neg).found
    check search("xfor(", neg).matchSpan == 4 .. 5
    check search("(", neg).matchSpan == 0 .. 1
    let pos = re(r"(?<=\Wfor \(|^for \(|\Wfor\(|^for\()x")
    check search("for (x", pos).matchSpan == 5 .. 6
    check search(" for(x", pos).matchSpan == 5 .. 6
    check not search("xfor(x", pos).found
    check not search("fo(x", pos).found
    # A divided look-behind retries its later branches once the continuation
    # fails, past one passed over: ``\2`` needs the third branch's group.
    check search("aba", re(r"(?<=(b)|x|(a)b)\2")).matchSpan == 2 .. 3

  test "the tail is compared as the literal is, byte for byte":
    # An overlong form of the tail's character is not the tail, and the
    # literal takes no overlong form either.
    check not search("\xC0\xAFx", re(r"(?<=/|q)x")).found
    check search("/x", re(r"(?<=/|q)x")).matchSpan == 1 .. 2
    check search("\xC3\xA9x", re("(?<=\xC3\xA9|q)x")).matchSpan == 2 .. 3
    # Fewer bytes before the position than the tail holds.
    check not search("bx", re(r"(?<=abc|q)x")).found

  test "the tails count only under the flags they were read under":
    # As the bounds do (``boundsUsable``): under other flags in force, ``ab``
    # might end with ``AB``, so every branch is run.  Wrong tails stand in
    # for the case here, believed while the flags agree.
    let rx = re(r"(?<=ab|x)c")
    let lb = firstLookBehind(rx.ast)
    check search("abc", rx).matchSpan == 2 .. 3
    for a in lb.lookAlts.mitems:
      a.tail = "zz"
    check not search("abc", rx).found
    lb.lookBoundsFlags = {rfIgnoreCase}
    check search("abc", rx).matchSpan == 2 .. 3

  test "clearing the tails changes no answer":
    const patterns = [
      r"(?<!\Wfor|^for)\(", r"(?<=\Wfor \(|^for \(|\Wfor\(|^for\()",
      r"(?<=^\n|[^\\]\n)(?=$)", r"(?<=ab\b|c$|e(?<=e))\w", r"(?<=(ab)|(?<n>cd)|x)y",
      "(?<!ab|\\d|\xC3\xA9).", "(?<=a|bc|d\xC3\xA9f)(?<!x|yz).", r"(?<=/|q)x",
      r"(?:(?<=ab|b)c)+", r"(?<=ab|x)c|AB(?i:\g<0>)", r"(?<=(?i:ab)|(?i:a)b|x)y",
      r"(?<=(b)|x|(a)b)\2",
    ]
    const subjects = [
      "", "x", "abc", "for(", " for (x", "xfor(", "a\nb\n", "ab cd", "cdy",
      "d\xC3\xA9f.", "\xC0\xAFx", "bcbc", "ABc", "abcabcx", "\xC3\xA9\xC3\xA9x", "abab",
      "aba", "Aby", "ABy", "e1",
    ]
    for p in patterns:
      let withTails = re(p)
      let without = re(p)
      clearTails(without.ast)
      for s in subjects:
        for start in 0 .. s.len:
          let a = search(s, withTails, start)
          let b = search(s, without, start)
          check a.found == b.found
          check a.boundaries == b.boundaries

suite "a positive lookaround's captures are rolled back like any other":
  # A positive lookaround keeps what its (zero-width) body captured.  Those
  # captures are written inside a nested machine, which releases its own
  # ``chUndoCapture`` entries on the way out, so unless the lookaround leaves
  # a rollback of its own nothing ever takes them back: a repetition that
  # backtracks past the lookaround reports a group the winning path never set,
  # and a later ``(?(1)...)`` or backreference reads it.  Every case below is
  # checked against PCRE2 and Python, which both leave the group unset.
  test "a repetition backtracking past a lookahead unsets what it captured":
    # ``(?:aa)*`` reaches pos 4, the lookahead takes its ``(x)`` branch there,
    # then ``aax`` fails; the repetition drops to one rep and the continuation
    # succeeds through the capture-free ``a`` branch.
    let m = search("aaaax", re("(?:aa)*(?=(x)|a)aax"))
    check m.matchSpan == 0 .. 5
    check m.boundaries[1].a == -1
    # Same shape with a body the compiler treats as a single-way leaf, which
    # backtracks through ``chSimpleRepeat`` instead.
    let s = search("aaaax", re("a*(?=(x)|a)aax"))
    check s.matchSpan == 0 .. 5
    check s.boundaries[1].a == -1
    # ...and lazily, which re-enters from the other side.
    let l = search("aaxxaay", re("^(?:..)*?(?=(x)|a)aay"))
    check l.matchSpan == 0 .. 7
    check l.boundaries[1].a == -1

  test "a leaked lookahead capture would flip a conditional":
    # Not cosmetic: with group 1 left set, ``(?(1)...)`` takes the ``b``
    # branch on the retry and the whole match is lost.  A backreference reads
    # it the same way.
    check search("aaaax", re("^(?:aa)*(?(1)b|(?=(x)|a))aax")).matchSpan == 0 .. 5
    check search("aaaax", re("^a*(?(1)b|(?=(x)|a))aax")).matchSpan == 0 .. 5

  test "the same holds for every lookbehind shape that keeps captures":
    # Fixed-length, non-leaf body.
    let f = search("aaxxaay", re("^(?:..)*(?(1)q|(?<=(xx)))aay"))
    check f.matchSpan == 0 .. 7
    check f.boundaries[1] == 2 .. 4
    # Alternation of one length: commits like any other body.
    let a = search("aaxxaay", re("^(?:..)*(?(1)q|(?<=(x)|a))aay"))
    check a.matchSpan == 0 .. 7
    check a.boundaries[1] == 3 .. 4
    # Divided, fixed-length branch: kept on the ``chLookbehindAlt`` entry,
    # which the retry replays.
    let d = search("aaxxaay", re("^(?:..)*(?(1)q|(?<=(x)|xab))aay"))
    check d.matchSpan == 0 .. 7
    check d.boundaries[1] == 3 .. 4
    # Divided, variable branch: the same entry, kept the same way.
    let v = search("aaaxaay", re("^(?:..)*(?(1)q|(?<=(a+x)|a))aay"))
    check v.matchSpan == 0 .. 7
    check v.boundaries[1] == 2 .. 4
    # A lookbehind that never matches leaves nothing behind either.
    check not search("aaxxaay", re("^(?:..)*(?(1)q|(?<=(a)))aay")).found

  test "a retried lookbehind alternative drops the previous one's captures":
    # The ``xy`` branch makes the lengths differ, so Oniguruma divides the
    # look-behind and retries its branches.  The first matches and its
    # ``(a)`` is kept, the continuation fails on the branch ``(?(2)...)``
    # chose for it, and the entry is re-entered for the second.  Group 1
    # belongs to the branch that was abandoned, so nothing downstream may
    # still read it -- left set, it flips a ``(?(1)...)`` the same way a
    # leaked lookahead capture does.
    let r = search("ax", re(r"^.(?<=(a)|(\w)|xy)(?(2)x|q)"))
    check r.matchSpan == 0 .. 2
    check r.boundaries[1].a == -1
    check r.boundaries[2] == 0 .. 1
    # Neither of these needs the retry -- the first branch's capture answers
    # the condition in the first, the first branch simply fails in the second.
    let f = search("ax", re(r"^.(?<=(a)|(\w)|xy)(?(1)x|q)"))
    check f.matchSpan == 0 .. 2
    check f.boundaries[1] == 0 .. 1
    check f.boundaries[2].a == -1
    let s = search("ax", re(r"^.(?<=(q)|(\w)|xy)(?(2)x|q)"))
    check s.matchSpan == 0 .. 2
    check s.boundaries[1].a == -1
    check s.boundaries[2] == 0 .. 1
    # Branches of one length are not divided, so nothing is retried, as in
    # Oniguruma and PCRE2.
    check not search("ax", re(r"^.(?<=(a)|(\w))(?(2)x|q)")).found

  test "a negative lookaround condition keeps its captures undoable":
    # ``(?(?!(x))...)`` deliberately preserves what the body captured when the
    # assertion fails, which needs the same rollback as the positive forms.
    check search("xaay", re("^(?:.)*?(?(1)q|(?(?!(x))a|a))ay")).matchSpan == 0 .. 4
    check search("xaay", re("^(?:.)*?(?(1)q|(?!(x))a)ay")).matchSpan == 0 .. 4

  test "a pure lookaround body still costs no rollback":
    # Nothing to undo, so the snapshot is dropped as before; these only pin
    # that the gate did not change what they answer.
    check search("aaaax", re("(?:aa)*(?=x|a)aax")).matchSpan == 0 .. 5
    check search("aaxxaay", re("^(?:..)*(?<=x|a)aay")).matchSpan == 0 .. 7
    check not search("aaaax", re("(?:aa)*(?=z)aax")).found

  test "a retained snapshot is a whole capture vector, not one span":
    # ``capSaves`` is a flat ``Span`` region, so keeping a snapshot alive has
    # to retain ``captures.len`` entries.  Retaining one let the next push
    # overwrite the rest, and the later rollback read a shifted vector: the
    # groups below came back holding another attempt's spans.
    let a = search("aaaax", re("^(?:aa)*(?=(x)|a)(?:(q)b)*aax"))
    check a.matchSpan == 0 .. 5
    check a.boundaries[1] == UnsetSpan
    check a.boundaries[2] == UnsetSpan # ``(q)`` cannot match; "aaaax" has no q
    # Same arithmetic on a divided look-behind's variable branch.
    let b = search("qzzaxz", re("^.*(?<=(a+x)|q)(?:(r)b)*zz"))
    check b.matchSpan == 0 .. 3
    check b.boundaries[1] == UnsetSpan # the ``q`` alternative is the one that ran
    check b.boundaries[2] == UnsetSpan

  test "a consuming condition's captures are undoable too":
    # The general ``(?(...)...)`` branch kept what its condition captured but
    # left it with no rollback entry, so a scalar-only rollback upstream --
    # here a pure-bodied repetition -- could not take it back.
    check search("abab", re("^(?:.)*(?(?=(a))a|b)(a)(?(1)a|b)")).matchSpan == 0 .. 4
    let a = search("aaaax", re("^(?:(?:a))*(?(?=(x)|a)|q)(a).{1,2}"))
    check a.matchSpan == 0 .. 5
    check a.boundaries[1] == UnsetSpan
    let b = search("aabbaab", re("^a{0,3}b?{1,2}(?(?=(a))a|b)(b)"))
    check b.matchSpan == 0 .. 4
    check b.boundaries[1] == UnsetSpan

  test "a pure condition body still costs no rollback":
    # The same gate ``keepLookCaptures`` has, on the condition that consumes:
    # a body that writes nothing needs no entry, only its slot back.  These
    # pin that adding the gate did not change what they answer.
    let a = search("aabbaab", re("^a{0,3}b?{1,2}(?(?=a)a|b)(b)"))
    check a.matchSpan == 0 .. 4
    check a.boundaries[1] == 3 .. 4
    # Under a pure-bodied repetition, so the rollback upstream is scalar-only
    # -- the shape that made the unguarded path necessary in the first place.
    let b = search("aaaax", re("^(?:(?:a))*(?(?=x|a)|q)(a).{1,2}"))
    check b.matchSpan == 0 .. 5
    check b.boundaries[1] == 3 .. 4
    # A consuming condition, which advances ``pos`` past itself either way.
    let c = search("aaab", re("^(?:a)*(?(a)a|q)(b)"))
    check c.matchSpan == 0 .. 4
    check c.boundaries[1] == 3 .. 4

  test "a kept body's rollback reaches every group it wrote":
    # Whether the entry carries the whole capture vector or just the groups
    # the body changed is a size decision, and a wide vector takes the second
    # path.  Both have to put back exactly what the body overwrote: these are
    # the two tests above with enough spare groups to cross that line.
    let a = search("aaaax", re("^(?:aa)*(?=(x)|a)(?:(q)b)*(?:(y))?(?:(z))?(?:(w))?aax"))
    check a.matchSpan == 0 .. 5
    for i in 1 .. 5:
      check a.boundaries[i] == UnsetSpan
    let b = search("qzzaxz", re("^.*(?<=(a+x)|q)(?:(r)b)*(?:(y))?(?:(z))?(?:(w))?zz"))
    check b.matchSpan == 0 .. 3
    for i in 1 .. 5:
      check b.boundaries[i] == UnsetSpan

suite "a repeat's body belongs to that repeat alone":
  # ``Regex.emptyStatus`` keys a repeat's empty-check set by its body, and
  # greedy, lazy and possessive repeats all read it there, so two repeats
  # over one body would merge their sets.  Each pattern runs a rewrite that
  # moves a body or a branch: the nested-repeat reduction (all three
  # shapes), the inverted-range rewrite, the string-repeat expansion, and the
  # look-behind division.
  test "no two repeats share a body":
    for pattern in [
      "(?:(?:a|())*)*\\1", "(?:(?:a|()){2}){3}\\1", "(?:(?:a|())+)??\\1",
      "(?:a|()){4,2}\\1", "(?:ab){3}(a|())*\\1", "(?<=a|bc)(?:x|())*\\1",
      "(?<=(?:a|())*b|cd)\\1", "(?:(?:a|())+){2,}\\1",
    ]:
      let r = re(pattern)
      var owned = newSeq[bool](r.nodes.len)
      for node in r.nodes:
        if node != nil and node.kind == nkQuantifier:
          let body = node.quantBody.id.int
          check not owned[body]
          owned[body] = true

suite "a zero-width repetition retries from its own choice point":
  # ``(b{0,2})+`` matches empty, and an iteration that consumes nothing ends
  # the repetition.  When the continuation then fails, backtracking goes on
  # in the body from where that iteration began, not from where the
  # continuation failed.  Oniguruma 6.9.10 agrees with every expectation.
  test "the continuation's position does not carry into the next attempt":
    let a = search("aax", re("(b{0,2})+.x"))
    check a.matchSpan == 1 .. 3
    check a.boundaries[1] == 1 .. 1
    let b = search("xaaxbax", re("(b{0,2})+[^bq]x"))
    check b.matchSpan == 2 .. 4
    check b.boundaries[1] == 2 .. 2
    # A literal continuation took a different path and was always right; it
    # is here so the two stay in step.
    check search("aax", re("(b{0,2})+ax")).matchSpan == 1 .. 3

  test "an exhausted zero-width repetition leaves no captures behind":
    # Every iteration is rolled back when the repetition gives up, so a pure
    # repetition upstream -- which restores scalars only -- cannot inherit
    # what they captured.
    check not search("aay", re("^(?:.)*(b{0,2})+x")).found
    let m = search("aax", re("^(?:.)*?(b{0,2})+x"))
    check m.matchSpan == 0 .. 3
    check m.boundaries[1] == 2 .. 2

suite "a name reference resolves to every group that declares it":
  # A name may be declared more than once, so ``\k<name>``, ``\g<name>`` and
  # ``(?(<name>)...)`` each resolve to a run of groups rather than to one.
  # Every expectation here was read off Oniguruma 6.9.10
  # (ONIG_SYNTAX_ONIGURUMA, UTF-8, onig_search), except where noted.

  test "a named backreference tries each group of that name":
    # The first alternative declares ``w``, the second declares it again; the
    # backreference has to reach whichever one actually captured.
    let pat = "(?:(?<w>[a-z]+)|(?<w>[0-9]+))\\s+\\k<w>"
    check search("abc abc", re(pat)).matchSpan == 0 .. 7
    check search("12 12", re(pat)).matchSpan == 0 .. 5
    check not search("12 ab", re(pat)).found

  test "a named backreference over one group still matches that group":
    check search("aa", re("(?<w>a)\\k<w>")).matchSpan == 0 .. 2
    check not search("ab", re("(?<w>a)\\k<w>")).found

  test "a name no group captured fails rather than matching empty":
    # ``w`` is declared, so the reference is not an error; nothing captured
    # into it, so it matches nothing.
    check not search("x", re("(?:(?<w>a))?\\k<w>")).found

  test "a named condition holds when any group of that name captured":
    let pat = "(?:(?<a>x)|(?<a>y))(?(<a>)z|q)"
    check search("xz", re(pat)).matchSpan == 0 .. 2
    check search("yz", re(pat)).matchSpan == 0 .. 2

  test "a named condition fails over when no group of that name captured":
    check search("e", re("(?<a>q)?(?(<a>)w|e)")).matchSpan == 0 .. 1
    check search("qw", re("(?<a>q)?(?(<a>)w|e)")).matchSpan == 0 .. 2

  test "a named subexpression call enters the first group of that name":
    # Oniguruma rejects a call to a name declared twice outright ("multiplex
    # definition name <p> call"); reni calls the first declaration, which is
    # what these pin -- change them with the behaviour, not around it.
    check search("aba", re("(?<p>a)(?<p>b)\\g<p>")).matchSpan == 0 .. 3
    check not search("abb", re("(?<p>a)(?<p>b)\\g<p>")).found
    # The single-declaration form is the one Oniguruma also answers.
    check search("aa", re("(?<p>a)\\g<p>")).matchSpan == 0 .. 2

  test "a numeric reference resolves by index, not through the name table":
    # A pattern with named groups may not use a numbered reference at all
    # (Oniguruma: "numbered backref/call is not allowed"), so the numeric
    # forms are checked on their own pattern.  Nothing about them should
    # reach the name table.
    check search("aa", re("(a)\\1")).matchSpan == 0 .. 2
    check search("aa", re("(a)\\g<1>")).matchSpan == 0 .. 2
    expect RegexError:
      discard re("(?<p>a)\\1")

  test "two patterns with the same name do not share a resolution":
    # Each ``Regex`` carries its own name table, so compiling a second
    # pattern cannot move the first one's answer.
    let first = re("(?<n>a)\\k<n>")
    let second = re("(?:(?<n>b)|(?<n>c))\\k<n>")
    check search("aa", first).matchSpan == 0 .. 2
    check search("cc", second).matchSpan == 0 .. 2
    check search("aa", first).matchSpan == 0 .. 2

suite "the leading-leaf prefilter refuses only what no match can start with":
  # The scan tests the pattern's leading leaf at a candidate position and
  # skips the position outright when it fails.  These pin what may be read as
  # "leading" -- the shapes where a leaf looks required but is not are the
  # ones a wrong prefilter answers "no match" on.

  proc leadLeafOf(pattern: string, flags: RegexFlags = {}): bool =
    re(pattern, flags).leadLeaf != nil

  test "a leading repeat that may run zero times requires nothing":
    # ``\s`` refuses ``a``, so a prefilter that looked through the ``*``
    # would skip the only position this matches at.
    check not leadLeafOf("\\s*abc")
    check not leadLeafOf("\\d*x")
    check not leadLeafOf("[^q]{0,3}q")
    check search("abc", re("\\s*abc")).matchSpan == 0 .. 3
    check search("x", re("\\d*x")).matchSpan == 0 .. 1
    check search("q", re("[^q]{0,3}q")).matchSpan == 0 .. 1
    # ``{2,0}`` swaps to ``{0,2}``, so the body may not appear and the leaf
    # behind it is what the first character must match.  The bodies here are
    # non-ASCII or a class, which the walker would otherwise admit as the
    # leading leaf; an ASCII body would be refused by the exact-ASCII rule
    # for the wrong reason and hide the guard.
    check not leadLeafOf("漢{2,0}字")
    check not leadLeafOf("\\d{2,0}x")
    check not leadLeafOf("[^a]{2,0}")
    check search("字", re("漢{2,0}字")).matchSpan == 0 .. 3
    check search("x", re("\\d{2,0}x")).matchSpan == 0 .. 1
    check search("b", re("[^a]{2,0}")).matchSpan == 0 .. 1
    # The literal scan must not reach past an optional body either: a byte
    # scan would visit positions the character walk (and Oniguruma) does not.
    check not re("x{2,0}y").literalScan
    # ``é{2,0}`` is ``é{0,2}``, so the ``\Z`` window must reach back two é
    # widths; a maximum read off ``quantMax`` would start the scan at the end
    # and lose the match at the front.
    check search("é", re("é{2,0}\\Z")).matchSpan == 0 .. 2
    check search("aé", re("é{2,0}\\Z")).matchSpan == 1 .. 3
    check search("éé", re("é{2,0}\\Z")).matchSpan == 0 .. 4

  test "a leading repeat that must run once still admits the leaf":
    check leadLeafOf("\\s+abc")
    check search("  abc", re("\\s+abc")).matchSpan == 0 .. 5
    check not search("abc", re("\\s+abc")).found

  test "a folded leading literal is not refused by one variant":
    # ``ß`` matches ``ss`` under ``(?i)`` through a multi-character fold, so
    # the plain compare the prefilter would make is not the whole answer.
    check search("ss", re("(?i)ß")).matchSpan == 0 .. 2
    check search("K", re("(?i)k")).matchSpan == 0 .. 1
    # The guard has to catch the flag spelled as an argument too, not only an
    # inline ``(?i)``, which the parser wraps in a flag group the walker
    # cannot see through.  ``[ß]`` also matches plain ``ß``, so one variant
    # is never the whole answer.
    check not leadLeafOf("ß", {rfIgnoreCase})
    check not leadLeafOf("[ß]", {rfIgnoreCase})
    check search("ss", re("ß", {rfIgnoreCase})).matchSpan == 0 .. 2
    check search("ß", re("[ß]", {rfIgnoreCase})).matchSpan == 0 .. 2
    check search("ss", re("[ß]", {rfIgnoreCase})).matchSpan == 0 .. 2

  test "a prefiltered scan still finds a match further along":
    # Every skipped position here is one the first-byte hint admits: the
    # kana and the kanji share a lead byte.
    check search("かな漢字です", re("\\p{Han}+")).matchSpan == 6 .. 12
    check search("   x  ", re("[^ \\n]+")).matchSpan == 3 .. 4

  test "a non-ASCII leading literal is refused by the prefilter itself":
    # A single non-ASCII rune stays an ``nkLiteral`` (a longer run parses as
    # ``nkString`` and gets no prefilter), so this is the shape that reaches
    # the literal arm.  ``え`` shares its lead byte with ``あ``: the
    # first-byte hint admits position 0 and only the leaf test skips it.
    check leadLeafOf("あ")
    check search("えあ", re("あ")).matchSpan == 3 .. 6

  test "a zero-width prefix still admits the leaf behind it":
    # ``^``, ``\b``, a lookaround and an atomic group consume nothing, so the
    # first consumed character is the one the prefilter must test.
    check search("x\n漢字", re("^\\p{Han}+")).matchSpan == 2 .. 8
    check search("  abc", re("\\b\\S+")).matchSpan == 2 .. 5
    check search(" 漢字", re("(?<!\\w)\\p{Han}+")).matchSpan == 1 .. 7
    check search("a漢字", re("(?>\\p{Han}+)")).matchSpan == 1 .. 7

  test "the prefilter turning itself off does not change the answers":
    # A leaf that accepts nearly every position saves nothing, and the scan
    # stops testing it after a trial run.  The answers either side of that
    # switch must be the same, so this crosses it: the trial is 32 positions
    # and these subjects hold many times that.
    var words: seq[string]
    for i in 0 ..< 60:
      words.add "alpha beta gamma delta"
    let subject = words.join(" ")
    # Without the sole-run scan, which reads ASCII runs without the search
    # and so never reaches the prefilter.
    var word = re("\\w+")
    word.setSoleScan(nil)
    var nonSpace = re("[^ \\n]+")
    nonSpace.setSoleScan(nil)
    var wordRuns = 0
    for m in findAll(subject, word):
      inc wordRuns
    check wordRuns == 240
    var nonSpaceRuns = 0
    for m in findAll(subject, nonSpace):
      inc nonSpaceRuns
    check nonSpaceRuns == 240

  test "an off prefilter is retried later in the subject":
    # The first matches accept the leaf at every candidate; the long kana
    # tail refuses every one.  A verdict kept for the life of the context
    # must not change the answers, and the trial must come back for the tail.
    let subject = "12 ".repeat(40) & "か".repeat(300_000)
    # Without the sole-run scan, which would read the ASCII matches itself.
    var digits = re("\\d+")
    digits.setSoleScan(nil)
    var runs = 0
    for m in findAll(subject, digits):
      inc runs
    check runs == 40
    # The counters outlive a single search, so a ``findAll`` over many short
    # runs crosses ``LeadLeafCapacity`` repeatedly while every position of
    # the kana prefix is refused.  Each match still has to come back.
    let runs2 = ("か".repeat(1000) & "漢, ").repeat(300)
    var han = 0
    for m in findAll(runs2, re("\\p{Han}+")):
      inc han
      check captureText(m, 0, runs2).get("") == "漢"
    check han == 300

  test "a prefiltered scan agrees under findLongest":
    # The prefilter guards both the normal and the longest paths, so a shape
    # the first-byte hint admits but only the leaf test skips must answer the
    # same either way. The kana and the kanji share a lead byte here. The
    # flags-argument spelling keeps the leaf (the inline ``(?L)`` wraps the
    # body in a flag group the walker does not see through, so it stays off
    # there -- same answers, just no prefilter).
    check leadLeafOf("\\p{Han}+", {rfFindLongest})
    check search("かな漢字です", re("\\p{Han}+")).matchSpan == 6 .. 12
    check search("かな漢字です", re("\\p{Han}+", {rfFindLongest})).matchSpan ==
      6 .. 12
    check search("かな漢字です", re("(?L)\\p{Han}+")).matchSpan == 6 .. 12
    check leadLeafOf("あ", {rfFindLongest})
    check search("えあ", re("あ")).matchSpan == 3 .. 6
    check search("えあ", re("あ", {rfFindLongest})).matchSpan == 3 .. 6
    check search("えあ", re("(?L)あ")).matchSpan == 3 .. 6

suite "the leading-repeat prefilter refuses only what no match can start with":
  # ``(X)\1`` fixes the second character to the first rather than to a set,
  # so the scan compares bytes at a candidate start instead of entering the
  # matcher.  These pin what may be read as that shape: a capture that holds
  # more than the one leaf, or a backreference to something else, makes the
  # comparison say nothing about a match.

  proc leadRepeatOf(pattern: string, flags: RegexFlags = {}): bool =
    re(pattern, flags).leadRepeat != nil

  test "the repeat shape is recognized and subsumes the leading leaf":
    check leadRepeatOf("(\\w)\\1")
    check leadRepeatOf("(a)\\1")
    check leadRepeatOf("([abc])\\1")
    check leadRepeatOf("(\\w)\\1x")
    # The leaf test is the repeat test's own first half, so it is not run
    # twice: where the repeat applies, the leading leaf is left unset.
    check re("(\\w)\\1").leadLeaf == nil

  test "a recognized repeat answers what the matcher answers":
    check search("abccde", re("(\\w)\\1")).matchSpan == 2 .. 4
    check not search("abcde", re("(\\w)\\1")).found
    check search("xaay", re("(a)\\1")).matchSpan == 1 .. 3
    # A multibyte character repeats as its whole byte sequence, and the
    # comparison must not answer on the lead byte alone: 本 and 語 share one.
    check search("日本語語", re("(\\w)\\1")).matchSpan == 6 .. 12
    check not search("日本語", re("(\\w)\\1")).found
    # The second character running past the end is a refusal, not a read.
    check not search("a", re("(\\w)\\1")).found
    check not search("", re("(\\w)\\1")).found

  test "a capture holding more than the one leaf is not the shape":
    # The backreference then spans what the leaf test did not measure, so the
    # comparison would be made against the wrong width.
    check not leadRepeatOf("(\\w\\w)\\1")
    check not leadRepeatOf("(\\w+)\\1")
    check not leadRepeatOf("(\\w?)\\1")
    check not leadRepeatOf("(\\w|ab)\\1")
    check not leadRepeatOf("((\\w))\\1")
    check not leadRepeatOf("(.)\\1")
    check search("abab", re("(\\w\\w)\\1")).matchSpan == 0 .. 4
    check search("abcabc", re("(\\w+)\\1")).matchSpan == 0 .. 6
    check search("x", re("(\\w?)\\1")).matchSpan == 0 .. 0
    check search("abab", re("(\\w|ab)\\1")).matchSpan == 0 .. 4
    check search("qaa", re("((\\w))\\1")).matchSpan == 1 .. 3
    check search("a\nx", re("(.)\\1")).matchSpan == -1 .. -1

  test "a backreference to another group is not the shape":
    check not leadRepeatOf("(\\w)(\\d)\\1")
    check search("a1a", re("(\\w)(\\d)\\1")).matchSpan == 0 .. 3

  test "case folding disqualifies the shape":
    # ``\1`` then compares folds, not bytes, so ``aA`` matches and a byte
    # comparison would skip it.
    check not leadRepeatOf("(\\w)\\1", {rfIgnoreCase})
    check not leadRepeatOf("(?i)(\\w)\\1")
    check search("aA", re("(\\w)\\1", {rfIgnoreCase})).matchSpan == 0 .. 2
    check search("aA", re("(?i)(\\w)\\1")).matchSpan == 0 .. 2

  test "ascii case folding disqualifies the shape":
    # Combined with ``rfIgnoreCase``, ASCII folds, so ``aA`` matches and a
    # byte comparison would skip it.
    check not leadRepeatOf("(\\w)\\1", {rfIgnoreCase, rfIgnoreCaseAscii})
    check not leadRepeatOf("(?iI)(\\w)\\1")

  test "rfIgnoreCaseAscii alone keeps the shape":
    # Alone it folds nothing (Oniguruma's IGNORECASE_IS_ASCII), so ``\1``
    # compares bytes and the byte comparison answers as the matcher does.
    check leadRepeatOf("(\\w)\\1", {rfIgnoreCaseAscii})
    check leadRepeatOf("(?I)(\\w)\\1")
    check not search("aA", re("(\\w)\\1", {rfIgnoreCaseAscii})).found
    check not search("aA", re("(?I)(\\w)\\1")).found
    check search("xaa", re("(\\w)\\1", {rfIgnoreCaseAscii})).matchSpan == 1 .. 3
    check search("aa", re("(\\w)\\1", {rfIgnoreCaseAscii})).matchSpan == 0 .. 2
    check search("aA", re("(\\w)\\1", {rfIgnoreCase, rfIgnoreCaseAscii})).matchSpan ==
      0 .. 2
    check search("aA", re("(?iI)(\\w)\\1")).matchSpan == 0 .. 2

  test "a level backreference is not the shape":
    # ``\k<n+1>`` reads the recursion history, not the capture the pattern
    # just wrote, so the byte comparison would answer a different question.
    check not leadRepeatOf("(\\w)\\k<1+1>")
    check search("aa", re("(\\w)\\k<1+1>")).matchSpan == 0 .. 2

  test "a zero-width prefix still admits the repeat behind it":
    check leadRepeatOf("^(\\w)\\1")
    check leadRepeatOf("\\b(\\w)\\1")
    check leadRepeatOf("(?<=x)(\\w)\\1")
    check search("x\naab", re("^(\\w)\\1")).matchSpan == 2 .. 4
    check search(" aab", re("\\b(\\w)\\1")).matchSpan == 1 .. 3
    check search("yaaxaab", re("(?<=x)(\\w)\\1")).matchSpan == 4 .. 6

  test "a transparent group around the repeat still admits it":
    # Groups that add no capture are entered at the start position.
    check leadRepeatOf("(?:(\\w)\\1)")
    check leadRepeatOf("(?>(\\w)\\1)")
    check search("abccde", re("(?:(\\w)\\1)")).matchSpan == 2 .. 4
    check search("abccde", re("(?>(\\w)\\1)")).matchSpan == 2 .. 4

  test "a repeat prefilter agrees across the switch that turns it off":
    # The counters are shared with the leading leaf's, so the repeat crosses
    # the same trial and cooldown.  A subject long enough to cross it must
    # answer the same on either side.
    let subject = "aa bb cd ".repeat(200)
    var runs = 0
    for m in findAll(subject, re("(\\w)\\1")):
      inc runs
    check runs == 400
    check search(subject & "zz", re("(z)\\1")).found

  test "a repeat prefilter agrees under findLongest":
    check leadRepeatOf("(\\w)\\1", {rfFindLongest})
    check search("abccd", re("(\\w)\\1", {rfFindLongest})).matchSpan == 2 .. 4

  test "the pair scan finds the repeat at every alignment":
    # The scan answers eight positions a word, so a pair may sit anywhere in
    # a window, in its one-byte tail, or across the two.
    for lead in 0 .. 24:
      let subject = "ab".repeat(lead) & "cc" & "de"
      check search(subject, re("(\\w)\\1")).matchSpan == 2 * lead .. 2 * lead + 2
      check search(subject, re("(c)\\1")).matchSpan == 2 * lead .. 2 * lead + 2
    for tail in 0 .. 24:
      let subject = "abab" & "cc" & "ab".repeat(tail)
      check search(subject, re("(\\w)\\1")).matchSpan == 4 .. 6

  test "the pair scan hands a multibyte character back untested":
    # A byte at or above 0x80 says nothing about the character's width, so it
    # is a candidate the byte comparison may not refuse -- and 本 and 語 share
    # a lead byte, which a one-byte answer would take for a pair.
    for lead in 0 .. 24:
      let ascii = "ab".repeat(lead)
      check search(ascii & "語語x", re("(\\w)\\1")).matchSpan ==
        2 * lead .. 2 * lead + 6
      check not search(ascii & "本語", re("(\\w)\\1")).found
      # A truncated sequence is a candidate too, and refused by the matcher.
      check not search(ascii & "\xE6\x9C", re("(\\w)\\1")).found

  test "the pair scan leaves nothing at the end of the subject":
    # The second character needs room, so the last position never holds; the
    # walk must still reach the pair that ends the subject.
    for lead in 0 .. 24:
      let ascii = "ab".repeat(lead)
      check search(ascii & "cc", re("(\\w)\\1")).matchSpan == 2 * lead .. 2 * lead + 2
      check not search(ascii & "c", re("(\\w)\\1")).found
      check not search(ascii, re("(\\w)\\1")).found

  test "the pair scan starts where the search does":
    # A start offset is the scan's floor: a pair behind it is not an answer.
    let subject = "aa bb cc"
    check search(subject, re("(\\w)\\1"), start = 0).matchSpan == 0 .. 2
    check search(subject, re("(\\w)\\1"), start = 1).matchSpan == 3 .. 5
    check search(subject, re("(\\w)\\1"), start = 4).matchSpan == 6 .. 8
    check not search(subject, re("(\\w)\\1"), start = 7).found

  test "the pair scan refuses only what the leaf test refuses":
    # A pair the leaf does not accept is no match, and a leaf that accepts a
    # non-pair is no match either: the two answers must agree position by
    # position with the matcher's own.
    let subject = "  aa..11__\tzz日日%%\n  q"
    for pat in ["(\\w)\\1", "(\\d)\\1", "([a-z])\\1", "([^ ])\\1", "([\\s\\S])\\1"]:
      let r = re(pat)
      var byScan: seq[int]
      for m in findAll(subject, r):
        byScan.add m.matchSpan.a
      var byMatchAt: seq[int]
      var p = 0
      while p <= subject.len:
        let m = matchAt(subject, r, p)
        if m.found:
          byMatchAt.add p
          p = max(m.matchSpan.b, p + 1)
        else:
          p =
            if p < subject.len:
              nextRunePos(subject, p)
            else:
              p + 1
      check byScan == byMatchAt

suite "the first-byte hint is a superset of what can start a match":
  # A hint that is too narrow makes the scan step over a position the pattern
  # matches, and nothing else in the suite notices -- the match is simply never
  # found.  So it is checked exhaustively over the byte range: whenever the
  # pattern matches at a lead byte, the hint has to admit that byte.
  # ``matchAt`` is the oracle because ``matchAtImpl`` reads no hint at all.
  const HintPatterns = [
    # A range written across the ASCII boundary, mixed with the atoms that
    # send ``classFirstChar`` down the ``asciiSet`` fallback: the class then
    # accepts stray bytes up to ``rangeTo`` that no lead byte stands for.
    r"[a-\x{FF}\p{Han}]",
    r"[^a-\x{FF}\p{Han}]",
    r"[\p{Han}a-\x{FF}]+",
    r"[a-\x{10FFFF}\p{Han}]",
    r"[\x{7F}-\x{80}\p{Nd}]",
    r"[a-\x{FF}&&\p{L}]",
    r"[^a-\x{FF}&&\p{L}]",
    r"[[a-c][x-\x{FF}]]",
    r"(?i)[a-\x{FF}\p{Han}]",
    r"(?-i:[a-\x{FF}\p{Han}])",
    r"[a-\x{FF}\p{Han}]+x",
    # The same shape through an alternation, where the branches' hints union.
    r"x|[a-\x{FF}\p{Han}]",
    r"\p{Han}|[a-\x{FF}\p{Nd}]",
    # The boundary-crossing range on its own, and the fallback without it.
    r"[a-\x{FF}]",
    r"[^a-\x{FF}]",
    r"[\p{Han}a-z]",
    r"[^\p{Han}]",
    r"[\p{L}\d_]",
    # The fallback shapes no atom of which reaches U+0080, where the hint is
    # the ASCII set alone and one stray lead byte would be a missed match.
    r"[[a-c][x-z]]",
    r"[^[a-c][x-z]]",
    r"[a-z&&[^aeiou]]",
    r"[[:alpha:]&&[a-c]]",
    r"[\d&&[0-5]]",
    r"[[\h]]",
    r"[[\w]]",
    r"[[a-c]&&[b-z]]",
    # A two-member lead set whose bytes are multi-byte leads: the only shape
    # where the scan's ``charHeadAt`` shortcut stands in for the chain walk.
    r"\x{e9}|\x{3042}",
    r"[[\x{100}]&&[a-z]]",
    r"[[a-z]&&[\x{100}]]",
    r"\p{Han}",
    r"\P{L}",
    r"\w",
    r"\W",
    r".",
  ]
  # Enough continuation bytes for a lead byte to decode, plus the one-byte
  # reading and an ASCII tail for the patterns that need a second character.
  const Tails = ["", "\xA9", "\x80\x80", "\xA9\xB0\xB0", "x", "\xA9x"]

  proc admits(fc: FirstCharInfo, b: uint8): bool =
    ## Whether the hint lets the scan try a position holding ``b``.  ``fcNone``
    ## filters nothing and the anchor kinds gate on position, not the byte.
    case fc.kind
    of fcByte:
      fc.byte == b
    of fcByteSet:
      b in fc.bytes
    else:
      true

  proc report(bad: seq[string]): string =
    ## The whole sweep in one line, so a failure names every byte that broke.
    if bad.len <= 8:
      bad.join(", ")
    else:
      bad[0 .. 7].join(", ") & ", ... (" & $bad.len & " total)"

  test "no lead byte the pattern matches is missing from the hint":
    for pat in HintPatterns:
      let r = re(pat)
      let fc = firstCharInfo(r)
      var bad: seq[string]
      for b in 0'u8 .. 255'u8:
        for tail in Tails:
          let subject = $char(b) & tail
          if matchAt(subject, r, 0).found and not admits(fc, b):
            bad.add("0x" & toHex(b) & "+" & escape(tail))
      checkpoint("pattern=" & pat & " dropped=" & report(bad))
      check bad.len == 0

  test "skipping a one-byte stretch lands where the chain walk does":
    # [advanceChainTo] skips ahead over bytes whose ``encLen`` is 1 instead of
    # stepping them.  That is an equivalence, not a heuristic, so sweep every
    # ``(start, target)`` pair of subjects drawn from every lead-byte class --
    # lone continuations, overlongs and truncated sequences included -- against
    # the byte-at-a-time walk.  ``tools/probe_c40_chain.nim`` runs the same
    # sweep over far more random subjects.
    const Pieces = [
      "a", "\n", " ", "0", "\xC3\xA9", "\xE3\x81\x82", "\xF0\x9F\x98\x80", "\xC0",
      "\x80", "\xF4", "\xE0\xA0", "\xFF",
    ]
    var subjects = @[
      "", "abcdefghijklmnopqrstuvwxyz0123456789", "abc\xC3\xA9def\n",
      "aaaaaaaaaaaa\xE3\x81\x82\naaaaaaaaaaaaaa", "abcdefghij\xF0\x9F\x98\x80\n",
      "abcdefgh\xF0\x9F\n", "\xC0\x80abcdefghijkl", "abc\xF4\x8F\xBF\xBFxyz",
      "\x80\x80\x80abcdefghijklmno",
    ]
    for head in Pieces:
      for tail in Pieces:
        subjects.add(head & "aaaaaaaa" & tail)
        subjects.add(head & tail & "a")
    var bad: seq[string]
    for subject in subjects:
      for start in 0 .. subject.len:
        for target in -2 .. subject.len + 2:
          var walked = start
          while walked < target and walked < subject.len:
            walked = nextScanPos(subject, walked)
          let skipped = advanceChainTo(subject, start, target, false)
          if skipped != walked:
            bad.add(
              escape(subject) & " start=" & $start & " target=" & $target & " walk=" &
                $walked & " skip=" & $skipped
            )
    checkpoint("diverged=" & report(bad))
    check bad.len == 0

  test "the scan reaches the same first position a sweep does":
    # End to end, so a hint wrong for a reason other than the class bitmap
    # shows up too.  The sweep steps the lead byte's declared length, as the
    # scan does: a position the scan never visits is not one it owes an answer
    # at, though ``matchAt`` answers there anyway (``\w`` on "\x01\xF1\xA9x"
    # matches the ``x`` the lead byte's declared length steps over).  A step
    # past a truncated last character leaves no start, not even the end.
    for pat in HintPatterns:
      let r = re(pat)
      var bad: seq[string]
      for b in 0'u8 .. 255'u8:
        let subject = "\x01" & $char(b) & "\xA9x"
        var sweep = -1
        var i = 0
        while i <= subject.len:
          if matchAt(subject, r, i).found:
            sweep = i
            break
          if i == subject.len:
            break
          i += encLen(subject[i].uint8)
          if i > subject.len:
            break
        let m = search(subject, r)
        let scanned = if m.found: m.matchSpan.a else: -1
        if scanned != sweep:
          bad.add("0x" & toHex(b) & " sweep=" & $sweep & " scan=" & $scanned)
      checkpoint("pattern=" & pat & " diverged=" & report(bad))
      check bad.len == 0

suite "a group whose body cannot change the flags":
  # ``markGroupBodyKeepsFlags`` decides per group node whether the matcher may
  # skip the flag save around the body.  The bit is wrong in one direction
  # only: "keeps" where something below writes ``ctx.flags`` leaks a ``(?i)``
  # past the group.
  proc groupBits(pattern: string): seq[bool] =
    ## Every group node's annotation, outermost first.  The compiler folds a
    ## redundant nested ``(?:...)`` away before the pass runs, so the patterns
    ## below are written to keep the groups they name.
    proc walk(n: Node, acc: var seq[bool]) =
      if n == nil:
        return
      case n.kind
      of nkGroup:
        acc.add(n.groupBodyKeepsFlags)
      of nkCapture:
        acc.add(n.captureBodyKeepsFlags)
      of nkNamedCapture:
        acc.add(n.namedCaptureBodyKeepsFlags)
      else:
        discard
      for c in n.childNodes:
        walk(c, acc)

    walk(re(pattern).ast, result)

  test "a body with no flag writer is annotated":
    check groupBits(r"(?:\w+\s+)") == @[true]
    check groupBits(r"(?:abc|def)+") == @[true]
    check groupBits(r"(?:(a)\1)") == @[true, true]
    check groupBits(r"(?:(?=a)a|\bb)") == @[true]
    # Both capturing spellings carry the same bit.
    check groupBits(r"(\w+)\s*=\s*(\w+)") == @[true, true]
    check groupBits(r"(?<n>\w+)") == @[true]

  test "a flag writer anywhere below clears the bit":
    # Both spellings, at the top of the body and buried under a quantifier,
    # an alternation and a lookaround.  The ``x`` keeps the group from
    # spanning the pattern, which would lift its flag group into the flags.
    check groupBits(r"x(?:(?i)a)") == @[false]
    check groupBits(r"x(?:(?i:a))") == @[false]
    check groupBits(r"(?:(a(?i)b)*)") == @[false, false]
    check groupBits(r"(?:x|(?i)y)") == @[false]
    check groupBits(r"(?:(?=(?i)a)b)") == @[false]
    check groupBits(r"(?<n>(?i)\w+)") == @[false]

  test "a subexp call clears the bit wherever it appears":
    # The callee is never walked, so a call is taken to write the flags
    # whatever it resolves to -- even where the callee plainly does not.
    check groupBits(r"(a(?i)b)(?:\g<1>)") == @[false, false]
    check groupBits(r"(ab)(?:\g<1>)") == @[true, false]

  test "an isolated (?i) still stops at the group that holds it":
    # What the annotation must not break: the ``(?i)`` reaches the rest of the
    # body and nothing after it.
    check search("aB", re(r"(?:a(?i)b)")).matchSpan == 0 .. 2
    check search("ab", re(r"(?:a(?i))b")).matchSpan == 0 .. 2
    check not search("ab", re(r"(?:a(?i))B")).found
    check not search("aBb", re(r"(?:a(?i)b)B")).found

  test "the group a backtrack re-enters restores the flags it began with":
    # ``x`` fails and the alternation retries ``AB`` under the flags the group
    # began with, not the ones its body switched on.
    check search("aBAB", re(r"(?:(?i)ab)(?:x|AB)")).matchSpan == 0 .. 4
    check not search("abab", re(r"(?:(?i)ab)(?:x|AB)")).found

suite "a whole pattern that is one greedy run of a leaf":
  # ``matchNode`` answers such a pattern with ``soleRunAnswer`` and never
  # enters the machine.  Both are run here from every start, and must agree
  # on the answer, the end, the steps charged, the lead-run end, and where a
  # step limit raises.
  proc compare(
      pattern: string,
      flags: set[RegexFlag],
      subject: string,
      stepLimit: int,
      bad: var int,
  ): bool =
    ## Whether ``pattern`` takes the fast path; ``bad`` counts the starts the
    ## two answers differ from.  A ``check`` in here would print a failure
    ## without failing the test.
    privateAccess(MatchContext)
    var r = re(pattern, flags)
    let node = r.ast
    if node.kind != nkQuantifier or node.quantKind != qkGreedy:
      return false
    let ctx = newMatchContext(r.captureCount)
    resetForRegex(ctx, subject, addr r, stepLimit, DefaultMaxRecursionDepth)
    if not ctx.isSingleWayLeaf(node.quantBody):
      return false
    for start in 0 .. subject.len:
      var answers: array[2, (bool, int, int, int, bool)]
      for side in 0 .. 1:
        resetForRegex(ctx, subject, addr r, stepLimit, DefaultMaxRecursionDepth)
        resetForPosition(ctx, start, start)
        ctx.steps = 0
        var raised = false
        var found = false
        try:
          found =
            if side == 0:
              soleRunAnswer(ctx, node)
            else:
              matchWithCont(ctx, node, TrueCont)
        except RegexLimitError:
          raised = true
        answers[side] =
          if raised:
            # ``pos`` is undefined after a raise, on both sides.
            (false, -1, ctx.steps, -1, true)
          else:
            (found, ctx.pos, ctx.steps, ctx.leadRunEnd, false)
      let skipEnd = answers[0][3]
      if not answers[0][0] and not answers[0][4] and answers[1][3] < 0 and skipEnd >= 0:
        # A bounded repeat's failure lets the search jump to the run end,
        # which the machine never offers: every start the jump passes over,
        # stepping as the search does, must fail on the machine too.
        var s =
          if start < subject.len:
            start + encLen(subject[start].uint8)
          else:
            skipEnd
        while s < skipEnd and s <= subject.len:
          resetForRegex(
            ctx, subject, addr r, DefaultStepLimit, DefaultMaxRecursionDepth
          )
          resetForPosition(ctx, s, s)
          if matchWithCont(ctx, node, TrueCont):
            inc bad
            echo pattern,
              " on ", subject.escape, " from ", start, ": jumps to ", skipEnd,
              " past a match from ", s
          s += (if s < subject.len: encLen(subject[s].uint8) else: 1)
        answers[0][3] = -1
      if answers[0] != answers[1]:
        inc bad
        echo pattern,
          " on ",
          subject.escape,
          " from ",
          start,
          " limit ",
          stepLimit,
          ": ",
          answers[0],
          " vs ",
          answers[1]
    true

  test "the answer agrees with the machine's":
    # A flag group spanning the pattern is lifted into the flags, so
    # ``(?i)k+`` takes the path as ``k+`` under ``rfIgnoreCase`` does; one
    # that does not span it keeps the root a sequence, which never takes it.
    # ``takes`` pins which entries reach it, so one that stops reaching it
    # fails here, not silently.
    const cases: seq[(string, set[RegexFlag], bool)] = @[
      ("[^ \\n]+", {}, true),
      ("[0-9]+", {}, true),
      ("\\w+", {}, true),
      ("\\w{4,8}", {}, true),
      ("\\w{2,}", {}, true),
      ("[a-z]{0,3}", {}, true),
      ("[a-z]*", {}, true),
      ("\\p{L}+", {}, true),
      ("\\p{Han}+", {}, true),
      ("[[:alpha:]]+", {}, true),
      (".+", {}, true),
      ("[^a]*", {}, true),
      ("\\d{3}", {}, true),
      ("\\s+", {}, true),
      ("\\W+", {}, true),
      ("[\xC3\xA9a-c]+", {}, true),
      ("\\X+", {}, true),
      ("\\X{2,3}", {}, true),
      ("\\R+", {}, true),
      ("\\R{2}", {}, true),
      ("k{2,3}", {rfIgnoreCase}, true),
      ("\\p{L}{3,5}", {}, true),
      ("\xC3\xA9+", {}, true),
      ("a+", {}, true),
      (".+", {rfMultiLine}, true),
      ("k+", {rfIgnoreCase}, true),
      ("[a-z]+", {rfIgnoreCase}, false),
      ("[a-z]+", {rfIgnoreCaseAscii}, true),
      ("a+", {rfIgnoreCaseAscii}, true),
      ("\\w+", {rfAsciiWord}, true),
      ("\\d+", {rfAsciiDigit}, true),
      ("\\s+", {rfAsciiSpace}, true),
      ("[[:alpha:]]+", {rfAsciiPosix}, true),
      ("(?i)k+", {}, true),
      ("(?m).+", {}, true),
      ("(?i:k+)", {}, true),
      ("(?i)[a-z]+", {}, false),
      # Runs past ASCII: ``qmax`` reached between two such characters, a
      # negated property, a bracket class, Alpha's Other_Alphabetic.
      ("\\p{L}{2,3}", {}, true),
      ("\\w{1,2}", {}, true),
      ("\\P{L}+", {}, true),
      ("\\p{^Han}+", {}, true),
      ("[\\p{L}\\d]+", {}, true),
      ("\\p{Alpha}+", {}, true),
      ("[[:^alpha:]]+", {}, true),
    ]
    const subjects = [
      "",
      "abc def",
      "ab1 22 333 4444\n55555",
      "\xC3\xA9t\xC3\xA9 x",
      "\xE4\xB8\xAD\xE6\x96\x87abc \xE4\xB8\xAD",
      "\xF0a\x80bc \xC3",
      "KkK\xE2\x84\xAA k",
      "a\r\nb\n\nc",
      "\xC3\xA9\xC3\xA9a\xC3\xA9 ",
      "aaaaaaaaaa",
      "   \t x",
      "\xC2\xA0\xD9\xA3\xE2\x80\xA8x",
      # Han, kana, punctuation and ASCII mixed; an overlong and a stray
      # byte between characters past ASCII; a character the end cuts.
      "\xE6\x97\xA5\xE6\x9C\xAC\xE8\xAA\x9Eab\xE3\x81\x82\xE3\x80\x81x\xE4\xB8\xAD",
      "\xE4\xB8\xAD\xC1\x81\xE4\xB8\xAD\x80\xE4\xB8\xADa",
      "\xE4\xB8\xAD\xE4\xB8",
      # Circled letters (So, Other_Alphabetic), a combining mark, Latin-1
      # superscript digits, a non-Alphabetic So.
      "\xE2\x92\xB6\xE2\x93\x90a\xCC\x81\xC2\xB2\xC2\xB3\xE2\x98\x83b",
      # CR LF runs, and a cluster a start inside it would split.
      "\r\n\r\n\n\r\r\nx",
      "e\xCC\x81e\xCC\x81\xCC\x81x",
    ]
    var bad = 0
    for (p, flags, takes) in cases:
      var took = false
      for s in subjects:
        for limit in [DefaultStepLimit, 1, 2, 3, 5, 8]:
          if compare(p, flags, s, limit, bad):
            took = true
      if took != takes:
        echo p, " ", flags, ": takes the fast path: ", took
      check took == takes
    check bad == 0

  test "matchNode takes the fast path for the bench's class runs":
    # The machine opens a choice for the run and ``soleRunAnswer`` none, so
    # ``choicesPeak`` after a match tells which of the two ``matchNode`` ran.
    privateAccess(MatchContext)
    proc peak(r: var Regex, viaMatchNode: bool): int =
      let ctx = newMatchContext(r.captureCount)
      resetForRegex(ctx, "abc1 d", addr r, DefaultStepLimit, DefaultMaxRecursionDepth)
      resetForPosition(ctx, 0, 0)
      ctx.choicesPeak = 0
      let found =
        if viaMatchNode:
          matchNode(ctx, r.ast)
        else:
          matchWithCont(ctx, r.ast, TrueCont)
      doAssert found
      ctx.choicesPeak

    for p in ["[^ \\n]+", "[a-z0-9]+", "\\w+", "\\w{4,8}", "[[:alnum:]]+", "\\p{L}+"]:
      var r = re(p)
      check peak(r, viaMatchNode = true) == 0
      # The control: the machine does leave the mark on the same match.
      check peak(r, viaMatchNode = false) > 0

proc memoAtFirstAsk(r: var Regex) =
  ## Makes every leaf's [WideMemo] at its first character past ASCII, so the
  ## memo tests read memos whatever ``WideMemoAfter`` is tuned to.
  var gates = r.leafGates
  for g in gates.mitems:
    g.wideAsked = WideMemoAfter
  r.setLeafGates(gates)

suite "a run past ASCII read from the leaf's memo":
  # ``runPastAscii`` answers a character of two or three bytes from the
  # leaf's ``WideMemo`` once a run has met its code point.  One ``Regex`` per
  # pattern runs over every subject twice, so a later subject, and the whole
  # second round, read answers an earlier one recorded; each start must agree
  # with the machine, which never reads the memo.
  test "the memo's answers agree with the machine's":
    privateAccess(MatchContext)
    const patterns: seq[(string, set[RegexFlag])] = @[
      ("\\w+", {}),
      ("\\W+", {}),
      ("\\w{2,3}", {}),
      ("\\p{L}+", {}),
      ("\\P{L}+", {}),
      ("\\p{Han}+", {}),
      ("\\p{Alpha}+", {}),
      ("[[:alpha:]]+", {}),
      ("[^a-z]+", {}),
      ("[\\p{L}\\d]+", {}),
      ("[\xCE\xB1-\xCF\x89]+", {}),
      # Recorded under the flags the gate was derived for.  Under (?i) a
      # bracket class is not single-way and a property runs on no byte set;
      # ``\w`` is both.
      ("\\w+", {rfIgnoreCase}),
      ("[^\xE3\x81\x82]+", {}),
      (".+", {}),
      ("\\S+", {}),
      ("\\s+", {}),
      ("\\d+", {}),
      ("\\R+", {}),
    ]
    const subjects = [
      "\xE6\x97\xA5\xE6\x9C\xAC\xE8\xAA\x9Eabc\xE3\x82\xAB\xE3\x80\x81\xE3\x80\x82\xE6\xBC\xA2",
      "\xCE\xB1\xCE\xB2 \xCF\x89\xCE\xA9 \xC3\xA9\xC3\x89\xC2\xB2\xC2\xB3",
      # An overlong three-byte alpha and the two-byte one: one code point.
      "\xE0\x8E\xB1\xCE\xB1\xE0\x8E\xB1a",
      # Overlong forms below U+0080, which never reach the memo.
      "\xC1\x81\xE0\x81\x81\xC0\xA0a",
      # Continuation bytes ``decodeAt`` does not check, then the real U+4042.
      "\xE4\x41\x42\xE4\x81\x82x",
      # Four bytes, stray bytes, a character the end cuts.
      "\xF0\x9F\x98\x80\xF0\xA0\x80\x80\xE4\xB8\xAD\x80\xBF\xF8\xE4\xB8\xAD\xE4\xB8",
      "\xC2\x85\xE2\x80\xA8\r\n\xE3\x80\x80\xC2\xA0x",
      "\xEF\xBC\x91\xEF\xBC\x92\xD9\xA3 12",
    ]
    var bad = 0
    var memoed = 0
    for (p, flags) in patterns:
      var r = re(p, flags)
      memoAtFirstAsk(r)
      let node = r.ast
      doAssert node.kind == nkQuantifier and node.quantKind == qkGreedy, p
      let ctx = newMatchContext(r.captureCount)
      for round in 0 .. 1:
        for s in subjects:
          for start in 0 .. s.len:
            var answers: array[2, (bool, int, int, int)]
            for side in 0 .. 1:
              resetForRegex(ctx, s, addr r, DefaultStepLimit, DefaultMaxRecursionDepth)
              resetForPosition(ctx, start, start)
              ctx.steps = 0
              let found =
                if side == 0:
                  soleRunAnswer(ctx, node)
                else:
                  matchWithCont(ctx, node, TrueCont)
              answers[side] = (found, ctx.pos, ctx.steps, ctx.leadRunEnd)
            let skipEnd = answers[0][3]
            if not answers[0][0] and answers[1][3] < 0 and skipEnd >= 0:
              # A failed sole run lets the search jump to its end, which the
              # machine never offers: every start the jump passes over must
              # fail on the machine too.
              var q =
                if start < s.len:
                  start + encLen(s[start].uint8)
                else:
                  skipEnd
              while q < skipEnd and q <= s.len:
                resetForRegex(
                  ctx, s, addr r, DefaultStepLimit, DefaultMaxRecursionDepth
                )
                resetForPosition(ctx, q, q)
                if matchWithCont(ctx, node, TrueCont):
                  inc bad
                  echo p,
                    " on ", s.escape, " from ", start, ": jumps to ", skipEnd,
                    " past a match from ", q
                q += (if q < s.len: encLen(s[q].uint8) else: 1)
              answers[0][3] = -1
            if answers[0] != answers[1]:
              inc bad
              echo p,
                " ",
                flags,
                " on ",
                s.escape,
                " from ",
                start,
                ": ",
                answers[0],
                " vs ",
                answers[1]
      resetForRegex(ctx, "", addr r, DefaultStepLimit, DefaultMaxRecursionDepth)
      let gate = ctx.gateAt(node.quantBody.id)
      if gate.wide != nil:
        inc memoed
      elif ctx.isSingleWayLeaf(node.quantBody) and gate.runnable:
        # A body a byte set runs meets characters past ASCII here.
        echo "no memo: ", p, " ", flags
        inc bad
    check bad == 0
    # Pins that the memo is read at all: every pattern but ``\R+``, which
    # reads ``\r\n`` as one character and so runs on no byte set.
    check memoed == patterns.len - 1

suite "a lead test past ASCII read from the leaf's memo":
  # The search tests a class lead leaf at a byte past ASCII through its
  # ``WideMemo`` (``leadLeafMatches`` -> ``leadWideEnd``), the one a run of
  # the leaf fills.  One ``Regex`` per pattern scans every subject twice, so
  # later starts read answers earlier ones recorded; its matches must equal
  # those of a copy without leaf gates, whose lead test reads no memo.
  test "the lead test's memo answers agree with a gate-less copy":
    const patterns = [
      "\\p{Han}\\p{Hiragana}", "[^\\s\\w]\\w", "\\p{L}\\d",
      "[\\p{Han}\\p{Katakana}]\\p{Hiragana}", "[^a-z]\\d", "[[:alpha:]]\\p{Han}",
      "\\p{Han}+\\p{Hiragana}", "[^\\x00-\\x7F]\\d",
    ]
    # Han, hiragana, katakana and CJK punctuation, many characters for the
    # lead test to read.
    let cjk =
      (
        "\xE6\x97\xA5\xE6\x9C\xAC\xE8\xAA\x9E\xE3\x81\xAE\xE3\x83\x86\xE3\x82\xAD" &
        "\xE3\x82\xB9\xE3\x83\x88\xE3\x80\x81\xE6\xBC\xA2\xE5\xAD\x97\xE3\x81\xA8" &
        "\xE3\x82\xAB\xE3\x82\xBF\xE3\x82\xAB\xE3\x83\x8A\xE3\x80\x82"
      ).repeat(4) & "abc 12 \xCE\xB1\xCE\xB2 \xCF\x89\xCE\xA9 \xC3\xA9"
    let subjects = [
      cjk,
      "\xE6\x97\xA5\xE6\x9C\xAC\xE8\xAA\x9Eabc\xE3\x82\xAB\xE3\x80\x81\xE3\x80\x82\xE6\xBC\xA21",
      "\xCE\xB1\xCE\xB2 \xCF\x89\xCE\xA9 \xC3\xA9\xC3\x89\xC2\xB2\xC2\xB3",
      # An overlong three-byte alpha and the two-byte one: one code point.
      "\xE0\x8E\xB1\xCE\xB1\xE0\x8E\xB1a",
      # Overlong forms below U+0080, which never reach the memo.
      "\xC1\x81\xE0\x81\x81\xC0\xA0a",
      # Continuation bytes ``decodeAt`` does not check, then the real U+4042.
      "\xE4\x41\x42\xE4\x81\x82x",
      # Four bytes, stray bytes, a character the end cuts.
      "\xF0\x9F\x98\x80\xF0\xA0\x80\x80\xE4\xB8\xAD\x80\xBF\xF8\xE4\xB8\xAD\xE4\xB8",
      "\xEF\xBC\x91\xEF\xBC\x92\xD9\xA3 12",
    ]
    proc spans(subject: string, r: Regex): seq[Span] =
      for m in findAll(subject, r):
        result.add m.matchSpan

    var bad = 0
    var memoed = 0
    for p in patterns:
      var on = re(p)
      memoAtFirstAsk(on)
      let lead = on.leadLeaf
      doAssert lead != nil and lead.kind == nkCharClass, p
      var off = on
      off.setLeafGates(@[])
      for round in 0 .. 1:
        for s in subjects:
          let (a, b) = (spans(s, on), spans(s, off))
          if a != b:
            inc bad
            echo p, " on ", s.escape, " round ", round, ": ", a, " vs ", b
      let gate = on.leafGates[int(lead.id)]
      var paged = false
      if gate.wide != nil:
        for page in gate.wide.pages:
          paged = paged or page.len > 0
      if paged:
        inc memoed
      else:
        echo "no memo: ", p
    check bad == 0
    # Pins that the lead test reads the memo at all.
    check memoed == patterns.len

suite "a whole pattern that is a sequence the matcher answers in place":
  # ``matchNode`` answers a sequence ``markConcatAnswer`` raised
  # ``concatAnswer`` on with ``concatAnswer`` alone: its one greedy or lazy
  # choice gives back or takes one more in place, without the machine.
  # ``concatAnswer`` and the machine are run here from every start, and
  # must agree on the answer, the end, the steps charged, the lead-run end,
  # the captured spans, and where a step limit raises.
  proc compare(
      pattern: string,
      flags: set[RegexFlag],
      subject: string,
      stepLimit: int,
      bad: var int,
  ): bool =
    ## Whether ``pattern`` takes the fast path; ``bad`` counts the starts the
    ## two answers differ from.
    privateAccess(MatchContext)
    var r = re(pattern, flags)
    let node = r.ast
    if node.kind != nkConcat or not node.concatAnswer:
      return false
    let ctx = newMatchContext(r.captureCount)
    for start in 0 .. subject.len:
      var answers: array[2, (bool, int, int, int, bool, seq[Span])]
      for side in 0 .. 1:
        resetForRegex(ctx, subject, addr r, stepLimit, DefaultMaxRecursionDepth)
        resetForPosition(ctx, start, start)
        ctx.steps = 0
        var raised = false
        var found = false
        try:
          found =
            if side == 0:
              # ``matchNode``'s choice of form.
              if node.concatWrapped:
                concatAnswerWrapped(ctx, node)
              else:
                concatAnswer(ctx, node)
            else:
              matchWithCont(ctx, node, TrueCont)
        except RegexLimitError:
          raised = true
        answers[side] =
          if raised:
            (false, -1, ctx.steps, -1, true, newSeq[Span]())
          else:
            # ``pos`` after a failure is the machine's leftover, which no
            # caller reads: every attempt starts by setting it, and so are the
            # spans, which the next attempt's reset clears.
            (
              found,
              (if found: ctx.pos else: -1),
              ctx.steps,
              ctx.leadRunEnd,
              false,
              (if found: ctx.captures[1 .. r.captureCount] else: newSeq[Span]()),
            )
      if answers[0] != answers[1]:
        inc bad
        echo pattern,
          " on ",
          subject.escape,
          " from ",
          start,
          " limit ",
          stepLimit,
          ": ",
          answers[0],
          " vs ",
          answers[1]
    true

  test "the answer agrees with the machine's":
    # ``takes`` pins which entries reach the path, so one that stops reaching
    # it fails here, not silently.
    const cases: seq[(string, set[RegexFlag], bool)] = @[
      ("\\b(?!proc)\\w+\\b", {}, true),
      ("\\w++\\s", {}, true),
      ("\\w+(?=\\()", {}, true),
      ("\\w+\\s", {}, true),
      ("\\b\\w+\\b", {}, true),
      ("\\w+\\b", {}, true),
      ("\\w+\\B", {}, false),
      ("\\B\\w+", {}, true),
      ("\\bresult\\b", {}, true),
      ("\\w+$", {}, true),
      ("^\\w+", {}, true),
      ("\\A\\w+\\z", {}, true),
      ("\\w+\\Z", {}, true),
      ("a\\w{2,4}\\b", {}, true),
      ("x\\d+\\b", {}, true),
      ("(?=a)\\w+", {}, true),
      ("(?!a)\\w+\\B", {}, false),
      ("\\w+\\<", {rfWordBeginEnd}, false),
      ("\\w+\\>", {rfWordBeginEnd}, true),
      ("[a-z]+[0-9]", {}, true),
      ("\\d*\\.", {}, true),
      ("\\p{L}+\\b", {}, true),
      ("\\w+\\b", {rfAsciiWord}, true),
      ("\\<\\w+\\>", {rfWordBeginEnd}, true),
      ("\\bk\\w+", {rfIgnoreCase}, true),
      ("\\b[a-z]+\\b", {rfIgnoreCase}, false),
      ("(?=\xC3\x9F)\\w+", {rfIgnoreCase}, true),
      ("\\w+(?!x)", {}, false),
      ("\".*\"", {}, true),
      ("\".*?\"", {}, true),
      ("\".*\"x", {}, true),
      ("\".*?\"\\b", {}, true),
      ("\"[^\"]*?\"", {}, true),
      ("\".+\"", {}, true),
      ("a.{2,5}?b", {}, true),
      ("a.{2,5}b", {}, true),
      ("\\w+x", {}, true),
      ("\\w*\\d", {}, true),
      ("\\w+a\\b", {}, true),
      ("\\d+?5", {}, true),
      ("x.*?\\b\\w", {}, true),
      (".+?$", {}, false),
      ("\\w+?\\w", {}, true),
      ("\\p{L}+?\\s", {}, true),
      ("\".*?\"", {rfIgnoreCase}, false),
      ("\".*?(?=\")", {}, false),
      # A possessive repeat after the choice, or a greedy one ending the
      # pattern: its longest run is its only answer.
      ("\\w+\\w+", {}, false), # one repeat after the collapse
      ("\\w+\\d+", {}, true),
      ("\\w+?\\w+", {}, true),
      (".*=.*", {}, true),
      (".*.*=.*", {}, true),
      ("\".*\"\\w*", {}, true),
      ("\\w+=\\d++x", {}, true),
      ("\\w+ \\d++", {}, true),
      ("\\w*\\d{2,3}", {}, true),
      ("\\w+?5\\p{L}+", {}, true),
      (".*=.*", {rfMultiLine}, true),
      ("\\w+\\d+\\b", {}, false),
      ("\\w+\\d+?", {}, false),
      ("\\w+\\d*x", {}, true), # ``\d*`` possessified before ``x``
      ("\\w+\\d*\\w", {}, false),
      ("a\\Kb", {}, false),
      ("(\\w)+x", {}, false),
      ("\\w+(?<=a)", {}, false),
      ("\\w{2}\\w", {}, true),
      ("\\w+?\\s", {}, true),
      # Items in groups and one capture: the machine charges a step a
      # wrapper, and the spans are compared.
      ("([a-z]+)=(\\d+)", {}, true),
      ("(?:[a-z]+)=(?:\\d+)", {}, true),
      ("\\A([A-Z0-9]+);([^;]+);([0-9]*);(\\w*)\\z", {}, true),
      ("(\\w+)(\\d)", {}, true), # the choice captured, handing back
      ("(\\w+)(?:\\d)(5)", {}, true),
      ("\"(.*)\"(x?)", {}, true),
      ("\"(.*)\"x", {}, true),
      ("\"(.*?)\"(\\w)", {}, true), # a lazy choice captured
      ("(\".*\")x", {}, false), # a capture around a sequence
      ("(x)(.*)", {}, true), # a greedy repeat ending the pattern
      ("(?<k>\\w+)=(?<v>\\w*)", {}, true),
      ("(?:(\\w+))=", {}, true),
      ("((\\w+))=", {}, false), # two captures on one item
      ("(\\b)\\w+", {}, false), # an anchor in a capture
      ("(?i:\\w+)=", {}, false), # a group that switches flags
      ("(\\w+)\\1", {}, false),
      ("(\\w+)=\\g<1>", {}, false),
      ("(a|b)c", {}, false),
    ]
    const subjects = [
      "", "proc procs xproc", "foo(bar) x", "abc def\nghi", "a\nb",
      "\xC3\xA9t\xC3\xA9 x", "\xE4\xB8\xAD\xE6\x96\x87abc \xE4\xB8\xAD",
      "\xF0a\x80bc \xC3", "KkK\xE2\x84\xAA k", "a\r\nb\n\nc", "x12 x3a 1.5 .",
      "aaaaaaaaaa", "   \t x", "ab1 22 333 4444\n55555", "stra\xC3\x9Fe ssx", "abc_d(e",
      "\xC2\xA0\xD9\xA3\xE2\x80\xA8x", "say \"hi\" and \"\xC3\xA9t\xC3\xA9\" end",
      "\"a\"b\"c\"\n\"d", "\"\"\"x", "a12b a1234567b axb\xC3\xA9b",
      "x5 15 555 \xE4\xB8\xAD5", "\"\xE0\"x\"\x80\"",
      "x=xxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxx", "a=b=c\nd=\n=e", "=\xC3\xA9=\x80",
      "ab12 ab 1 a=12x a=1x 12345 ab5\xC3\xA9",
      "0041;LATIN A;Lu;0;;N;x\n00E9;\xC3\xA9;Ll;;12;\n;;;",
    ]
    var bad = 0
    for (p, flags, takes) in cases:
      var took = false
      for s in subjects:
        for limit in [DefaultStepLimit, 1, 2, 3, 5, 8, 13, 21, 34]:
          if compare(p, flags, s, limit, bad):
            took = true
      if took != takes:
        echo p, " ", flags, ": takes the fast path: ", took
      check took == takes
    check bad == 0

  test "the next attempt's reset clears every span the wrapped form wrote":
    # The comparison above resets the context before each side, and a
    # match by the machine writes every slot, so neither notices a span
    # ``concatAnswerWrapped`` writes without ``noteCapWrite``: the next
    # attempt on the same context would report it.  Here one context runs
    # every start in turn, and each reset must leave every slot unset.
    privateAccess(MatchContext)
    const patterns = [
      "([a-z]+)=(\\d+)", "(\\w+)(\\d)", "\"(.*?)\"(\\w)", "(?<k>\\w+)=(?<v>\\w*)",
      "(?:(\\w+))=", "(x)(.*)",
    ]
    const subjects =
      ["ab=12 ab= =1", "abc123 x5", "\"a\"b \"c\" \"", "k=v k= =v", "abc=", "xyz x"]
    var written = 0
    for p in patterns:
      var r = re(p)
      let node = r.ast
      check node.kind == nkConcat and node.concatAnswer and node.concatWrapped
      let ctx = newMatchContext(r.captureCount)
      for s in subjects:
        resetForRegex(ctx, s, addr r, DefaultStepLimit, DefaultMaxRecursionDepth)
        for start in 0 .. s.len:
          resetForPosition(ctx, start, start)
          for i in 0 ..< ctx.captures.len:
            if ctx.captures[i] != UnsetSpan:
              echo p,
                " on ",
                s.escape,
                " from ",
                start,
                ": slot ",
                i,
                " left ",
                ctx.captures[i]
            check ctx.captures[i] == UnsetSpan
          discard concatAnswerWrapped(ctx, node)
          for i in 1 .. r.captureCount:
            if ctx.captures[i] != UnsetSpan:
              inc written
    # Pins that attempts left spans for the resets to clear.
    check written > 0

  test "a give-back reads the ends the run read":
    # ``concatRepEnds`` reads a greedy run's ends again three ways: an
    # ASCII byte by the body's set, a class's or type's character past
    # ASCII through ``wideEnd`` (the same ``WideMemo``), any other position
    # with ``leadLeafEnd``.  A release build trusts these to agree with
    # what the run read: a repetition that does not match again would
    # store -1 and read before the subject.  So ``wideEnd`` and
    # ``pastAsciiEnd`` are held to ``leadLeafEnd`` at every byte past
    # ASCII, stray and overlong ones included, the memo cold and then warm.
    privateAccess(MatchContext)
    const leaves = [
      "\\p{L}", "\\P{L}", "\\p{Han}", "\\p{Lu}", "[^a]", "[^\"]", "[\xC3\xA9]",
      "[\\x{80}-\\x{10FFFF}]", "\\w", "\\W", "\\d", "\\D", "\\s", "\\S", ".", "\\h",
      "\\X", "[[:alpha:]]", "[a-z\xC3\x80-\xC3\xBF]",
    ]
    const flagSets: seq[set[RegexFlag]] = @[
      {},
      {rfIgnoreCase},
      {rfIgnoreCase, rfIgnoreCaseAscii},
      {rfAsciiWord},
      {rfAsciiDigit, rfAsciiSpace, rfAsciiPosix},
      {rfMultiLine},
    ]
    const subjects = [
      "\xF0a\x80bc \xC3", "\xC0\x80\xC1\xBF\xE0\x80\x80\xF0\x80\x80\x80",
      "\xF5\xFF\xFE\xF8\x88\x80\x80\x80", "\xE4\xB8", "\xE4\xB8\xAD\xE6\x96\x87",
      "\xC3\x9F\xE1\xBA\x9E\xE2\x84\xAA\xC5\xBF", "\xF0\x9F\x98\x80\xF0\x9F",
      "\xED\xA0\x80\xED\xBF\xBF", "\xC2\xA0\xD9\xA3\xE2\x80\xA8\xEF\xBC\x91",
      "\xC3\x89t\xC3\xA9\xCC\x81", "\x80\xBF\xC2",
    ]
    var compared, memoed = 0
    for leaf in leaves:
      for flags in flagSets:
        var r = re(leaf & "+", flags)
        doAssert r.ast.kind == nkQuantifier
        let body = r.ast.quantBody
        let ctx = newMatchContext(r.captureCount)
        resetForRegex(ctx, "", addr r, DefaultStepLimit, DefaultMaxRecursionDepth)
        if not isSingleWayLeaf(ctx, body):
          continue
        # Past ``WideMemoAfter`` asks the memo is made; the subjects run
        # twice over so the warm pass reads answers the memo recorded.
        for round in 0 .. WideMemoAfter.int + 2:
          for s in subjects:
            resetForRegex(ctx, s, addr r, DefaultStepLimit, DefaultMaxRecursionDepth)
            let memo = wideMemoFor(ctx, body)
            if memo != nil:
              inc memoed
            for p in 0 ..< s.len:
              if s[p].uint8 < 0x80:
                continue
              ctx.pos = p
              let want = leadLeafEnd(ctx, body)
              let run = wideEnd(ctx, body, memo)
              ctx.pos = p
              let long = pastAsciiEnd(ctx, body)
              if run != want or long != want:
                echo leaf,
                  " ", flags, " on ", s.escape, " at ", p, ": run ", run, " long ",
                  long, " vs ", want
              check run == want
              check long == want
              inc compared
    check compared > 0
    # Pins that the warm pass read through a memo at all.
    check memoed > 0

  test "matchNode takes the fast path for the bench's sequences":
    privateAccess(MatchContext)
    proc peak(r: var Regex, viaMatchNode: bool): int =
      let ctx = newMatchContext(r.captureCount)
      resetForRegex(ctx, "abc d", addr r, DefaultStepLimit, DefaultMaxRecursionDepth)
      resetForPosition(ctx, 0, 0)
      ctx.choicesPeak = 0
      let found =
        if viaMatchNode:
          matchNode(ctx, r.ast)
        else:
          matchWithCont(ctx, r.ast, TrueCont)
      doAssert found
      ctx.choicesPeak

    for p in ["\\b(?!proc)\\w+\\b", "\\w++\\s"]:
      var r = re(p)
      check peak(r, viaMatchNode = true) == 0
      check peak(r, viaMatchNode = false) > 0

suite "a scan of a sole run read without the search":
  # ``scanNextSole`` reads a [SoleScan] pattern's matches itself, characters
  # past ASCII through the leaf's [WideMemo], and hands a call to the search
  # at a character no memo answers, before the memo is made, or where the
  # step limit could be reached.  Every scan here runs twice, once on a copy
  # of the pattern without the ``SoleScan``, from every start and under
  # small limits, and must yield the same matches and raise at the same call.
  type ScanRun = object
    spans: seq[(int, Span)]
    raised: bool
    hits: int

  proc scanAll(r: Regex, subject: string, start, stepLimit: int): ScanRun =
    privateAccess(MatchScanner)
    let ctx = newMatchContext(r.captureCount)
    var sc = initMatchScanner(subject, start, stepLimit = stepLimit)
    var m: Match
    try:
      while scanNext(sc, ctx, subject, r, m):
        result.spans.add (m.startChar, m.boundaries[0])
        if result.spans.len > subject.len + 2:
          break
    except RegexLimitError:
      result.raised = true
    result.hits = sc.soleHits

  proc compareScans(
      pattern: string, flags: set[RegexFlag], subjects: openArray[string]
  ): tuple[takes: bool, bad, hits: int] =
    let r = re(pattern, flags)
    result.takes = r.soleScan != nil
    var plain = r
    plain.setSoleScan(nil)
    for s in subjects:
      for limit in [DefaultStepLimit, 0, 1, 5, 13, 20, 41, 100]:
        for start in 0 .. s.len:
          let a = scanAll(r, s, start, limit)
          let b = scanAll(plain, s, start, limit)
          result.hits += a.hits
          if a.spans != b.spans or a.raised != b.raised:
            inc result.bad
            echo pattern,
              " on ", s.escape, " from ", start, " limit ", limit, ": ", a.spans,
              " raised ", a.raised, " vs ", b.spans, " raised ", b.raised

  proc asciiSubjects(): seq[string] =
    # Deterministic: runs of word bytes, digits, spaces and newlines, with a
    # byte past ASCII now and then, so hand-overs happen mid-scan too.
    var x = 0x2545F491'u32
    const pieces = ["a", "b", "Z", "1", "22", "_", " ", "  ", "\n", "\t", "-", "x"]
    for len in [0, 1, 2, 7, 15, 40]:
      for k in 0 ..< 6:
        var s = ""
        while s.len < len:
          x = x xor (x shl 13)
          x = x xor (x shr 17)
          x = x xor (x shl 5)
          if k == 5 and x mod 11 == 0:
            s.add (if x mod 2 == 0: "\xC3\xA9" else: "\x80")
          else:
            s.add pieces[int(x mod pieces.len.uint32)]
        result.add s

  test "the scan yields what the search yields":
    const cases: seq[(string, set[RegexFlag], bool)] = @[
      ("[^ \\n]+", {}, true),
      ("[0-9]+", {}, true),
      ("\\w+", {}, true),
      ("\\w{4,8}", {}, true),
      ("\\w{2,}", {}, true),
      ("\\w{1,2}", {}, true),
      ("\\d{3}", {}, true),
      ("\\s+", {}, true),
      ("\\W+", {}, true),
      ("[[:alpha:]]+", {}, true),
      ("\\p{L}+", {}, true),
      ("\\p{Han}+", {}, true),
      (".+", {}, true),
      (".+", {rfMultiLine}, true),
      ("[a-z]+", {rfIgnoreCaseAscii}, true),
      ("\\w+", {rfAsciiWord}, true),
      # Long enough to look for at once (``SoleScan.minRun``).
      ("[a-z]{5,}", {}, true),
      ("[a-z]{6,7}", {}, true),
      ("[^ ]{6,}", {}, true),
      ("\\w{6,}", {}, true),
      ("[0-9]{8,}", {}, true),
      # Too short for that where characters past ASCII are taken.
      ("[^ ]{5,}", {}, true),
      ("\\w{5,}", {}, true),
      # Not taken: empty matches, literals, clusters, newline sequences,
      # folds, a flag group at the root, find-longest, line mode, lazy and
      # possessive repeats.
      ("[a-z]*", {}, false),
      ("[a-z]{0,3}", {}, false),
      ("a+", {}, false),
      ("\\X+", {}, false),
      ("\\R+", {}, false),
      ("[a-z]+", {rfIgnoreCase}, false),
      ("(?i)k+", {}, false),
      ("\\w+", {rfFindLongest}, false),
      ("\\w+", {rfLineMode}, false),
      ("\\w+?", {}, false),
      ("\\w++", {}, false),
    ]
    for p in ["[a-z]{5,}", "[a-z]{6,7}", "[^ ]{6,}", "\\w{6,}", "[0-9]{8,}"]:
      check re(p).soleScan.minRun != nil
    for p in ["[^ ]{5,}", "\\w{5,}"]:
      check re(p).soleScan.minRun == nil
    var subjects = asciiSubjects()
    subjects.add [
      "", "abc def", "ab1 22 333 4444\n55555", "\xC3\xA9t\xC3\xA9 x",
      "\xE4\xB8\xADabc \xE4\xB8\xAD", "\xF0a\x80bc \xC3", "aaaaaaaaaa", "   \t x",
      "a\r\nb\n\nc", "abc abcdefg-abcdefghijklmnop 123 123456789\xC3\xA9 abcde",
    ]
    var bad = 0
    for (p, flags, takes) in cases:
      let (took, b, hits) = compareScans(p, flags, subjects)
      bad += b
      if took != takes:
        echo p, " ", flags, ": takes the scan: ", took
      check took == takes
      if takes:
        # The scan answered, rather than handing every call over.
        check hits > 0
    check bad == 0

  test "the bench's class runs take the scan":
    for p in ["[^ \\n]+", "[0-9]+", "\\w+", "[[:alpha:]]+", "\\w{4,8}", "\\p{L}+"]:
      check re(p).soleScan != nil

  test "past ASCII the scan stands down":
    privateAccess(MatchScanner)
    # A character of four bytes: no memo answers it.
    let r = re("\\w+")
    let subject = "\xF0\x9D\x90\x80a \xF0\x9D\x90\x80b c d e"
    let ctx = newMatchContext(r.captureCount)
    var sc = initMatchScanner(subject)
    var m: Match
    var n = 0
    while scanNext(sc, ctx, subject, r, m):
      inc n
    check n == 5
    check sc.soleOff
    check sc.soleMisses == 2

  test "one byte past ASCII at the top does not stand the scan down":
    # A byte-order mark, or one emoji in a header, hands the first call
    # over; the ASCII text after it is still read without the search.  Four
    # bytes, which no memo answers.
    privateAccess(MatchScanner)
    let r = re("\\w+")
    let subject = "\xF0\x9F\x98\x80a b c d e"
    let ctx = newMatchContext(r.captureCount)
    var sc = initMatchScanner(subject)
    var m: Match
    var n = 0
    while scanNext(sc, ctx, subject, r, m):
      inc n
    check n == 5
    check not sc.soleOff
    check sc.soleMisses == 1
    check sc.soleHits == 4

  test "past ASCII the scan reads the leaf's memo":
    # Characters of two and three bytes the search has met are answered
    # from the leaf's [WideMemo]: the memo is warmed by searches on the same
    # pattern first.  Subjects mix them with ASCII, four-byte characters,
    # stray bytes, truncated and overlong forms.
    const pieces = [
      "a", "Z", "1", " ", "\n", "-", "\xC3\xA9", "\xC3\x97", "\xE4\xB8\xAD",
      "\xE3\x81\x82", "\xE3\x80\x81", "\xE2\x80\x83", "\xCE\xB1", "\xF0\x9F\x98\x80",
      "\xF0\xA0\x80\x8B", "\x80", "\xC3", "\xE4\xB8", "\xC1\x81", "\xE0\x81\x81",
      "\xC3a", "\xFF",
    ]
    var x = 0x9E3779B9'u32
    var subjects: seq[string]
    for len in [3, 9, 24, 60]:
      for k in 0 ..< 8:
        var s = ""
        while s.len < len:
          x = x xor (x shl 13)
          x = x xor (x shr 17)
          x = x xor (x shl 5)
          # Mostly well-formed: the odd pieces only now and then.
          let i = int(x mod pieces.len.uint32)
          if i >= 13 and k < 6:
            s.add pieces[int(x mod 13)]
          else:
            s.add pieces[i]
        subjects.add s
    var warm = ""
    for p in pieces[0 ..< 13]:
      warm.add p
      warm.add p
      warm.add " "
    const cases: seq[(string, set[RegexFlag])] = @[
      ("\\w+", {}),
      ("\\W+", {}),
      ("\\p{L}+", {}),
      ("\\p{Han}+", {}),
      ("[^ \\n]+", {}),
      ("[^é]+", {}),
      ("[\\x{4E00}-\\x{9FFF}a-z]{2,3}", {}),
      ("\\w{2}", {}),
      ("\\s+", {}),
      (".+", {}),
      ("\\d+", {}),
    ]
    var bad = 0
    for (p, flags) in cases:
      var r = re(p, flags)
      check r.soleScan != nil
      # Warm the memo past ``WideMemoAfter`` asks.
      for i in 0 ..< 40:
        discard scanAll(r, warm, 0, DefaultStepLimit)
      check r.leafGates[r.soleScan.leaf].wide != nil
      var plain = r
      plain.setSoleScan(nil)
      var hits = 0
      for s in subjects:
        for limit in [DefaultStepLimit, 0, 5, 20, 41]:
          for start in 0 .. s.len:
            let a = scanAll(r, s, start, limit)
            let b = scanAll(plain, s, start, limit)
            hits += a.hits
            if a.spans != b.spans or a.raised != b.raised:
              inc bad
              echo p,
                " on ", s.escape, " from ", start, " limit ", limit, ": ", a.spans,
                " raised ", a.raised, " vs ", b.spans, " raised ", b.raised
      check hits > 0
    check bad == 0

  test "the scan's memo answers agree with the leaf on every BMP character":
    # The scan fills the memo through ``wideLeafHolds``; the engine then
    # reads every entry back, which outside release builds asserts against
    # its own answer, and both scans must yield the same matches.
    var subject = newStringOfCap(200_000)
    for c in 0x80 .. 0xFFFF:
      var buf: array[4, char]
      let n = utf8Encode(int32(c), buf)
      for i in 0 ..< n:
        subject.add buf[i]
      if c mod 7 == 0:
        subject.add ' '
    const cases: seq[(string, set[RegexFlag])] = @[
      ("\\w+", {}),
      ("\\W+", {}),
      ("\\w+", {rfAsciiWord}),
      ("\\W+", {rfAsciiWord}),
      ("\\d+", {}),
      ("\\D+", {}),
      ("\\d+", {rfAsciiDigit}),
      ("\\s+", {}),
      ("\\S+", {}),
      ("\\s+", {rfAsciiSpace}),
      ("\\h+", {}),
      ("\\H+", {}),
      (".+", {}),
      (".+", {rfMultiLine}),
      ("\\O+", {}),
      ("\\N+", {}),
      ("\\p{L}+", {}),
      ("\\P{L}+", {}),
      ("\\p{Han}+", {}),
      ("[^\\p{L}]+", {}),
      ("[[:alpha:]]+", {}),
      ("[[:^alpha:]]+", {}),
      ("[[:alpha:]]+", {rfAsciiPosix}),
      ("[\\p{Greek}\\d]+", {}),
      ("[^é中 ]+", {}),
      ("[\\x{100}-\\x{2FFF}]+", {}),
      ("[\\w&&[^\\p{Han}]]+", {}),
      ("[a-z\\p{Lu}]+", {rfIgnoreCaseAscii}),
    ]
    var bad = 0
    for (p, flags) in cases:
      var r = re(p, flags)
      check r.soleScan != nil
      if r.soleScan == nil:
        continue
      while not soleMemoAsk(r, r.soleScan.leaf, WideMemoAfter):
        discard
      var plain = r
      plain.setSoleScan(nil)
      let a = scanAll(r, subject, 0, DefaultStepLimit)
      let b = scanAll(plain, subject, 0, DefaultStepLimit)
      if a.spans != b.spans:
        inc bad
        echo p, " ", flags, ": ", a.spans.len, " vs ", b.spans.len, " matches"
      # ASCII-only leaves have no match here at all.
      check a.hits > 0 or b.spans.len == 0
    check bad == 0

  test "the scan makes the memo of a leaf the search never asks":
    # ``\d`` between runs is tested by the search's lead read, which keeps
    # no memo: the scan counts its own asks and makes the memo itself, and
    # its hand-overs before that do not stand it down.
    privateAccess(MatchScanner)
    let r = re("\\d+")
    var subject = ""
    for i in 0 ..< 100:
      subject.add "\xE4\xBB\x8A\xE6\x97\xA5" & $i & "\xE3\x80\x82"
    let ctx = newMatchContext(r.captureCount)
    var sc = initMatchScanner(subject)
    var m: Match
    var n = 0
    while scanNext(sc, ctx, subject, r, m):
      inc n
    check n == 100
    check r.leafGates[r.soleScan.leaf].wide != nil
    check not sc.soleOff
    check sc.soleMisses == 0
    check sc.soleHits > 60

  test "a scan's reads drop the region memo another search left":
    # A scan makes no promise until its first search, so its reads drop the
    # region memo another search on the context left, as that search would:
    # kept, it answered a later same-subject search from text rewritten in
    # place.  With and without a hand-over to the search in the scan.
    privateAccess(MatchScanner)
    let b = re("(?:[a-z][0-9])+")
    let a = re("[a-z]+")
    # A character of four bytes: the scan hands it over.
    for tail in ["", "\xF0\x9F\x98\x80"]:
      var s = newStringOfCap(64)
      s.add " aab!b2!2 x91b"
      s.add tail
      let ctx = newMatchContext(4)
      var m: Match
      discard searchIntoCtx(ctx, s, b, m)
      check m.boundaries[0] == Span(a: 5, b: 7)
      s[7] = 'a'
      var sc = initMatchScanner(s)
      var m2: Match
      while scanNext(sc, ctx, s, a, m2):
        discard
      check sc.started == (tail.len > 0)
      discard searchIntoCtx(ctx, s, b, m, sameSubject = true)
      check m.found
      check m.boundaries[0] == Span(a: 5, b: 9)

  test "a hand-over at the step limit's window keeps the scan":
    privateAccess(MatchScanner)
    let r = re("\\w+")
    let subject = repeat(' ', 40) & "ab cd ef gh"
    let ctx = newMatchContext(r.captureCount)
    var sc = initMatchScanner(subject, stepLimit = 100)
    var m: Match
    var n = 0
    while scanNext(sc, ctx, subject, r, m):
      inc n
    check n == 4
    check not sc.soleOff
    check sc.soleMisses == 0
    check sc.soleHits > 0

  test "a character past ASCII cut by the subject's end is a miss":
    # Cut by the subject's end, not only by the step limit's window: no
    # memo answers it, so the hand-over counts.
    privateAccess(MatchScanner)
    let r = re("\\w+")
    # The window ends at byte 8, inside the cut character at byte 7.
    let subject = "abcdefg\xE4\xBB"
    let ctx = newMatchContext(r.captureCount)
    var sc = initMatchScanner(subject, stepLimit = 4 + 4 * 8)
    var m: Match
    check scanNext(sc, ctx, subject, r, m)
    check m.boundaries[0] == Span(a: 0, b: 7)
    check sc.soleMisses == 1

  test "a character past ASCII cut by the step limit's window keeps the scan":
    # One the memo answers, cut only by the window: a plain hand-over, not
    # a character no memo answers.
    privateAccess(MatchScanner)
    let r = re("\\w+")
    var warm = ""
    for i in 0 .. 100:
      warm.add "\xC3\xA9\xC3\xA9 "
    for i in 0 .. 40:
      for m in findAll(warm, r):
        discard
    check r.leafGates[r.soleScan.leaf].wide != nil
    var subject = ""
    for i in 0 ..< 200:
      subject.add "abcdefg\xC3\xA9 "
    let ctx = newMatchContext(r.captureCount)
    var sc = initMatchScanner(subject, stepLimit = 4 + 4 * 9)
    var m: Match
    var n = 0
    while scanNext(sc, ctx, subject, r, m):
      inc n
    check n == 200
    check not sc.soleOff
    check sc.soleMisses == 0
