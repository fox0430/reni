import std/[unittest, strutils, options, unicode]

import ../reni
import ../reni/engine
import ../reni/types
import ../reni/unicode_utils
import ./helpers

# What a pattern answers; the invariants behind it are in
# ``test_engine_internals.nim`` and what the compiler's rewriting passes
# leave behind is in ``test_engine_passes.nim``; subroutine calls and
# recursion are in ``test_recursion.nim``; small repeats run as copies are in
# ``test_repeat_copies.nim``.  Keep them apart: ``refc`` allows
# 3500 module-level globals and a ``unittest`` body is module-level.

suite "Step 1: Literal matching":
  test "empty pattern matches empty string":
    let m = search("", re(""))
    check m.found
    check m.boundaries[0].a == 0
    check m.boundaries[0].b == 0

  test "empty pattern matches non-empty string at pos 0":
    let m = search("abc", re(""))
    check m.found
    check m.boundaries[0].a == 0
    check m.boundaries[0].b == 0

  test "single ASCII literal":
    let m = search("a", re("a"))
    check m.found
    check m.boundaries[0].a == 0
    check m.boundaries[0].b == 1

  test "single literal no match":
    let m = search("b", re("a"))
    check not m.found

  test "multi-char literal (concat)":
    let m = search("hello", re("hello"))
    check m.found
    check m.boundaries[0].a == 0
    check m.boundaries[0].b == 5

  test "literal match at non-zero position":
    let m = search("xxab", re("ab"))
    check m.found
    check m.boundaries[0].a == 2
    check m.boundaries[0].b == 4

  test "partial match does not succeed":
    let m = search("ab", re("abc"))
    check not m.found

  test "Unicode literal (2-byte UTF-8)":
    let m = search("\xC3\xA9", re("\xC3\xA9")) # é
    check m.found
    check m.boundaries[0].a == 0
    check m.boundaries[0].b == 2

  test "Unicode literal (3-byte UTF-8)":
    let m = search("a\xE3\x81\x82b", re("\xE3\x81\x82")) # あ
    check m.found
    check m.boundaries[0].a == 1
    check m.boundaries[0].b == 4

  test "escaped literal \\n":
    let m = search("a\nb", re("\\n"))
    check m.found
    check m.boundaries[0].a == 1
    check m.boundaries[0].b == 2

  test "escaped literal \\t":
    let m = search("\t", re("\\t"))
    check m.found
    check m.boundaries[0].a == 0
    check m.boundaries[0].b == 1

  test "no match in empty subject":
    let m = search("", re("a"))
    check not m.found

  test "leftmost match returned":
    let m = search("aXaX", re("a"))
    check m.found
    check m.boundaries[0].a == 0
    check m.boundaries[0].b == 1

suite "Step 2: Anchors":
  test "^ matches at start of string":
    let m = search("abc", re("^a"))
    check m.found
    check m.boundaries[0].a == 0
    check m.boundaries[0].b == 1

  test "^ does not match mid-string":
    let m = search("ba", re("^a"))
    check not m.found

  test "^ matches after newline (always multiline in Oniguruma)":
    let m = search("x\na", re("^a"))
    check m.found
    check m.boundaries[0].a == 2
    check m.boundaries[0].b == 3

  test "$ matches at end of string":
    let m = search("abc", re("c$"))
    check m.found
    check m.boundaries[0].a == 2
    check m.boundaries[0].b == 3

  test "$ matches before newline":
    let m = search("a\nb", re("a$"))
    check m.found
    check m.boundaries[0].a == 0
    check m.boundaries[0].b == 1

  test "\\A matches only at string begin":
    let m = search("a\na", re("\\Aa"))
    check m.found
    check m.boundaries[0].a == 0
    check m.boundaries[0].b == 1

  test "\\A does not match after newline":
    # \A should only match at absolute start, not after newline
    let m = search("\na", re("\\Aa"))
    check not m.found

  test "\\z matches at string end":
    let m = search("abc", re("c\\z"))
    check m.found
    check m.boundaries[0].a == 2
    check m.boundaries[0].b == 3

  test "\\z does not match before newline":
    let m = search("a\n", re("a\\z"))
    check not m.found

  test "\\Z matches at end":
    let m = search("abc", re("c\\Z"))
    check m.found
    check m.boundaries[0].a == 2
    check m.boundaries[0].b == 3

  test "\\Z matches before trailing newline":
    let m = search("a\n", re("a\\Z"))
    check m.found
    check m.boundaries[0].a == 0
    check m.boundaries[0].b == 1

  test "\\G matches at search start":
    let m = search("abc", re("\\Ga"))
    check m.found
    check m.boundaries[0].a == 0
    check m.boundaries[0].b == 1

  test "\\G does not match at non-start":
    # \G only matches at the position where the search started
    let m = search("ba", re("\\Ga"))
    check not m.found

  test "a { after an anchor that opens no interval is a literal":
    # As anywhere else in Oniguruma 6.9.10: the sassdoc grammar's
    # ``\G{(?:[^}*]|\*[^/}])+$`` compiles there.
    check search("{a", re("\\G{a")).matchSpan == 0 .. 2
    check not search("x{a", re("^{a")).found
    check search("{a", re("^{a")).matchSpan == 0 .. 2
    check search("a{", re("a\\b{")).matchSpan == 0 .. 2
    check search("a{g}", re("a\\b{g}")).matchSpan == 0 .. 4
    check search("{a", re("(?x)^ {a")).matchSpan == 0 .. 2
    check search("{}{,}", re("^{}{,}")).matchSpan == 0 .. 5
    check search("{A", re("(?i){a")).matchSpan == 0 .. 2
    check not search("{}", re("\\G{(?:[^}*]|\\*[^/}])+$")).found
    check search("{x", re("\\G{(?:[^}*]|\\*[^/}])+$")).matchSpan == 0 .. 2
    check search("{a", re("\\G(?#c){a")).matchSpan == 0 .. 2
    # An interval there is still an error, and so is any repeat that a
    # comment parts from the anchor.
    for pattern in [
      "^{2}", "^{2,3}", "^{,2}", "\\G{1}", "\\b{2,}", "(?x)^ {2}", "^(?#c){2}",
      "^(?#c)*", "^(?#c)(?#d)?", "$(?#c)+", "(?x)^ (?#c) {2}",
    ]:
      expect(RegexError):
        discard re(pattern)
    expect(RegexError):
      discard re("(?i){2}")
    check search("aa", re("a(?#c){2}")).matchSpan == 0 .. 2
    # A quote is a string to Oniguruma even when empty, so it takes the
    # repeat an anchor before it refuses, and the repeat repeats nothing.
    # A bare ``\E`` is nothing, as in PCRE2, which reni takes it from, so
    # ``^\E*`` is ``^*``, and ``(?:^\E)+`` is ``(?:^)+``: Oniguruma's ``\E``
    # is the letter E, which no reading of reni's matches.  ``(?)`` takes
    # none and parts no group (-119 in Oniguruma).
    check search("aab", re("^\\Q\\E?")).matchSpan == 0 .. 0
    check search("ab", re("\\b\\Q\\E{2}")).matchSpan == 0 .. 0
    for pattern in [
      "^\\E*", "\\b\\E{2}", "(?=a)\\E+", "^\\Q\\E\\E*", "^(?)+", "(?:^\\E)+",
      "(?:\\E^)+", "(?:^(?))+", "(?:(?)(?=a)\\E)*", "(?:^\\E|a)+",
    ]:
      check compileError(pattern).startsWith("target of repeat operator")

suite "Step 3: Dot and character types":
  test ". matches any char except newline":
    let m = search("a", re("."))
    check m.found
    check m.boundaries[0].a == 0
    check m.boundaries[0].b == 1

  test ". does not match newline by default":
    let m = search("\n", re("."))
    check not m.found

  test ". matches newline with (?m) flag":
    let m = search("\n", re("(?m)."))
    check m.found
    check m.boundaries[0].a == 0
    check m.boundaries[0].b == 1

  test ". matches Unicode rune":
    let m = search("\xE3\x81\x82", re(".")) # あ (3 bytes)
    check m.found
    check m.boundaries[0].a == 0
    check m.boundaries[0].b == 3

  test "\\w matches word character":
    let m = search("a", re("\\w"))
    check m.found

  test "\\w matches digit":
    let m = search("5", re("\\w"))
    check m.found

  test "\\w matches underscore":
    let m = search("_", re("\\w"))
    check m.found

  test "\\w does not match space":
    let m = search(" ", re("\\w"))
    check not m.found

  test "\\W matches non-word":
    let m = search(" ", re("\\W"))
    check m.found

  test "\\d matches digit":
    let m = search("7", re("\\d"))
    check m.found

  test "\\d does not match letter":
    let m = search("a", re("\\d"))
    check not m.found

  test "\\D matches non-digit":
    let m = search("a", re("\\D"))
    check m.found

  test "\\s matches space":
    let m = search(" ", re("\\s"))
    check m.found

  test "\\s matches tab":
    let m = search("\t", re("\\s"))
    check m.found

  test "\\S matches non-space":
    let m = search("a", re("\\S"))
    check m.found

  test "\\h matches hex digit":
    let m = search("f", re("\\h"))
    check m.found

  test "\\h does not match g":
    let m = search("g", re("\\h"))
    check not m.found

  test "\\H matches non-hex":
    let m = search("z", re("\\H"))
    check m.found

  test "case insensitive literal":
    let m = search("A", re("(?i)a"))
    check m.found
    check m.boundaries[0].a == 0
    check m.boundaries[0].b == 1

  test "case insensitive no match":
    let m = search("b", re("(?i)a"))
    check not m.found

suite "Step 4: Alternation and quantifiers":
  test "simple alternation a|b matches a":
    let m = search("a", re("a|b"))
    check m.found
    check m.boundaries[0].a == 0
    check m.boundaries[0].b == 1

  test "simple alternation a|b matches b":
    let m = search("b", re("a|b"))
    check m.found
    check m.boundaries[0].a == 0
    check m.boundaries[0].b == 1

  test "alternation with concat":
    let m = search("cd", re("ab|cd"))
    check m.found
    check m.boundaries[0].a == 0
    check m.boundaries[0].b == 2

  test "alternation backtracks with continuation":
    # (?:a|ab)c — first alt 'a' matches but 'c' fails, must backtrack to 'ab'
    let m = search("abc", re("(?:a|ab)c"))
    check m.found
    check m.boundaries[0].a == 0
    check m.boundaries[0].b == 3

  test "greedy * matches zero":
    let m = search("b", re("a*b"))
    check m.found
    check m.boundaries[0].a == 0
    check m.boundaries[0].b == 1

  test "greedy * matches many":
    let m = search("aaab", re("a*b"))
    check m.found
    check m.boundaries[0].a == 0
    check m.boundaries[0].b == 4

  test "greedy + matches one":
    let m = search("ab", re("a+b"))
    check m.found
    check m.boundaries[0].a == 0
    check m.boundaries[0].b == 2

  test "greedy + fails on zero":
    let m = search("b", re("a+b"))
    check not m.found

  test "greedy ? matches zero":
    let m = search("b", re("a?b"))
    check m.found
    check m.boundaries[0].a == 0
    check m.boundaries[0].b == 1

  test "greedy ? matches one":
    let m = search("ab", re("a?b"))
    check m.found
    check m.boundaries[0].a == 0
    check m.boundaries[0].b == 2

  test "greedy {2,3}":
    let m = search("xaaay", re("a{2,3}"))
    check m.found
    check m.boundaries[0].a == 1
    check m.boundaries[0].b == 4 # greedy matches 3

  test "greedy * backtracks":
    # a*a matches "aaa" — greedy * takes 2, last a matches 3rd
    let m = search("aaa", re("a*a"))
    check m.found
    check m.boundaries[0].a == 0
    check m.boundaries[0].b == 3

  test "lazy *? matches minimal":
    let m = search("aaab", re("a*?b"))
    check m.found
    check m.boundaries[0].a == 0
    check m.boundaries[0].b == 4

  test "lazy +? matches one":
    let m = search("aaab", re("a+?"))
    check m.found
    check m.boundaries[0].a == 0
    check m.boundaries[0].b == 1

  test "possessive *+ no backtrack":
    # a*+a can never match because *+ won't give back
    let m = search("aaa", re("a*+a"))
    check not m.found

  test "possessive ++ no backtrack":
    let m = search("aaa", re("a++a"))
    check not m.found

  test "possessive quantifier rolls back a failed iteration's \\K":
    # The last iteration matches \K and then fails, so its match-start move has
    # to be undone: /(?:\Ka)*+/ matches "a" at 0..1, not 1..1.
    let m = search("a", re("(?:\\Ka)*+"))
    check m.found
    check m.boundaries[0] == 0 .. 1

  test "possessive quantifier rolls back a failed iteration's captures":
    # Iteration 2 captures "b" at 2..3 before failing on [^a]; group 1 must keep
    # the value written by iteration 1.
    let m = search("abb", re("(?:\\K([ab])[^a])*+"))
    check m.found
    check m.boundaries[0] == 0 .. 2
    check m.boundaries[1] == 0 .. 1

  test "dot star greedy":
    let m = search("abc", re(".*"))
    check m.found
    check m.boundaries[0].a == 0
    check m.boundaries[0].b == 3

  test "alternation in quantifier backtracks body":
    # (a|ab)*c on "aabc": need rep1=a, rep2=ab, then c
    let m = search("aabc", re("(?:a|ab)*c"))
    check m.found
    check m.boundaries[0].a == 0
    check m.boundaries[0].b == 4

  test "nested quantifiers":
    let m = search("aabb", re("(?:a+b+)+"))
    check m.found
    check m.boundaries[0].a == 0
    check m.boundaries[0].b == 4

  test "quantifier chaining ?{2} on empty":
    let m = search("", re("(?:ab)?{2}"))
    check m.found
    check m.boundaries[0].a == 0
    check m.boundaries[0].b == 0

  test "quantifier chaining ?{2} on content":
    let m = search("ababa", re("(?:ab)?{2}"))
    check m.found
    check m.boundaries[0].a == 0
    check m.boundaries[0].b == 4

  test "quantifier chaining *{0}":
    let m = search("ababa", re("(?:ab)*{0}"))
    check m.found
    check m.boundaries[0].a == 0
    check m.boundaries[0].b == 0

  test "inverted range {3,2} greedy":
    # Oniguruma: {3,2} = {0,3}
    let m = search("aaab", re("a{3,2}b"))
    check m.found
    check m.boundaries[0].a == 0
    check m.boundaries[0].b == 4

  test "inverted range {3,2} matches fewer":
    let m = search("aab", re("a{3,2}b"))
    check m.found
    check m.boundaries[0].a == 0
    check m.boundaries[0].b == 3

  test "inverted range {3,2}? lazy on empty":
    let m = search("", re("a{3,2}?"))
    check m.found
    check m.boundaries[0].a == 0
    check m.boundaries[0].b == 0

  test "inverted range {2,0} requires nothing":
    # The bounds swap leaves ``{0,2}``, so ``x`` need not appear: the
    # required-byte quick reject must not treat it as mandatory.
    let m = search("y", re("x{2,0}y"))
    check m.found
    check m.matchSpan == 0 .. 1
    let m2 = search("zy", re("x{2,0}y"))
    check m2.found
    check m2.matchSpan == 1 .. 2
    let m3 = search("", re("x{2,0}"))
    check m3.found
    check m3.matchSpan == 0 .. 0

  test "scoped flag group with alternation and continuation":
    # (?i:a|ab)c on "ABc" — case insensitive body, case sensitive continuation
    let m = search("ABc", re("(?i:a|ab)c"))
    check m.found
    check m.boundaries[0].a == 0
    check m.boundaries[0].b == 3

  test "scoped flag does not leak to continuation":
    # (?i:a)B should match "aB" but not "ab" (B is case sensitive)
    let m1 = search("aB", re("(?i:a)B"))
    check m1.found
    let m2 = search("ab", re("(?i:a)B"))
    check not m2.found

suite "Step 5: Character classes":
  test "[abc] matches single char":
    let m = search("b", re("[abc]"))
    check m.found
    check m.boundaries[0].a == 0
    check m.boundaries[0].b == 1

  test "[abc] no match":
    let m = search("d", re("[abc]"))
    check not m.found

  test "[a-z] range":
    let m = search("m", re("[a-z]"))
    check m.found

  test "[a-z] range no match":
    let m = search("M", re("[a-z]"))
    check not m.found

  test "[^abc] negated":
    let m = search("d", re("[^abc]"))
    check m.found

  test "[^abc] negated no match":
    let m = search("a", re("[^abc]"))
    check not m.found

  test "[\\w] char type in class":
    let m = search("a", re("[\\w]"))
    check m.found

  test "[\\d] digit in class":
    let m = search("5", re("[\\d]"))
    check m.found

  test "[:alpha:] POSIX class":
    let m = search("z", re("[[:alpha:]]"))
    check m.found

  test "[:alpha:] POSIX no match digit":
    let m = search("5", re("[[:alpha:]]"))
    check not m.found

  test "[:^alpha:] negated POSIX":
    let m = search("5", re("[[:^alpha:]]"))
    check m.found

  test "case insensitive char class":
    let m = search("A", re("(?i)[a-z]"))
    check m.found

  test "\\p{L} unicode property as char class":
    let m = search("a", re("\\p{L}"))
    check m.found

  test "\\P{L} negated unicode property":
    let m = search("5", re("\\P{L}"))
    check m.found

  test "&& intersection matches consonant":
    let m = search("b", re("[a-z&&[^aeiou]]"))
    check m.found

  test "&& intersection rejects vowel":
    let m = search("a", re("[a-z&&[^aeiou]]"))
    check not m.found

  test "&& intersection with outer negation":
    # [^[^abc]&&[^cde]] = NOT(NOT{a,b,c} AND NOT{c,d,e}) = {a,b,c,d,e}
    let m = search("e", re("[^[^abc]&&[^cde]]"))
    check m.found

  test "&& intersection with outer negation rejects":
    let m = search("f", re("[^[^abc]&&[^cde]]"))
    check not m.found

  test "a \\p that names no category is the letter":
    # As in every Oniguruma release, VS Code's log grammar's
    # ``(?<=^[\s\d\p]*)\bV\b`` included; master would reject it.  ``\pL`` and
    # the other category letters stay properties, as there.
    check search("1 p V", re("(?<=^[\\s\\d\\p]*)\\bV\\b")).matchSpan == 4 .. 5
    check not search("1 q V", re("(?<=^[\\s\\d\\p]*)\\bV\\b")).found
    check search("\\p", re("[\\p]")).matchSpan == 1 .. 2
    check search("xP", re("[\\P]")).matchSpan == 1 .. 2
    check search("xpQ", re("\\pQ")).matchSpan == 1 .. 3
    check search("U", re("[\\pU]")).matchSpan == 0 .. 1
    check search("pp", re("\\p+")).matchSpan == 0 .. 2
    check search("P", re("(?i)\\p")).matchSpan == 0 .. 1
    check search("z", re("[\\p-z]")).matchSpan == 0 .. 1
    check not search("o", re("[\\p-z]")).found
    check search("m", re("[a-\\p]")).matchSpan == 0 .. 1
    check search("a", re("[^\\p]")).matchSpan == 0 .. 1
    check not search("p", re("[^\\p]")).found
    check search("é", re("\\pL")).matchSpan == 0 .. 2
    check not search("é", re("[\\PL]")).found
    for pattern in ["\\p{", "\\p{L", "[\\p{]", "\\p{}"]:
      expect(RegexError):
        discard re(pattern)

suite "Step 6: Capture groups":
  test "simple capture":
    let m = search("abc", re("(a)bc"))
    check m.found
    check m.boundaries[0].a == 0
    check m.boundaries[0].b == 3
    check m.boundaries[1].a == 0
    check m.boundaries[1].b == 1

  test "multiple captures":
    let m = search("abc", re("(a)(b)(c)"))
    check m.found
    check m.boundaries[1].a == 0
    check m.boundaries[1].b == 1
    check m.boundaries[2].a == 1
    check m.boundaries[2].b == 2
    check m.boundaries[3].a == 2
    check m.boundaries[3].b == 3

  test "nested capture":
    let m = search("abc", re("(a(b)c)"))
    check m.found
    check m.boundaries[1].a == 0
    check m.boundaries[1].b == 3
    check m.boundaries[2].a == 1
    check m.boundaries[2].b == 2

  test "capture with quantifier":
    let m = search("aab", re("(a)+b"))
    check m.found
    check m.boundaries[0].a == 0
    check m.boundaries[0].b == 3
    # Last capture
    check m.boundaries[1].a == 1
    check m.boundaries[1].b == 2

  test "named capture":
    let m = search("abc", re("(?<x>a)bc"))
    check m.found
    check m.boundaries[1].a == 0
    check m.boundaries[1].b == 1

  test "non-capturing group does not create capture":
    let m = search("abc", re("(?:a)bc"))
    check m.found
    check m.boundaries.len == 1 # only overall match

suite "Step 7: Backreferences":
  test "simple backref \\1":
    let m = search("aa", re("(a)\\1"))
    check m.found
    check m.boundaries[0].a == 0
    check m.boundaries[0].b == 2

  test "backref no match":
    let m = search("ab", re("(a)\\1"))
    check not m.found

  test "backref multi-char":
    let m = search("abcabc", re("(abc)\\1"))
    check m.found
    check m.boundaries[0].a == 0
    check m.boundaries[0].b == 6

  test "case insensitive backref":
    let m = search("aA", re("(?i)(a)\\1"))
    check m.found

suite "Step 8: Word boundary":
  test "\\b at word start":
    let m = search("hello world", re("\\bworld"))
    check m.found
    check m.boundaries[0].a == 6
    check m.boundaries[0].b == 11

  test "\\b at word end":
    let m = search("hello world", re("hello\\b"))
    check m.found
    check m.boundaries[0].a == 0
    check m.boundaries[0].b == 5

  test "\\b at string start":
    let m = search("hello", re("\\bhello"))
    check m.found

  test "\\b at string end":
    let m = search("hello", re("hello\\b"))
    check m.found

  test "\\B inside word":
    let m = search("hello", re("h\\Bello"))
    check m.found

  test "\\B fails at word boundary":
    let m = search("hello world", re("hello\\Bworld"))
    check not m.found

suite "Steps 10-11: Atomic, lookaround":
  test "atomic group no backtrack":
    let m = search("aaa", re("(?>a+)a"))
    check not m.found

  test "positive lookahead":
    let m = search("foobar", re("foo(?=bar)"))
    check m.found
    check m.boundaries[0].a == 0
    check m.boundaries[0].b == 3 # only "foo", not "foobar"

  test "negative lookahead":
    let m = search("foobar", re("foo(?!baz)"))
    check m.found

  test "negative lookahead fails":
    let m = search("foobar", re("foo(?!bar)"))
    check not m.found

  test "positive lookbehind":
    let m = search("foobar", re("(?<=foo)bar"))
    check m.found
    check m.boundaries[0].a == 3
    check m.boundaries[0].b == 6

  test "negative lookbehind":
    let m = search("foobar", re("(?<!baz)bar"))
    check m.found

  test "negative lookbehind fails":
    let m = search("foobar", re("(?<!foo)bar"))
    check not m.found

  test "variable-length lookbehind with alternation":
    let m = search("abcdef", re("(?<=ab|abc|abcd)ef"))
    check m.found
    check m.boundaries[0] == 4 .. 6

  test "lookbehind with quantifier":
    let m = search("abbbz", re("(?<=a.*\\w)z"))
    check m.found
    check m.boundaries[0] == 4 .. 5

  test "a look-around repeats inside a group":
    # Oniguruma repeats no look-around (-114), but it does repeat a capture
    # group around one, and an alternation whose branch holds one in a
    # sequence.  These are the PCRE2 suite's repeated assertions so spelled,
    # with PCRE2's answers for the originals, groups one further on; libonig
    # 6.9.10 agrees on all but the conditional, whose ``(?(?=`` it does not
    # read (-113).
    check search("xyz", re("((?=abc)){0}xyz")).matchSpan == 0 .. 3
    check not search("xyz", re("((?=abc)){1}xyz")).found
    check search("aaaaa", re("^((?!a)){0}\\w+")).matchSpan == 0 .. 5
    var m = search("ab", re("((?=(a)))?."))
    check m.matchSpan == 0 .. 1
    check m.boundaries[2] == 0 .. 1
    check search("bc", re("((?=(a)))?.")).boundaries[2] == UnsetSpan
    m = search("ab", re("((?=(a)))??."))
    check m.matchSpan == 0 .. 1
    check m.boundaries[2] == UnsetSpan
    m = search("abcxyz", re("((?<=(abc)))?xyz"))
    check m.matchSpan == 3 .. 6
    check m.boundaries[2] == 0 .. 3
    m = search("pqrxyz", re("((?<=(abc)))?xyz"))
    check m.matchSpan == 3 .. 6
    check m.boundaries[2] == UnsetSpan
    # The look-ahead branch matches empty before ``b``, which ends the repeat
    # there unless ``\z`` sends it on through ``.``.
    m = search("abc", re("(?:a|((?=b))|.)*"))
    check m.matchSpan == 0 .. 1
    check m.boundaries[1] == 1 .. 1
    check search("abc", re("(?:a|(?=b)(?:)|.)*")).matchSpan == 0 .. 1
    check search("abc", re("(?:a|((?=b))|.)*\\z")).matchSpan == 0 .. 3
    let cond = re("(?(?=0)((?=00))?00765|(?!3).56)")
    check search("00765", cond).matchSpan == 0 .. 5
    check search("456", cond).matchSpan == 0 .. 3
    check not search("356", cond).found

suite "Isolated flags and chaining":
  test "isolated flag across alternation":
    let m = search("aC", re("a(?i)b|c"))
    check m.found
    check m.boundaries[0] == 0 .. 2

  test "isolated flag in second branch":
    let m = search("cB", re("c(?i)a|b"))
    check m.found
    check m.boundaries[0] == 0 .. 2

  test "case-insensitive range with resolveCaseFold":
    let m = search("D", re("(?i:[A-c])"))
    check m.found

  test "\\p{^Word} negated property":
    let m = search(" ", re("\\p{^Word}"))
    check m.found

  test "(?P) restricts \\p{Word} to ASCII":
    let m = search("\xe3\x81\x82", re("(?P:\\p{Word})")) # hiragana 'a'
    check not m.found

  test "forward reference in backref":
    let m = search("zaaa", re("(?:(?:\\1|z)(a))+$"))
    check m.found
    check m.boundaries[0] == 0 .. 4

  test "octal escape fallback for multi-digit":
    let m = search("\x0F", re("\\17"))
    check m.found

  test "quantifier chaining {n}?":
    let m = search("aa", re("a{3}?"))
    check m.found
    check m.boundaries[0] == 0 .. 0 # (a{3})? lazy = 0 reps

  test "quantifier chaining {n}+":
    let m = search("aaaaaa", re("a{3}+"))
    check m.found
    check m.boundaries[0] == 0 .. 6 # (a{3})+ = 2 reps

  test "POSIX punct matches $":
    let m = search("$", re("[[:punct:]]"))
    check m.found

  test "multi-codepoint hex escape":
    let m = search("\x0A/", re("\\x{000A 002f}"))
    check m.found
    check m.boundaries[0] == 0 .. 2

  test "multi-codepoint hex in char class":
    let m = search("\x0A", re("[\\x{000A 002f}]"))
    check m.found

  test "multi-codepoint hex range in char class":
    let m = search("5", re("[\\x{0030-0039}]"))
    check m.found

  test "\\x{HHHH} dash without endpoint is error":
    expect(RegexError):
      discard re("[\\x{0030 - }]")

  test "multi-codepoint octal escape":
    let m = search("BC", re("\\o{102 103}"))
    check m.found
    check m.boundaries[0] == 0 .. 2

  test "POSIX class fallback for [[:upper]]":
    let m1 = search("A", re("[[:upper]]"))
    check not m1.found # not valid POSIX, [[:upper]] = nested CC containing :,u,p,p,e,r
    let m2 = search(":", re("[[:upper]]"))
    check m2.found

  test "{,} treated as literal":
    let m = search("ab{,}", re("(?:ab){,}"))
    check m.found
    check m.boundaries[0] == 0 .. 5

  test "\\c\\\\ control escape":
    let m = search("\x1C", re("\\c\\\\"))
    check m.found

  test "\\p{InBasicLatin} block property":
    let m = search("A", re("\\p{InBasicLatin}"))
    check m.found

  test "\\p{Inherited} script property":
    # Inherited starts like a block name ("In..."), but it is a script.
    let m = search("\u0301", re("\\p{Inherited}"))
    check m.found
    check not search("a", re("\\p{Inherited}")).found

  test "\\p{InHiragana} block wins over the Hiragana script":
    # U+3099 lives in the Hiragana block but belongs to the Inherited script.
    check search("\u3099", re("\\p{InHiragana}")).found
    check not search("\u3099", re("\\p{Hiragana}")).found
    check search("\u3042", re("\\p{Hiragana}")).found

  test "every property name Oniguruma knows":
    # Binary properties, scripts by either name, long category names, and
    # spellings that differ in case, `_`, `-` or ` `.  A LaTeX grammar's
    # ``[\p{Alphabetic}\p{Number}:.]+`` used to match nothing.
    check search("x \u00e9t\u00e9:2 y", re("[\\p{Alphabetic}\\p{Number}:.]+")).matchSpan ==
      0 .. 1
    check search(" \u00e9t\u00e9:2 y", re("[\\p{Alphabetic}\\p{Number}:.]+")).matchSpan ==
      1 .. 8
    for (pattern, yes, no) in [
      ("\\p{Alphabetic}", "\u00e9", "1"),
      ("\\p{Alpha}", "\u00e9", "1"),
      ("\\p{Uppercase}", "\u2160", "a"),
      ("\\p{Math}", "+", "a"),
      ("\\p{ID_Start}", "\u6f22", "1"),
      ("\\p{IDS}", "a", "-"),
      ("\\p{Hex_Digit}", "\uff21", "g"),
      ("\\p{Dash}", "-", "+"),
      ("\\p{White_Space}", "\u3000", "a"),
      ("\\p{Emoji_Presentation}", "\u{1F600}", "#"),
      ("\\p{InCB}", "\u094d", "a"),
      # Oniguruma's generator folds the ranges below the last Linker away.
      ("\\p{InCB}", "\u{E0100}", "\u0300"),
      # The last Linker is U+11F42 in UCD 17, so U+0D57 is folded away too;
      # libonig 6.9.10, on UCD 16, still has it.
      ("\\p{InCB}", "\u{11F42}", "\u0d57"),
      ("\\p{Latn}", "a", "\u03b1"),
      ("\\p{Hira}", "\u3042", "\u30a2"),
      ("\\p{Anatolian_Hieroglyphs}", "\u{14400}", "a"),
      ("\\p{Zyyy}", "1", "a"),
      ("\\p{Unknown}", "\u0378", "a"),
      ("\\p{LowercaseLetter}", "a", "A"),
      ("\\p{lowercase-letter}", "a", "A"),
      ("\\p{Lowercase Letter}", "a", "A"),
      ("\\p{LC}", "A", "\u02b0"),
      ("\\p{Cased_Letter}", "A", "\u02b0"),
      ("\\p{Combining_Mark}", "\u0301", "a"),
      ("\\p{Assigned}", "a", "\u0378"),
      ("\\p{NEWLINE}", "\n", "\r"),
      ("\\p{In_Basic_Latin}", "a", "\u00e9"),
      ("\\p{In_No_Block}", "\u2fe0", "a"),
      ("\\P{Alphabetic}", "1", "a"),
      ("\\p{^Latin}", "1", "a"),
      ("\\p{^ Latin}", "1", "a"),
      ("\\p{ Latin }", "a", "1"),
      ("[\\p{Latn}]", "a", "\u03b1"),
      ("[^\\p{Alphabetic}]", "1", "a"),
    ]:
      check search(yes, re(pattern)).found
      check not search(no, re(pattern)).found

  test "an ASCII option restricts only the POSIX names":
    # Oniguruma narrows the ctypes, not the properties with the same members.
    check not search("\u0085", re("(?S)\\p{Space}")).found
    check search("\u0085", re("(?S)\\p{White_Space}")).found
    check not search("\u00e9", re("(?P)\\p{Alpha}")).found
    check search("\u00e9", re("(?P)\\p{Alphabetic}")).found
    check search("\uff21", re("(?P)\\p{Hex_Digit}")).found

  test "\\p{PosixPunct}":
    let m = search("$", re("\\p{PosixPunct}"))
    check m.found

  test "(*FAIL) always fails":
    let m = search("abc", re("(*FAIL)"))
    check not m.found

  test "codepoint > 0x10FFFF errors":
    var raised = false
    try:
      discard re("\\x{7fffffff}")
    except RegexError:
      raised = true
    check raised

suite "ReDoS protection (stepLimit)":
  test "stepLimit triggers on catastrophic backtracking":
    # The ``b`` is there, so the search cannot refuse the subject up front;
    # the ``!`` keeps every attempt from reaching it.
    let r = re("(a+)+b")
    var raised = false
    try:
      discard search("aaaaaaaaaaaaaaaaaa!b", r, stepLimit = 10_000)
    except RegexLimitError:
      raised = true
    check raised

  test "stepLimit=0 means unlimited":
    let r = re("a+")
    let m = search("aaaa", r, stepLimit = 0)
    check m.found

  test "normal match within stepLimit succeeds":
    let r = re("(a+)b")
    let m = search("aaab", r, stepLimit = 10_000)
    check m.found
    check m.boundaries[0] == 0 .. 4

  test "default stepLimit prevents ReDoS":
    let r = re("(a+)+b")
    expect RegexLimitError:
      discard search("a".repeat(100) & "!b", r)

  test "a subject without a required literal is refused before any step":
    # Every match holds a ``b``, so none is found without trying a position.
    # libonig takes the leading ``a`` as its search hint instead and gives up
    # here (ONIGERR_RETRY_LIMIT_IN_MATCH_OVER); there is no match to give up on.
    let m = search("a".repeat(100), re("(a+)+b"), stepLimit = 100)
    check not m.found

  test "explicit unlimited stepLimit":
    let m = search("aab", re("(a+)+b"), stepLimit = 0)
    check m.found

  test "the limit bounds each start position, not the search":
    # Every attempt is cheap, but their steps sum past the limit.  Oniguruma,
    # which also limits each position, finds no match, and the per-byte
    # budget covers the sum.
    var subject = ""
    for i in 0 ..< 2_000:
      subject.add "w" & $i & " "
    let r = re("(\\w+)\\s+\\1\\b")
    check not search(subject, r, stepLimit = 100).found
    check not searchBackward(subject, r, stepLimit = 100).found
    var found = 0
    for _ in findAll(subject, r, stepLimit = 100):
      inc found
    check found == 0
    # One attempt over the limit still raises.  No literal follows the
    # repeat, so no required-byte check can refuse the subject first.
    expect RegexLimitError:
      discard search(subject & "a".repeat(20), re("(a+)+\\d"), stepLimit = 100)

  test "a search's work stays linear in the subject":
    # Each attempt runs to the end of the subject and back, at most 80,000
    # steps, so the search costs quadratic time: 12 s here with no bound on
    # the search as a whole.  The search's budget stops it after about a
    # million steps.  The limit is spelled out because the default lets each
    # search run ten times as long; below one attempt, the attempt's own limit
    # would raise instead of the budget.  The ``!`` the subject ends with is
    # what the presence test looks for, so it lets the search through, and
    # no digit ever follows it.
    const limit = 1_000_000
    let subject = "a".repeat(20_000) & "!"
    # ``(?:\w|b)*?``: the alternation keeps the bytes from deciding the
    # start (``Regex.leadChain``); ``\w*?[!?]\d`` is refused by them below.
    for pattern in ["(?:a|b)*[!?]\\d", "(?:a|ab)*?[!?]\\d", "(?:\\w|b)*?[!?]\\d"]:
      checkpoint pattern
      expect RegexLimitError:
        discard search(subject, re(pattern), stepLimit = limit)
      expect RegexLimitError:
        discard searchBackward(subject, re(pattern), stepLimit = limit)
      # A single attempt is bounded by the limit alone, and fits in it.
      check not matchAt(subject, re(pattern), 0, stepLimit = limit).found
    # Every match begins with a run of ``\w``, then ``!`` or ``?``, then a
    # digit, which the bytes decide before any attempt: each start is refused
    # by one walk, and the walk passes the whole run.
    check not search(subject, re("\\w*?[!?]\\d"), stepLimit = limit).found

suite "search with start position":
  test "search from middle of string":
    let r = re("\\d+")
    let m = search("abc123def456", r, start = 6)
    check m.found
    check m.boundaries[0] == 9 .. 12

  test "search from position 0 (default)":
    let r = re("\\d+")
    let m = search("abc123def456", r)
    check m.found
    check m.boundaries[0] == 3 .. 6

  test "search past all matches":
    let r = re("a")
    let m = search("aaa", r, start = 3)
    check not m.found

  test "continuing search after match":
    let r = re("[a-z]+")
    let m1 = search("abc def ghi", r)
    check m1.found
    check m1.boundaries[0] == 0 .. 3
    let m2 = search("abc def ghi", r, start = m1.boundaries[0].b)
    check m2.found
    check m2.boundaries[0] == 4 .. 7

suite "matchAt (position-anchored matching)":
  test "match at correct position":
    let r = re("\\d+")
    let m = matchAt("abc123def", r, pos = 3)
    check m.found
    check m.boundaries[0] == 3 .. 6

  test "no match at wrong position":
    let r = re("\\d+")
    let m = matchAt("abc123def", r, pos = 0)
    check not m.found

  test "match at position 0":
    let r = re("abc")
    let m = matchAt("abcdef", r, pos = 0)
    check m.found
    check m.boundaries[0] == 0 .. 3

  test "\\G anchor works with matchAt":
    let r = re("\\Gabc")
    let m = matchAt("xyzabc", r, pos = 3)
    check m.found
    check m.boundaries[0] == 3 .. 6

  test "captures work with matchAt":
    let r = re("(\\w+)=(\\w+)")
    let m = matchAt("  key=val", r, pos = 2)
    check m.found
    check captureText(m, 1, "  key=val") == some("key")
    check captureText(m, 2, "  key=val") == some("val")

  test "zero-width match at position":
    let r = re("(?=abc)")
    let m = matchAt("abc", r, pos = 0)
    check m.found
    check m.boundaries[0] == 0 .. 0

suite "captureText":
  test "basic capture":
    let r = re("(\\w+)@(\\w+)")
    let m = search("user@host", r)
    check captureText(m, 0, "user@host") == some("user@host")
    check captureText(m, 1, "user@host") == some("user")
    check captureText(m, 2, "user@host") == some("host")

  test "uncaptured group returns none":
    let r = re("(a)|(b)")
    let m = search("b", r)
    check m.found
    check captureText(m, 1, "b") == none(string) # group 1 not captured
    check captureText(m, 2, "b") == some("b")

  test "out of range returns none":
    let r = re("abc")
    let m = search("abc", r)
    check captureText(m, 99, "abc") == none(string)

  test "no match returns none":
    let m = Match(found: false)
    check captureText(m, 0, "abc") == none(string)

suite "captureByName":
  test "named capture":
    let r = re("(?<user>\\w+)@(?<host>\\w+)")
    let m = search("admin@server", r)
    check captureText(m, "user", "admin@server", r) == some("admin")
    check captureText(m, "host", "admin@server", r) == some("server")

  test "unknown name returns none":
    let r = re("(?<x>abc)")
    let m = search("abc", r)
    check captureText(m, "y", "abc", r) == none(string)

  test "captureIndex":
    let r = re("(?<first>\\w+) (?<second>\\w+)")
    check captureIndex(r, "first") == 1
    check captureIndex(r, "second") == 2
    check captureIndex(r, "third") == -1

suite "findAll":
  test "basic findAll":
    let r = re("\\d+")
    var matches: seq[string]
    for m in findAll("a1b22c333", r):
      matches.add captureText(m, 0, "a1b22c333").get("")
    check matches == @["1", "22", "333"]

  test "zero-width matches advance":
    let r = re("")
    var count = 0
    for m in findAll("ab", r):
      inc count
    check count == 3 # before a, before b, after b

  test "no matches":
    let r = re("\\d")
    var count = 0
    for m in findAll("abc", r):
      inc count
    check count == 0

  test "overlapping avoided":
    let r = re("aba")
    var matches: seq[Span]
    for m in findAll("abababa", r):
      matches.add m.boundaries[0]
    check matches == @[span(0, 3), span(4, 7)]

suite "replace":
  test "basic replace all":
    check replace("abc123def456", re("\\d+"), "N") == "abcNdefN"

  test "replace with backreference":
    check replace("2024-03-27", re("(\\d{4})-(\\d{2})-(\\d{2})"), "$3/$2/$1") ==
      "27/03/2024"

  test "replace $0 (whole match)":
    check replace("hello", re("\\w+"), "[$0]") == "[hello]"

  test "replace $$ literal dollar":
    check replace("100", re("\\d+"), "$$$$") == "$$"

  test "replace with count limit":
    check replace("aaa", re("a"), "b", count = 2) == "bba"

  test "replace with named capture":
    check replace("John Smith", re("(?<first>\\w+) (?<last>\\w+)"), "${last}, ${first}") ==
      "Smith, John"

  test "replace with callback":
    let result = replace(
      "hello world",
      re("\\w+"),
      proc(m: Match, s: string): string =
        let text = captureText(m, 0, s).get("")
        text[0 ..< 1].toUpperAscii & text[1 ..< text.len],
    )
    check result == "Hello World"

  test "replace zero-width matches":
    check replace("abc", re(""), "-") == "-a-b-c-"

suite "split":
  test "basic split":
    check split("a,b,c", re(",")) == @["a", "b", "c"]

  test "split with captures":
    check split("a1b2c", re("(\\d)")) == @["a", "1", "b", "2", "c"]

  test "split with maxSplit":
    check split("a,b,c,d", re(","), maxSplit = 2) == @["a", "b", "c,d"]

  test "split no match":
    check split("abc", re(",")) == @["abc"]

  test "split at start/end":
    check split(",a,b,", re(",")) == @["", "a", "b", ""]

suite "searchBackward with start position":
  test "searchBackward default (from end)":
    let r = re("x")
    let m = searchBackward("axbxc", r)
    check m.found
    check m.boundaries[0] == 3 .. 4

  test "searchBackward from start position":
    let r = re("x")
    let m = searchBackward("axbxc", r, start = 2)
    check m.found
    check m.boundaries[0] == 1 .. 2

  test "searchBackward start before any match":
    let r = re("\\d+")
    let m = searchBackward("abc123", r, start = 2)
    check not m.found

  test "searchBackward start=0":
    let r = re("a")
    let m = searchBackward("abc", r, start = 0)
    check m.found
    check m.boundaries[0] == 0 .. 1

suite "Conditionals":
  test "backref condition: captured takes yes branch":
    let m = search("ab", re("(a)?(?(1)b|c)"))
    check m.found
    check m.boundaries[0] == 0 .. 2

  test "backref condition: not captured takes no branch":
    let m = search("c", re("(a)?(?(1)b|c)"))
    check m.found
    check m.boundaries[0] == 0 .. 1

  # Every expectation from here to the end of the false-condition group was
  # read off Oniguruma 6.9.10 (ONIG_SYNTAX_ONIGURUMA, UTF-8, onig_search).
  # The look-around conditions after it, ``(?(?=a)...)`` and the like, are
  # reni's own spelling, which Oniguruma rejects, so they follow PCRE2.
  test "backref condition: no else branch skips a non-empty yes branch":
    # Oniguruma matches the empty string at 0 here.
    let m = search("c", re("(a)?(?(1)b)"))
    check m.found
    check m.boundaries[0] == 0 .. 0

  test "named ref condition: no else branch skips a non-empty yes branch":
    let m = search("c", re("(?<x>a)?(?(<x>)b)"))
    check m.found
    check m.boundaries[0] == 0 .. 0

  test "backref condition: empty yes branch and no else branch fails":
    # /(a)?(?(1))b/ does not match "b" in Oniguruma, unlike /(a)?(?(1)x)b/.
    check not search("b", re("(a)?(?(1))b")).found

  test "backref condition: empty yes branch still runs when the condition holds":
    let m = search("ab", re("(a)(?(1))b"))
    check m.found
    check m.boundaries[0] == 0 .. 2

  test "backref condition: a group is not an empty yes branch":
    let m = search("b", re("(a)?(?(1)(?:))b"))
    check m.found
    check m.boundaries[0] == 0 .. 1

  test "backref condition: a comment is not an empty yes branch":
    # (?#...) is erased while parsing, but it was there in the source, so the
    # branch counts as non-empty just like /(a)?(?(1)(?:))b/ does.
    let m = search("b", re("(a)?(?(1)(?#note))b"))
    check m.found
    check m.boundaries[0] == 0 .. 1

  test "backref condition: comment yes branch still runs when condition holds":
    let m = search("ab", re("(a)(?(1)(?#note))b"))
    check m.found
    check m.boundaries[0] == 0 .. 2

  test "backref condition: \\Q\\E is not an empty yes branch":
    # \Q\E parses to no nodes at all, but it was written in the source, so it
    # counts as non-empty just like /(a)?(?(1)(?#note))b/ does.
    let m = search("b", re("(a)?(?(1)\\Q\\E)b"))
    check m.found
    check m.boundaries[0] == 0 .. 1

  test "backref condition: extended-mode whitespace is not an empty yes branch":
    let m = search("b", re("(?x)(a)?(?(1) )b"))
    check m.found
    check m.boundaries[0] == 0 .. 1

  test "backref condition: extended-mode comment is not an empty yes branch":
    let m = search("b", re("(?x)(a)?(?(1)#c\n)b"))
    check m.found
    check m.boundaries[0] == 0 .. 1

  test "named ref condition: captured":
    let m = search("ab", re("(?<x>a)?(?(<x>)b|c)"))
    check m.found
    check m.boundaries[0] == 0 .. 2

  test "named ref condition: not captured":
    let m = search("c", re("(?<x>a)?(?(<x>)b|c)"))
    check m.found
    check m.boundaries[0] == 0 .. 1

  test "always-true condition takes yes branch":
    let m = search("a", re("(?()a|b)"))
    check m.found
    check m.boundaries[0] == 0 .. 1

  test "always-true condition skips no branch":
    let m = search("b", re("(?()a|b)"))
    check not m.found

  test "always-false condition takes no branch":
    let m = search("b", re("(?(*FAIL)a|b)"))
    check m.found
    check m.boundaries[0] == 0 .. 1

  test "always-false condition skips yes branch":
    let m = search("a", re("(?(*FAIL)a|b)"))
    check not m.found

  test "regex condition lookahead yes":
    let m = search("a1", re("(?(?=a)a1|b2)"))
    check m.found
    check m.boundaries[0] == 0 .. 2

  test "regex condition lookahead no":
    let m = search("b2", re("(?(?=a)a1|b2)"))
    check m.found
    check m.boundaries[0] == 0 .. 2

  test "regex condition lookbehind":
    let m = search("xy", re("(?(?<=x)y|n)"))
    check m.found
    check m.boundaries[0] == 1 .. 2

  test "nested conditional with capture":
    let m = search("ab", re("(a)?(?(1)(b)|c)"))
    check m.found
    check captureText(m, 2, "ab") == some("b")

  test "conditional no else regex gives empty match":
    let m = search("b", re("(?(?=a)a)"))
    check m.found
    check m.boundaries[0] == 0 .. 0

  test "regex condition: empty yes branch and no else is skipped":
    # PCRE2 skips the false condition and matches "b".  Oniguruma rejects this
    # spelling, and its own one, /(?((?=a)))b/, for having no branch.
    let m = search("b", re("(?(?=a))b"))
    check m.found
    check m.boundaries[0] == 0 .. 1

  test "regex condition: empty yes branch skipped mid-subject":
    let m = search("ab", re("(?(?=a))b"))
    check m.found
    check m.boundaries[0] == 1 .. 2

  test "only a reference condition may go without a branch":
    # Oniguruma's -224, invalid if-else syntax: a reference with no branch
    # tests its group alone, and any other condition needs a branch, if only
    # an empty one.  A bare name may still name a later group.
    for pattern in [
      "(?(a+))b", "(?(a))", "(?((?:a)))b", "(?((?=a)))b", "(?())b", "(?(*FAIL))b",
      "(?(*COUNT))b", "(?(?{x}))b", "(?(n x))b", "(?<m>a)(?(n))b",
    ]:
      check compileError(pattern).startsWith("invalid if-else syntax")
    check search("ab", re("(?(a)|)b")).matchSpan == 0 .. 2
    # libonig's search says 1..2: its optimizer takes a conditional with no
    # else for an empty one.  Its match at 0 says 0..2.
    check search("ab", re("(?(a)(?#x))b")).matchSpan == 0 .. 2
    check search("b", re("(?(n))b(?<n>a)|b")).matchSpan == 0 .. 1

  test "conditional alternation both branches":
    let m1 = search("ab", re("(a)?(?(1)b|c)"))
    check m1.found
    check m1.boundaries[0] == 0 .. 2
    let m2 = search("cb", re("(a)?(?(1)b|c)"))
    check m2.found
    check m2.boundaries[0] == 0 .. 1

  test "conditional with named capture after unnamed demote":
    let m = search("abc", re("(a)(?<x>b)(?(<x>)c|d)"))
    check m.found
    check m.boundaries[0] == 0 .. 3

  test "a condition is a pattern up to the ')' that closes it":
    # Read off Oniguruma 6.9.10: the condition consumes what it matched, and
    # a parenthesis inside it is the pattern's.
    check search("axb", re("(?((?:a)x)b|c)")).matchSpan == 0 .. 3
    check not search("axb", re("(?((?:ab))b|c)")).found
    check search("a)b", re("(?(a\\))b|c)")).matchSpan == 0 .. 3
    check search(")b", re("(?([)])b|c)")).matchSpan == 0 .. 2
    check search("ab", re("(?((?#x)a)b|c)")).matchSpan == 0 .. 2
    check not search("aab", re("(?(a+)ab|c)")).found

  test "a group in a condition captures and is counted":
    let m = search("axb", re("(?((a)x)(b)|c)"))
    check captureText(m, 1, "axb") == some("a")
    check captureText(m, 2, "axb") == some("b")
    let m2 = search("bc", re("(?((a)|(b))c|d)"))
    check captureText(m2, 1, "bc") == none(string)
    check captureText(m2, 2, "bc") == some("b")
    check search("aba", re("(?((a))b|c)\\1")).matchSpan == 0 .. 3
    check search("axa", re("(?((?<n>a)x)\\k<n>|c)")).matchSpan == 0 .. 3

  test "an option set in a condition ends with it":
    check search("Ab", re("(?((?i)a)b|c)")).matchSpan == 0 .. 2
    check not search("AB", re("(?((?i)a)b|c)")).found
    check search("aXB", re("(?((?:a)(?i)x)B|c)")).matchSpan == 0 .. 3

  test "a bare name is a reference to a group before or after it":
    # reni's own spelling: Oniguruma reads ``(?(a-b)y|z)`` as a pattern.  A
    # name need not be word characters, in either engine.
    check search("xy", re("(?<a-b>x)(?(a-b)y|z)")).matchSpan == 0 .. 2
    check search("zx", re("(?(a-b)y|z)(?<a-b>x)")).matchSpan == 0 .. 2
    check compileError("(?(a-b))(?<a-b>x)") == ""
    check compileError("(?<a-b>x)(?(a-b))") == ""
    # The text is parsed as a pattern first, so a name that is not one fails
    # there, as the condition does in Oniguruma.
    check compileError("(?<a[>x)(?(a[)y|z)").startsWith("unterminated character class")

  test "a condition that only starts like a group number is a pattern":
    # Oniguruma reads ``n``, ``-n`` or ``+n``, a level after it or not, then
    # ``)`` as a reference, and anything else as a pattern.
    check search("1ab", re("(?(1a)b|c)")).matchSpan == 0 .. 3
    check search("-b", re("(?(-)b|c)")).matchSpan == 0 .. 2
    check search("a1-b", re("(a)(?(1-)b|c)")).matchSpan == 0 .. 4
    let m = search("ca", re("(?(+1)b|c)(a)"))
    check m.matchSpan == 0 .. 2
    check captureText(m, 1, "ca") == some("a")

  test "a condition reference takes level 0 only":
    # A level tests the group at another depth of recursion.  reni does not
    # follow that for a condition, so it refuses one rather than answer
    # differently: Oniguruma finds nothing in ``ab`` for ``(a)(?(1+1)b|c)``.
    check search("ab", re("(a)(?(1+0)b|c)")).matchSpan == 0 .. 2
    check search("ab", re("(a)(?(1-0)b|c)")).matchSpan == 0 .. 2
    check search("ab", re("(a)(?(-1-0)b|c)")).matchSpan == 0 .. 2
    for pattern in ["(a)(?(1+1)b|c)", "(a)(?(1-1)b|c)", "(a)(?(+1-2)b|c)(d)"]:
      check compileError(pattern).startsWith(
        "a level in a conditional reference is not supported"
      )

  test "a condition reference in <> or '' reads numbers and levels as a bare one":
    # Oniguruma reads all three spellings with ``fetch_name_with_level``.
    check search("ab", re("(a)(?(<-1>)b|c)")).matchSpan == 0 .. 2
    check search("ab", re("(a)(?('-1')b|c)")).matchSpan == 0 .. 2
    check search("c", re("(a)?(?(<-1>)b|c)")).matchSpan == 0 .. 1
    let m = search("ca", re("(?(<+1>)b|c)(a)"))
    check m.matchSpan == 0 .. 2
    check captureText(m, 1, "ca") == some("a")
    check search("ab", re("(a)(?(<1+0>)b|c)")).matchSpan == 0 .. 2
    check search("ab", re("(a)(?(<-1-0>)b|c)")).matchSpan == 0 .. 2
    check search("ab", re("(?<n>a)(?(<n+0>)b|c)")).matchSpan == 0 .. 2
    check search("c", re("(?<n>a)?(?('n-0')b|c)")).matchSpan == 0 .. 1
    for pattern in ["(a)(?(<1+1>)b|c)", "(?<n>a)(?('n-1')b|c)"]:
      check compileError(pattern).startsWith(
        "a level in a conditional reference is not supported"
      )
    # A relative 0 or a number past 32 bits is a name, which no group has:
    # Oniguruma's -215 and -200.
    for pattern in ["(a)(?(<+0>)b|c)", "(a)(?('-0')b|c)", "(a)(?(<2147483648>)b|c)"]:
      check compileError(pattern).startsWith("undefined name reference in conditional")

  test "a look-around condition spelled as a pattern keeps Oniguruma's captures":
    # Only reni's own ``(?(?!X)`` keeps what ``X`` captured when it matched,
    # as PCRE2 does; ``(?((?!X))`` is a pattern, and the look-around drops it.
    let m = search("abc", re("(?((?!(a)))b|\\1)"))
    check m.matchSpan == 1 .. 2
    check captureText(m, 1, "abc") == none(string)
    check not search("a", re("(?((?!(a)))b|\\1)")).found
    check search("abc", re("(?(?!(a))b|\\1)")).matchSpan == 0 .. 1

  test "a condition in a look-behind is checked as any of its body":
    check not search("a", re("(?<=(?((?:a))a|b))")).found
    check search("ax", re("(?<!(?((?:a))a|b))x")).matchSpan == 1 .. 2
    check search("abx", re("(?<=(?((?<=a))b|c))x")).matchSpan == 2 .. 3
    check compileError("(?<=(?((?=a))a|b))").startsWith(
      "invalid pattern in look-behind"
    )

  test "a regex condition counts toward the length of its conditional":
    # The condition consumes before the yes branch.  Taken for zero-width, it
    # made ``(?(a)|)`` fixed at 0 characters, so the look-behind tried one
    # start only, and it shortened the window ``\Z`` scans.
    check lengthBounds(re("(?(a)|)").ast, {}) == LenBounds(maxLen: 1, fixedLen: -1)
    check lengthBounds(re("(?(a)|b)").ast, {}) == LenBounds(maxLen: 1, fixedLen: 1)
    check lengthBounds(re("(?(?=a)|)").ast, {}) == LenBounds(maxLen: 0, fixedLen: 0)
    check search("xay", re("(?<=x(?(a)|))y")).matchSpan == 2 .. 3
    check search("abc", re("(?(ab)c|d)\\Z")).matchSpan == 0 .. 3
    # libonig 6.9.10 finds nothing in these two, though the conditional can
    # take its else branch there.
    check search("xy", re("(?<=x(?(a)|))y")).matchSpan == 1 .. 2
    check search("cy", re("(?<=(?(a)b|c))y")).matchSpan == 1 .. 2

  test "a callout condition holds as the callout does":
    # Read off Oniguruma 6.9.10: the callout is the condition, so only
    # ``(*FAIL)`` takes the no branch.
    check search("c", re("(?(*FAIL[t])b|c)")).matchSpan == 0 .. 1
    check search("b", re("(?(*MAX{1})b|c)")).matchSpan == 0 .. 1
    check not search("c", re("(?(*MAX{1})b|c)")).found
    check search("ab", re("(?(*MAX{1})b|c)")).matchSpan == 1 .. 2
    check search("bb", re("(?(*MAX{1})b|c)(?(*MAX{1})b|c)")).matchSpan == 0 .. 2
    check search("bbb", re("(?(*MAX{2})b|c)+")).matchSpan == 0 .. 2
    check search("bc", re("(?(*COUNT)b|c)")).matchSpan == 0 .. 1
    check search("bc", re("(?(*SKIP)b|c)")).matchSpan == 0 .. 1
    check search("ac", re("(?<=(?(*MAX{1})a|b))c")).matchSpan == 1 .. 2
    check not search("bc", re("(?<=(?(*COUNT)a|b))c")).found

  test "a condition Oniguruma cannot read is an error":
    # ``(?(?`` other than reni's own look-around conditions is a ``?`` with
    # nothing to repeat there.  The callout one fails as the callout would.
    for pattern in [
      "(?(?x)b|c)", "(?(?i)b|c)", "(?(?#x)b|c)", "(?(?:a)b|c)", "(?(?>a)b|c)",
      "(?(?<n>a)b|c)", "(?(?~a)b|c)", "(?(?~|a)b|c)", "(?(?)b|c)", "(?<=(?(?~|a)b|c))",
      "(?<=(?(?x)a|b))", "(?(*FOO)b|c)", "(?(*fail)b|c)", "(?(*)b|c)", "(?(*ACCEPT)b|c)",
    ]:
      expect(RegexError):
        discard re(pattern)
    discard re("(?(?{x})b|c)")

suite "Absent operator":
  test "abFunction (?~) has an empty pattern and matches empty":
    let m = search("ab", re("a(?~)b"))
    check m.found
    check m.boundaries[0] == 0 .. 2

  test "abFunction (?~abc) stops before absent":
    let m = search("xyzabcdef", re("(?~abc)"))
    check m.found
    check m.boundaries[0] == 0 .. 3

  test "abFunction no absent matches all":
    let m = search("abcdef", re("(?~x)"))
    check m.found
    check m.boundaries[0] == 0 .. 6

  test "abFunction absent at start matches empty":
    let m = search("xabc", re("(?~x)"))
    check m.found
    check m.boundaries[0] == 0 .. 0

  test "abFunction ends where the lead bytes' declared lengths step":
    # Oniguruma runs ``(?~X)`` as ``(?:(?!X)\O)*``, and ``\O`` steps the
    # declared length: no end inside a sequence a stray lead declares, nor
    # inside or past one the subject end truncates.  Each answer is libonig
    # 6.9.10's.
    check not search("x\xF0\x01a", re("(?~o)\\x01")).found
    check not search(
      "\xC3\xA9\xE9xox\xC3\xBF\xC3\xA9\xF0\x01a", re("(?>o)(?~o)a{0}\\x01")
    ).found
    check not search("\xE3abc", re("(?~z)a")).found
    check search("\xE3abab", re("(?~z)b")).matchSpan == 0 .. 5
    check search("x\xE3aaa", re("x(?~z)a")).matchSpan == 0 .. 5

  test "abFunction single char":
    let m = search("abc", re("(?~b)"))
    check m.found
    check m.boundaries[0] == 0 .. 1

  test "abFunction an empty match counts as containing":
    # An absent body that matches empty is contained at that position, so the
    # longest non-containing text is empty there.  Verified against Oniguruma.
    check search("xa", re("(?~(?:a|))")).boundaries[0] == 0 .. 0
    check search("bbb", re("(?~a*)")).boundaries[0] == 0 .. 0
    check search("xa", re("(?~(?:a|){3,2})")).boundaries[0] == 0 .. 0
    check search("xa", re("(?~(?:a|){7,3})")).boundaries[0] == 0 .. 0
    check search("xa", re("(?~a{3,0})")).boundaries[0] == 0 .. 0
    # A body that matches nothing stays absent-free.
    check search("bbb", re("(?~a)")).boundaries[0] == 0 .. 3
    check search("bbb", re("(?~a+)")).boundaries[0] == 0 .. 3

  test "abExpression limits match range":
    let m = search("abcxdef", re("(?~|x|.+)"))
    check m.found
    check m.boundaries[0] == 0 .. 3

  test "abExpression multi-char absent":
    let m = search("xyzabcdef", re("(?~|abc|.+)"))
    check m.found
    check m.boundaries[0] == 0 .. 3

  test "abRange limits subject end":
    let m = search("abcxdef", re("(?~|x).*"))
    check m.found
    check m.boundaries[0] == 0 .. 3

  test "abRange no absent found":
    let m = search("abcdef", re("(?~|z).*"))
    check m.found
    check m.boundaries[0] == 0 .. 6

  test "abRange limits dot":
    let m = search("abc", re("(?~|b)."))
    check m.found
    check m.boundaries[0] == 0 .. 1

  test "abExpression tries the absent pattern only where its loop reaches":
    # A greedy repeat of one character runs the absent pattern where each of
    # its repetitions starts, as Oniguruma does: at no more starts than its
    # upper bound, and none past a character it refuses.  Scanning the rest
    # of the subject from every start made these searches quadratic, and
    # they reached the step limit.  Every answer is libonig 6.9.10's.
    check not search("a".repeat(8000), re("(?~|zz|a?)(?!a)(?!$)")).found
    check not search("a".repeat(8000), re("(?~|zz|a{0})(?!a)(?!$)")).found
    check not search("b".repeat(8000), re("(?~|zz|a*)(?!b)(?!$)")).found
    # Where the loop reaches the absent pattern, it narrows as before.
    check search("aazza", re("(?~|zz|a*)")).matchSpan == 0 .. 2
    check search("1zz", re("(?~|zz|\\d?)z")).matchSpan == 0 .. 2
    check search("aaéa", re("(?~|é|[^b]+)")).matchSpan == 0 .. 2
    # An exact count stays a repeat, each repetition a start: written out as
    # one ``a...a`` it gave no step, and the scan went quadratic again.
    check not search("aab", re("(?~|ab|a{2})")).found
    check search("aaab", re("(?~|ab|a{2})")).matchSpan == 0 .. 2
    for e in ["a{50}", "(?:a){50}", "(?:a{5}){10}", "(?>a{50})"]:
      check not search("a".repeat(8000), re("(?~|zz|" & e & ")(?!a)(?!$)")).found
    # A character with a multi-character fold repeats one way or the other at
    # each start, ``ﬁ`` or ``fi`` under ``(?i)``, never both: the absent
    # pattern is not tried inside a ``fi``.  The spans are libonig 6.9.10's.
    check search("fifizz", re("(?i)(?~|i|ﬁ*)")).matchSpan == 0 .. 4
    check search("fifi", re("(?i)(?~|i|ﬁ{0,3})")).matchSpan == 0 .. 4
    check search("ssßsx", re("(?i)(?~|sx|ß*)")).matchSpan == 0 .. 4
    check search("fiﬁi", re("(?i)(?~|i|ﬁ*)")).matchSpan == 0 .. 5

  test "abExpression alternation retries inside the narrowed range":
    # The loop un-narrows subjectEnd while walking out of the absent frame;
    # when the parent then fails, the second branch must retry narrowed.
    # Retrying widened matched past the absent instead.
    check not search("abc", re("(?~|b|(a|ab))c")).found
    check not search("axc", re("(?~|x|(a|ax))c")).found
    let m = search("abc", re("(?~|b|(a|ab))b"))
    check m.found
    check m.boundaries[0] == 0 .. 2

suite "absent range and zero-width assertions":
  # An absent range bounds what the match may consume, not what the zero-width
  # shapes see: ``$``, ``\z``, ``\Z``, ``\b`` and ``\B`` answer from the real
  # subject.  The one exception is ``\b`` at position 0, where an empty range
  # is an empty string and has no boundary.  Each row is forward search /
  # backward search / match at 0, all libonig 6.9.10's.  Forward search
  # alone hides the ``\Z`` rows: its start-position skip steps over the
  # positions a wrong answer would show at.
  proc spans(subject, pattern: string): string =
    let r = re(pattern)
    var parts: seq[string]
    for m in [search(subject, r), searchBackward(subject, r), matchAt(subject, r)]:
      if m.found:
        parts.add $m.matchSpan.a & ".." & $m.matchSpan.b
      else:
        parts.add "none"
    parts.join(" / ")

  test "the end anchors read past the range":
    check spans("ab", "(?~|b)a$") == "none / none / none"
    check spans("ab", "(?~|b|a$)") == "none / none / none"
    check spans("b", "(?~|b)$") == "1..1 / 1..1 / none"
    check spans("ab", "(?~|b)a(?=$)") == "none / none / none"
    check spans("ab", "(?~|b)a\\z") == "none / none / none"
    check spans("ab", "(?~|b|a\\z)") == "none / none / none"
    check spans("ab", "(?~|b)\\z") == "2..2 / 2..2 / none"
    check spans("ab", "(?~|b)a\\Z") == "none / none / none"
    check spans("ab", "(?~|b|a\\Z)") == "none / none / none"
    check spans("a\nb", "(?~|b)a\\Z") == "none / none / none"
    check spans("a\nb", "(?~|b|a\\Z)") == "none / none / none"

  test "a word boundary reads the character past the range":
    check spans("ab", "(?~|b)a\\b") == "none / none / none"
    check spans("ab", "(?~|b|a\\b)") == "none / none / none"
    check spans("ab", "(?~|b)a\\B") == "0..1 / 0..1 / 0..1"
    check spans("ab", "(?~|b|a\\B)") == "0..1 / 0..1 / 0..1"

  test "except at the start of the subject":
    check spans("a", "(?~|a)\\b") == "1..1 / 1..1 / none"
    check spans("a", "(?~|a)\\B") == "0..0 / 0..0 / 0..0"
    # A look-behind window is the same kind of range.
    check spans("a", "(?<=(?~)\\b)") == "1..1 / 1..1 / none"
    check spans("a b", "(?<=(?~)\\b)") == "1..1 / 3..3 / none"

  test "consumption still stops at the range":
    check spans("ab", "(?~|b)ab") == "none / none / none"
    check spans("ab", "(?~|b)a(?=b)") == "none / none / none"
    check spans("ab", "(?~|b)a(?~)$") == "none / none / none"
    check spans("a\nb", "(?~|b)a$") == "0..1 / 0..1 / 0..1"
    check spans("a\n", "(?~|\\n)a$") == "0..1 / 0..1 / 0..1"
    check spans("a\nb", "(?~|b)a\\n^") == "0..2 / 0..2 / 0..2"

  test "(?~) leaves the range alone; (?~|) clears it":
    # ``(?~)`` is the absent function with an empty pattern, not a range
    # clear: what follows it still stops where the range does.
    check spans("a", "(?~|a)(?~)a") == "none / none / none"
    check spans("ab", "(?~|b)a(?~)b") == "none / none / none"
    check spans("abc", "(?~|b)(?~).*") == "0..1 / 3..3 / 0..1"
    check spans("abc", "(?~|b)(?~|).*") == "0..3 / 3..3 / 0..3"
    # So the empty range at position 0 is still there for ``\b``...
    check spans("a", "(?~|a)(?~)\\b") == "1..1 / 1..1 / none"
    check spans("a", "(?~|a)(?~)\\B") == "0..0 / 0..0 / 0..0"
    check spans("a", "(?~|a)(?=(?~)\\b)") == "1..1 / 1..1 / none"
    check spans("ab", "(?~|a)(?~)a(?~|b|\\B)") == "none / none / none"
    # ...and gone once ``(?~|)`` clears it.
    check spans("a", "(?~|a)(?~|)\\b") == "0..0 / 1..1 / 0..0"

  test "backtracking past (?~|) narrows the range again":
    # A branch retried after the clear has failed meets the range the clear
    # widened, not the subject end.
    check spans("a", "(?~|a)(?:(?~|)x|)a") == "none / none / none"
    check spans("a", "(?~|a)(?:(?~|)(?!)|)a") == "none / none / none"
    check spans("ab", "(?~|b)(?:(?~|)ab|a)b") == "none / none / none"
    check spans("abc", "(?~|ab)(?:(?~|)abc|a)b") == "none / none / none"
    check spans("b", "(?~|b)(?:|b)(?~|)\\z") == "1..1 / 1..1 / none"
    check spans("b", "\\A(?~|b)(?:|b)(?~|)\\z") == "none / none / none"
    # A choice made after the clear keeps the wide range, and so does an
    # atomic group around it; a repeat backtracking past it narrows it.
    check spans("a", "(?~|a)(?~|)(?:x|)a") == "0..1 / 0..1 / 0..1"
    check spans("a", "(?~|a)(?>(?~|))a") == "0..1 / 0..1 / 0..1"
    check spans("a", "(?~|a)(?:(?~|)b)?a") == "none / none / none"
    check spans("a", "(?~|a)(?:(?~|))*a") == "0..1 / 0..1 / 0..1"
    # Backtracking past an atomic group narrows it again as well, and a clear
    # in a body that fails with no choice of its own is put back by the group.
    check spans("b", "(?~|b)(?:|b)(?>(?~|))\\z") == "1..1 / 1..1 / none"
    check spans("a", "(?~|a)(?:(?>(?~|)x)|)a") == "none / none / none"

  test "a range outlives the group that sets it":
    # Oniguruma moves ``right_range`` only at a range, a clear or a
    # backtrack, so the end of a group, a call or a condition leaves it.
    check spans("ab", "(?:(?~|b)a)b") == "none / none / none"
    check spans("ab", "((?~|b)a)b") == "none / none / none"
    check spans("ab", "(?:(?~|b)a|x)b") == "none / none / none"
    check spans("ab", "(?:(?~|b)a)*b") == "1..2 / 1..2 / none"
    check spans("ab", "(?>(?~|b)a)b") == "none / none / none"
    check spans("ab", "(?:(?~|b)a)++b") == "none / none / none"
    check spans("ab", "((?~|b)a){0}\\g<1>b") == "none / none / none"
    check spans("ab", "(?i:(?~|b)a)b") == "none / none / none"
    check spans("ab", "(?((?~|b)a)b|c)") == "none / none / none"
    # So does a clear after it in the same group, under an outer range.
    check spans("b", "(?~|b)(?:(?~|a)(?~|))b") == "0..1 / 0..1 / 0..1"
    check spans("ab", "(?~|b)(?:(?~|a)(?~|))b") == "1..2 / 1..2 / none"
    check spans("b", "(?~|b)(?>(?~|a)(?~|))b") == "0..1 / 0..1 / 0..1"
    check spans("b", "(?~|b)(?:(?~|a))(?~|)b") == "0..1 / 0..1 / 0..1"
    check spans("ab", "(?~|c)(?:(?~|b)a)(?~|)b") == "0..2 / 0..2 / 0..2"
    # An absent expression still widens back after its ``expr``, and takes
    # a range inside ``expr`` with it.
    check spans("ab", "(?:(?~|b|a))b") == "0..2 / 0..2 / 0..2"
    check spans("ab", "(?~|x|(?~|b)a)b") == "0..2 / 0..2 / 0..2"

  test "a look-ahead keeps the range its body moved":
    # The undo Oniguruma leaves is a ``PUSH_SUPER`` entry, which the
    # look-ahead's cut keeps: the range holds after the look-ahead, and
    # backtracking past it puts the old one back.
    check spans("ab", "(?=(?~|b)).b") == "none / none / none"
    check spans("ab", "(?=a(?~|b))ab") == "none / none / none"
    check spans("a", "(?~|a)(?=(?~|))a") == "0..1 / 0..1 / 0..1"
    check spans("b", "(?~|b)(?=(?~|))(?:|b)\\z") == "0..1 / 1..1 / 0..1"
    check spans("bb", "(?~|b)(?:|b)(?=(?~|))b") == "0..1 / 1..2 / 0..1"
    check spans("b", "(?~|b)(?:|b)(?=(?~|))\\z") == "1..1 / 1..1 / none"
    check spans("ab", "(?:|a)(?=(?~|b))ab") == "none / none / none"

  test "a negative look-ahead puts back the range its body moved, unlike in Oniguruma":
    # When the body matches, Oniguruma's ``POP_TO_MARK`` drops the body's
    # ``PUSH_SUPER`` undo without running it.  The write then leaks into the
    # backtracking until an older range undo pops: libonig gives 0..1, none
    # and 0..2 for the three patterns below.  Mirroring that at the
    # look-ahead alone would match libonig on the first two but not the
    # third: there backtracking pops a repeat's choice, which puts the range
    # back from its snapshot.  So the assertion leaves the range as it found
    # it.
    check spans("b", "(?~|b)(?:(?!(?~|))|)b") == "none / none / none"
    check spans("ab", "(?:(?!(?~|b))|)ab") == "0..2 / 0..2 / 0..2"
    check spans("ab", "(?~|b)a*(?!(?~|)b)ab") == "none / none / none"
    # A body that fails puts it back in both engines.
    check spans("a", "(?~|a)(?!(?~|)x)a") == "none / none / none"

suite "Callout verbs":
  test "MAX basic limits repetitions":
    let m = search("aaaaa", re("(?:a(*MAX{3}))*"))
    check m.found
    check m.boundaries[0] == 0 .. 3

  test "MAX=1 single iteration":
    let m = search("aaa", re("(?:a(*MAX{1}))*"))
    check m.found
    check m.boundaries[0] == 0 .. 1

  test "MAX with continuation":
    let m = search("aab", re("(?:(*MAX{2})a)+b"))
    check m.found
    check m.boundaries[0] == 0 .. 3

  test "MAX independent tags":
    let m = search("aabbb", re("(?:a(*MAX[x]{2}))*(?:b(*MAX[y]{3}))*"))
    check m.found
    check m.boundaries[0] == 0 .. 5

  test "COUNT and CMP equal":
    let m = search("aabb", re("(?:a(*COUNT[X]{X}))*(?:b(*COUNT[Y]{Y}))*(*CMP{X,==,Y})"))
    check m.found
    check m.boundaries[0] == 0 .. 4

  test "COUNT and CMP less than":
    let m = search("abbb", re("(?:a(*COUNT[X]{X}))*(?:b(*COUNT[Y]{Y}))*(*CMP{X,<,Y})"))
    check m.found
    check m.boundaries[0] == 0 .. 4

  test "CMP greater than default zero":
    let m = search("aa", re("(?:a(*COUNT[X]{X}))*(*CMP{X,>,Y})"))
    check m.found
    check m.boundaries[0] == 0 .. 2

  test "CMP fails when condition not met":
    let m = search("", re("(?:a(*COUNT[X]{X}))*(*CMP{X,>,Y})"))
    check not m.found

  test "a verb name matches with case, and PCRE's verbs are not callouts":
    # Oniguruma 6.9.10 answers each with ONIGERR_UNDEFINED_CALLOUT_NAME.  A
    # lower-case ``(*fail)`` was read as ``(*FAIL)``, which may sit in a
    # look-behind.
    for pattern in [
      "(*fail)", "(*Fail)", "(*fail)a", "(*max{1})", "(*count[A]{X})", "(*skip)",
      "(?<=(*fail))", "(?<!(*fail))", "(?<=a(*fail)|b)", "(*ACCEPT)", "(*PRUNE)",
      "(*COMMIT)", "(*THEN)",
    ]:
      expect(RegexError):
        discard re(pattern)
    for pattern in [
      "(*FAIL)", "(*MAX{1})", "(*COUNT[A]{X})", "(*TOTAL_COUNT)", "(*SKIP)",
      "(*MISMATCH)", "(*ERROR)", "(?<=(*FAIL))",
    ]:
      discard re(pattern)

suite "Grapheme features":
  test "\\X matches single ASCII char":
    let m = search("a", re("\\X"))
    check m.found
    check m.boundaries[0] == 0 .. 1

  test "\\X matches combining sequence":
    # e + combining acute accent (U+0301) = one grapheme cluster
    let m = search("e\xCC\x81", re("\\X"))
    check m.found
    check m.boundaries[0] == 0 .. 3

  test "\\X+ matches multiple clusters":
    let m = search("ab", re("\\X+"))
    check m.found
    check m.boundaries[0] == 0 .. 2

  test "\\X matches CRLF as one cluster":
    let m = search("\r\n", re("^\\X$"))
    check m.found

  test "(?y{g}) leaves dot one character wide":
    # Oniguruma's mode changes ``\X``, ``\y`` and ``\Y`` only.  The cluster
    # is ``(?!\n)\X``: ``\X`` takes a newline, ``.`` does not.
    check search("e\xCC\x81", re("(?y{g}).")).matchSpan == 0 .. 1
    check search("\r\n", re("(?y{g}).")).matchSpan == 0 .. 1
    check search("e\xCC\x81", re("(?y{g})(?!\\n)\\X")).matchSpan == 0 .. 3
    check search("\r\n", re("(?y{g})(?!\\n)\\X")).matchSpan == 0 .. 2
    check not search("\n", re("(?y{g})(?!\\n)\\X")).found
    check not search("\n", re("(?y{g}).")).found

  test "a dot under a grapheme mode runs, repeats and looks back by characters":
    # The repeat's byte-set run, a repeated sequence of leaves and the
    # look-behind's scan of one leaf all take ``.`` under a mode, now that it
    # is one character there.  Over multi-byte characters and a newline,
    # spans read off Oniguruma 6.9.10.
    check search("e\xCC\x81\nx", re("(?y{g}).+")).matchSpan == 0 .. 3
    check search("e\xCC\x81\nx", re("(?y{g})(?m).+")).matchSpan == 0 .. 5
    check search("ab cd\nef", re("(?y{w}).+")).matchSpan == 0 .. 5
    check search("e\xCC\x81", re("(?y{g}).{2}")).matchSpan == 0 .. 3
    check search("axae\xCC\x81ay", re("(?y{g})(?:a.)+")).matchSpan == 0 .. 4
    check search("axa\nab", re("(?y{g})(?:a.)+")).matchSpan == 0 .. 2
    check search("axa\nab", re("(?y{g})(?m:(?:a.)+)")).matchSpan == 0 .. 6
    check search("e\xCC\x81x", re("(?y{g})(?<=.)x")).matchSpan == 3 .. 4
    check not search("\nx", re("(?y{g})(?<=.)x")).found
    check search("\nx", re("(?y{g})(?m)(?<=.)x")).matchSpan == 1 .. 2
    check search("\u{1F170}x", re("(?y{w})(?<=.)x")).matchSpan == 4 .. 5

  test "\\y grapheme boundary between base chars":
    let m = search("ab", re("a\\yb"))
    check m.found

  test "\\X breaks before the Mc characters that are not SpacingMark":
    # 31 Mc code points are neither Grapheme_Extend nor SpacingMark, so their
    # GCB is Other and a cluster ends in front of them.  Deriving Extend from
    # the general category instead of GraphemeBreakProperty.txt misses these.
    for cp in [0x102B, 0x1038, 0x1064, 0x108F, 0x109A, 0x1A61, 0xAA7B, 0x11720]:
      let s = $Rune(0x1000) & $Rune(cp)
      let m = search(s, re("^\\X$"))
      check(not m.found)

  test "\\X breaks around GCB=Control characters":
    # Cf is not uniformly Extend: these are Control and break on both sides.
    for cp in [0x202A, 0x202E, 0xFFF9, 0xFFFB, 0x1D173, 0x1D17A, 0xE0001]:
      let s = "a" & $Rune(cp)
      let m = search(s, re("^\\X$"))
      check(not m.found)

  test "\\X uses the GCB jamo ranges, not the composition ranges":
    # GCB=V starts at U+1160 (jungseong filler) and GCB=T runs to U+11FF;
    # the AC00 composition constants cover neither.
    check search($Rune(0x1100) & $Rune(0x1160), re("^\\X$")).found
    check search($Rune(0xAC00) & $Rune(0x1160), re("^\\X$")).found
    check search($Rune(0x1160) & $Rune(0x11A8), re("^\\X$")).found

  test "(?y{w}) applies WB4 before the look-back rules":
    # Each pair is one word segment only if the rule that joins it looks past
    # the Extend/Format run at the character *before* it (WB7, WB11, WB15).
    for s in [
      "a" & $Rune(0x3A) & $Rune(0x0308) & "b", # WB7  AHLetter MidLetter x AHLetter
      "a" & $Rune(0x27) & $Rune(0x2060) & "b", # WB7  with a Format
      "1" & $Rune(0x2E) & $Rune(0x2060) & "1", # WB11 Numeric MidNum x Numeric
      $Rune(0x1F1E6) & $Rune(0x0308) & $Rune(0x1F1E6), # WB15 RI pair across an Extend
    ]:
      check search(s, re("^(?y{w})\\X$")).found

  test "\\X joins GCB=Extend characters that are not marks":
    # Emoji_Modifier and the halfwidth voiced sound marks are Extend without
    # being in any M* general category.
    for cp in [0x1F3FB, 0x1F3FF, 0xFF9E, 0xFF9F]:
      let s = "a" & $Rune(cp)
      let m = search(s, re("^\\X$"))
      check m.found

suite "Special escapes":
  test "\\K resets match start":
    let m = search("ab", re("a\\Kb"))
    check m.found
    check m.boundaries[0] == 1 .. 2

  test "\\K in longer pattern":
    let m = search("abc123", re("[a-z]+\\K\\d+"))
    check m.found
    check m.boundaries[0] == 3 .. 6

  test "\\K in replace":
    check replace("xyz", re("x\\Ky"), "!") == "x!z"

  test "a plain \\K scans on what the attempt consumed":
    # ``a\K`` reports an empty span at the end of every ``a`` it ran over, so
    # a loop testing the *reported* span for zero width steps a rune past it
    # and skips the next ``a``.  The attempt consumed a character, though, so
    # stepping on ``consumedSpan`` resumes right after it and every ``a`` is
    # matched.  Oniguruma's own ``gsub`` skips here and its ``split`` does
    # not; these answers are the self-consistent ones.
    var found: seq[string] = @[]
    for m in findAll("aaa", re("a\\K")):
      found.add $m.boundaries[0] & "@" & $m.startChar
    check found == @[$(1 .. 1) & "@0", $(2 .. 2) & "@1", $(3 .. 3) & "@2"]
    check replace("aaa", re("a\\K"), "!") == "a!a!a!"
    check replace(
      "aaa",
      re("a\\K"),
      proc(m: Match, s: string): string =
        "!",
    ) == "a!a!a!"
    check split("aaa", re("a\\K")) == @["a", "a", "a", ""]

  test "a positive lookaround keeps its \\K the way it keeps its captures":
    # Oniguruma lets a ``\K`` inside a positive assertion move the match
    # start even though the assertion itself is zero-width, so the kept
    # side of a lookaround is ``keepStart`` plus the captures, not the
    # captures alone.  Each of these answers ``0 .. 2`` when the scalar
    # rollback takes ``keepStart`` back down with ``pos``.
    check search("ab", re("(?=a\\Kb)ab")).boundaries[0] == 1 .. 2
    check search("ab", re("(?=(a)\\Kb)ab")).boundaries[0] == 1 .. 2
    check search("xab", re("x(?=a\\K)ab")).boundaries[0] == 2 .. 3
    check search("ab", re("ab(?<=a\\Kb)")).boundaries[0] == 1 .. 2
    check search("ab", re("ab(?<=(a)\\Kb)")).boundaries[0] == 1 .. 2
    # A divided look-behind -- one Oniguruma reads as a look-behind per
    # branch -- keeps its own entry to retry from, after a fixed-length
    # branch and a variable one alike.  Both have to keep ``\K`` as well.
    check search("ab", re("ab(?<=(x)|a\\Kb)")).boundaries[0] == 1 .. 2
    check search("aab", re("aab(?<=(x)|a+\\Kb)")).boundaries[0] == 2 .. 3
    check search("aab", re("aab(?<=(a)+\\Kb|(x))")).boundaries[0] == 2 .. 3
    # A negative assertion keeps nothing, ``\K`` included.
    check search("ab", re("(?!a\\Kq)ab")).boundaries[0] == 0 .. 2
    check search("ab", re("(?<!a\\Kq)ab")).boundaries[0] == 0 .. 2
    # And the kept ``\K`` is still undone by backtracking past it: the
    # lookahead holds here, ``q`` does not, and the optional group is
    # skipped -- with the start it moved restored along with the captures.
    check search("ab", re("(?:(?=a\\Kb)q)?ab")).boundaries[0] == 0 .. 2
    check search("ab", re("(?:(?=(a)\\Kb)q)?ab")).boundaries[0] == 0 .. 2

  test "a kept \\K never starts a match past its end":
    # The lookaround body can run past where the outer match stops, so the
    # ``\K`` it keeps can sit ahead of the end.  Oniguruma clamps the start
    # to the end there (``(pkeep > s) ? s : pkeep``); without that the span
    # comes out inverted, and an inverted empty match never advances.
    check search("ab", re("(?=ab\\K)a")).boundaries[0] == 1 .. 1
    check search("ab", re("(?=ab\\K)")).boundaries[0] == 0 .. 0
    check search("abc", re("(?=\\w+\\K)a")).boundaries[0] == 1 .. 1
    check search("ab", re("((?=ab\\K))a")).boundaries[0] == 1 .. 1
    check matchAt("ab", re("(?=ab\\K)a")).boundaries[0] == 1 .. 1
    var found: seq[string] = @[]
    for m in findAll("abab", re("(?=ab\\K)")):
      found.add $m.boundaries[0]
    check found == @[$(0 .. 0), $(2 .. 2)]
    check replace("abababab", re("(?=ab\\K)"), "!") == "!ab!ab!ab!ab"
    check replace("abcdefx", re("(?=abcdef\\K)a"), "!") == "a!bcdefx"

  test "a kept \\K behind the scan start still lets a scan advance":
    # A ``\K`` inside a lookbehind is the one shape whose kept start lands
    # *behind* the position the attempt began at.  The reported span is then
    # wide where the scan stood still, so a loop stepping on it would hand
    # back the same match forever and slice text it has already written out.
    # ``Match.startChar`` is what the attempt consumed, and the scanning
    # loops step on that instead of on what the match reports.
    let m = search("abab", re("(?<=\\Kab)"), start = 2)
    check m.boundaries[0] == 0 .. 2
    check m.startChar == 2
    var found: seq[string] = @[]
    for x in findAll("abab", re("(?<=\\Kab)")):
      found.add $x.boundaries[0]
    check found == @[$(0 .. 2), $(2 .. 4)]
    # Reported start behind ``pos``: the text it covers is already in the
    # output, so the match replaces only what is left of it -- rather than
    # slicing backwards, which is a ``RangeDefect``, not a catchable error.
    check replace("abcabcabc", re("c(?<=\\Kabcabc)"), "!") == "!!"
    check replace(
      "abcabcabc",
      re("c(?<=\\Kabcabc)"),
      proc(m: Match, s: string): string =
        "!",
    ) == "!!"
    check split("abcabcabc", re("c(?<=\\Kabcabc)")) == @["", "", ""]
    # A zero-width match whose reported start sits behind where the scan
    # stood.  The character the scan stepped over to make progress is not the
    # output's to keep on its own: the next match reports over it, and
    # replacing it is what ``split`` says too -- its fields here are
    # ``["xx", "", ""]`` and its separators ``2..4`` and ``4..6``, which do
    # lay end to end over the subject.  The case above is the one where they
    # do not: separators ``0..6`` and ``3..9`` over nine bytes.
    check replace("xxabab", re("(?<=\\Kab)"), "!") == "xx!!"
    check replace(
      "xxabab",
      re("(?<=\\Kab)"),
      proc(m: Match, s: string): string =
        "!",
    ) == "xx!!"
    check split("xxabab", re("(?<=\\Kab)")) == @["xx", "", ""]

  test "the scan's divergence from Ruby over a \\K is pinned, not accidental":
    # The scanning API steps on what an attempt *consumed*; Ruby's ``scan``
    # and ``gsub`` step on what it *reported*.  The two rules cannot differ
    # for a pattern that reports what it consumed, so the divergence is
    # confined to ``\K``.  These are the shapes it takes, recorded against
    # Ruby 3.4 so that moving one is a visible edit rather than a silent one.
    # ``tests/test_fuzz_oniguruma.nim`` compares single matches only and
    # cannot reach any of this; these expectations are the contract.
    #
    # Agreeing, because the report ends where the attempt did:
    check replace("ab", re("a\\Kb"), "!") == "a!" # Ruby: "a!"
    # Agreeing, because a report *at* the end of the attempt leaves the scan
    # where the report leaves it -- a nullable prefix changes neither rule:
    check replace("aaa", re("a*\\K"), "!") == "aaa!" # Ruby: "aaa!"
    check replace("x1y", re("[0-9]*\\K"), "!") == "!x1!y!" # Ruby: "!x1!y!"
    # Parting, because the report is shorter than the attempt: Ruby resumes
    # at the report and so steps over text this scan still reaches.
    check replace("aa", re("a\\K"), "!") == "a!a!" # Ruby's gsub: "a!a"
    check replace("aaa", re("a\\K"), "!") == "a!a!a!" # Ruby's gsub: "a!aa!"
    var n = 0
    for _ in findAll("aaa", re("a\\K")):
      n += 1
    check n == 3 # Ruby's scan: 2
    # ``split`` is not on the parting list: it takes the text *before* a
    # report, which is where Ruby's ``split`` takes its field from too.
    check split("aaa", re("a\\K")) == @["a", "a", "a", ""] # Ruby: the same
    # And where Ruby has no answer to diverge from.  A report that reaches
    # back behind the scan leaves Ruby with nowhere to resume that is ahead
    # of where it stood: ``"aa".scan(/(?<=\Ka)/)`` never terminates there and
    # ``"abcabcabc".gsub(/c(?<=\Kabcabc)/, "!")`` raises ``ArgumentError:
    # negative string size``.  Stepping on the consumed span ends both.
    check replace("aa", re("(?<=\\Ka)"), "!") == "!!"
    check replace("abcabcabc", re("c(?<=\\Kabcabc)"), "!") == "!!"

  test "a \\K after a nullable prefix is one answer, not two":
    # ``a*\K`` reports an empty span at the end of what it ran over.  Resuming
    # there is right -- the attempt consumed text -- but the next attempt
    # stands exactly where that empty report sat, matches empty, and reports
    # it again.  The second attempt is a different attempt with the same
    # answer, and a scan hands it back once.  Oniguruma agrees on all of
    # these; Ruby's ``scan`` is the reference for the spans.
    var found: seq[string] = @[]
    for m in findAll("aaa", re("a*\\K")):
      found.add $m.boundaries[0]
    check found == @[$(3 .. 3)]
    check replace("aaa", re("a*\\K"), "!") == "aaa!"
    check split("aaa", re("a*\\K")) == @["aaa", ""]
    check replace("aaa", re(".*\\K"), "!") == "aaa!"
    check replace("abcabc", re("\\w*\\K"), "!") == "abcabc!"
    # The suppression is of a repeat, not of every empty report: an empty
    # report at a position the previous one did not cover is its own answer.
    found = @[]
    for m in findAll("x1y", re("[0-9]*\\K")):
      found.add $m.boundaries[0]
    check found == @[$(0 .. 0), $(2 .. 2), $(3 .. 3)]
    check replace("a b", re("\\s*\\K"), "!") == "!a !b!"
    check replace("a_b", re("\\s*\\K"), "!") == "!a!_!b!"
    found = @[]
    for m in findAll("aabab", re("a*\\K(?=b)")):
      found.add $m.boundaries[0]
    check found == @[$(2 .. 2), $(4 .. 4)]

  test "a scanner drives a hand-written loop the way findAll does":
    # ``MatchScanner`` is what the library's own loops run on, and what a
    # caller running its own scan needs: the cursor rule is not a function of
    # one match's span, so it cannot live in the caller.
    let ctx = newMatchContext()
    for (subject, pattern) in [
      ("a1 b22 c333", "\\d+"),
      ("aaa", "a*\\K"),
      ("aaa", "a\\K"),
      ("x1y", "[0-9]*\\K"),
      ("xxabab", "(?<=\\Kab)"),
      ("abc", "x*"),
    ]:
      let rx = re(pattern)
      var sc = initMatchScanner(subject)
      var m: Match
      var spans: seq[Span]
      while scanNext(sc, ctx, subject, rx, m):
        spans.add m.matchSpan
      var expected: seq[Span]
      for em in findAll(subject, rx):
        expected.add em.matchSpan
      check spans == expected

  test "a scanner owns both cursors and is bound to one subject":
    # The scan cursor and the output cursor move through the scanner, not
    # through a loop that has to remember to move them, and the offsets they
    # hold mean nothing in another string.
    let ctx = newMatchContext()
    let rx = re("\\d+")
    let subject = "a1b22c"
    var sc = initMatchScanner(subject)
    var m: Match
    check scanNext(sc, ctx, subject, rx, m)
    check m.matchSpan == 1 .. 2
    check sc.takeGap(m) == 0 .. 1
    expect ValueError:
      discard scanNext(sc, ctx, "zzz", rx, m)
    expect ValueError:
      discard initMatchScanner("abc", start = 4)
    expect ValueError:
      discard initMatchScanner("abc", start = -1)
    # A match that is not there covers nothing and moves nothing.
    var missing: Match
    check sc.takeGap(missing) == 2 .. 2

  test "a yielded match is already stepped past":
    # The scan cursor a caller reads beside a match is the one the next
    # attempt starts from, and not the one that produced the match it is
    # holding: the step is made before the match is handed over, so the scan
    # never stands at a position it has already answered from.
    let ctx = newMatchContext()
    let rx = re("\\d")
    let subject = "1a2"
    var sc = initMatchScanner(subject)
    var m: Match
    check scanNext(sc, ctx, subject, rx, m)
    check m.matchSpan == 0 .. 1
    check sc.scanPos == 1
    check scanNext(sc, ctx, subject, rx, m)
    check m.matchSpan == 2 .. 3
    check sc.scanPos == 3
    check not scanNext(sc, ctx, subject, rx, m)
    # A match that ends the subject leaves the scan standing at the end of
    # it, rather than back where the attempt behind that match began.
    let kept = re("b\\K")
    var sc2 = initMatchScanner("ab")
    check scanNext(sc2, ctx, "ab", kept, m)
    check m.matchSpan == 2 .. 2
    check sc2.scanPos == 2

  test "a scan's reported ends never decrease":
    # This is what makes one step of memory enough to catch a repeated
    # answer: a report ends where its attempt did, and attempts only ever
    # start further along, so an answer left behind cannot come back.
    for (subject, pattern) in [
      ("aaa", "a*\\K"),
      ("aaa", "a\\K"),
      ("x1y", "[0-9]*\\K"),
      ("xxabab", "(?<=\\Kab)"),
      ("abcabcabc", "c(?<=\\Kabcabc)"),
      ("aabab", "a*\\K(?=b)"),
      ("abc", "x*"),
    ]:
      var prev = -1
      for m in findAll(subject, re(pattern)):
        check m.boundaries[0].b >= prev
        prev = m.boundaries[0].b

  test "consumedSpan answers like matchSpan on a match that is not there":
    # Both are reached for before the ``found`` test in an ordinary loop, and
    # an ``IndexDefect`` out of one of them is not catchable by default.
    var m: Match
    check consumedSpan(m) == UnsetSpan
    check matchSpan(m) == UnsetSpan
    let miss = search("abc", re("z"))
    check consumedSpan(miss) == UnsetSpan
    let hit = search("xab", re("a\\Kb"))
    check consumedSpan(hit) == 1 .. 3
    check matchSpan(hit) == 2 .. 3

  test "a failed negative assertion keeps its captures but not its \\K":
    # ``condHolds`` keeps the captures of a negative-lookahead condition whose
    # body matched, since the branch it selects may read them.  The assertion
    # did not hold, though, so nothing else of the body survives -- a ``\K``
    # it ran over least of all.
    check search("ab", re("a(?(?!\\Kb)x|b)")).boundaries[0] == 0 .. 2

  test "\\R matches CRLF":
    let m = search("\r\n", re("\\R"))
    check m.found
    check m.boundaries[0] == 0 .. 2

  test "\\R matches LF":
    let m = search("\n", re("\\R"))
    check m.found
    check m.boundaries[0] == 0 .. 1

  test "\\R does not match letter":
    let m = search("a", re("\\R"))
    check not m.found

  test "\\N matches non-newline":
    let m = search("a", re("\\N"))
    check m.found
    check m.boundaries[0] == 0 .. 1

  test "\\N does not match newline":
    let m = search("\n", re("\\N"))
    check not m.found

  test "\\O matches newline":
    let m = search("\n", re("\\O"))
    check m.found
    check m.boundaries[0] == 0 .. 1

  test "\\Q..\\E treats metacharacters as literals":
    let m = search(".+*", re("\\Q.+*\\E"))
    check m.found
    check m.boundaries[0] == 0 .. 3

  test "\\Q..\\E pipe is literal":
    let m = search("a|b", re("\\Qa|b\\E"))
    check m.found
    check m.boundaries[0] == 0 .. 3

  test "\\Q..\\E no alternation":
    let m = search("a", re("\\Qa|b\\E"))
    check not m.found

suite "Python syntax and extended mode":
  test "(?P<name>) named capture":
    let m = search("admin@server", re("(?P<user>\\w+)@(?P<host>\\w+)"))
    check m.found
    check captureText(m, "user", "admin@server", re("(?P<user>\\w+)@(?P<host>\\w+)")) ==
      some("admin")
    check captureText(m, "host", "admin@server", re("(?P<user>\\w+)@(?P<host>\\w+)")) ==
      some("server")

  test "(?P=name) backreference":
    let m = search("'hi'", re("(?P<q>['\"])\\w+(?P=q)"))
    check m.found
    check m.boundaries[0] == 0 .. 4

  test "(?P>name) subroutine call":
    let m = search("42", re("(?P<d>\\d)(?P>d)"))
    check m.found
    check m.boundaries[0] == 0 .. 2

  test "(?x) free-spacing mode":
    let m = search("abc", re("(?x) a  b  # comment\n  c"))
    check m.found
    check m.boundaries[0] == 0 .. 3

  test "(?x) digits with comment":
    let m = search("123", re("(?x) \\d+ # digits\n"))
    check m.found
    check m.boundaries[0] == 0 .. 3

  test "(?x:) scoped extended mode":
    let m = search("abc", re("(?x: a  b )c"))
    check m.found
    check m.boundaries[0] == 0 .. 3

suite "Find longest (?L)":
  test "alternation takes longest":
    let m = search("abc", re("(?L)a|abc"))
    check m.found
    check m.boundaries[0] == 0 .. 3

  test "greedy already longest":
    let m = search("hello", re("(?L)\\w+"))
    check m.found
    check m.boundaries[0] == 0 .. 5

  test "alternation vs quantifier longest":
    let m = search("aab", re("(?L)a+|aab"))
    check m.found
    check m.boundaries[0] == 0 .. 3

  test "optional takes longest":
    let m = search("x", re("(?L)x?"))
    check m.found
    check m.boundaries[0] == 0 .. 1

  test "scoped form takes longest":
    let m = search("abc", re("(?L:a|abc)"))
    check m.found
    check m.boundaries[0] == 0 .. 3

  test "scoped form behind transparent wrappers takes longest":
    let m1 = search("abc", re("(?:(?L:a|abc))"))
    check m1.found
    check m1.boundaries[0] == 0 .. 3
    let m2 = search("abc", re("(?i:(?L:a|abc))"))
    check m2.found
    check m2.boundaries[0] == 0 .. 3

  test "scoped mixed flags take longest":
    let m1 = search("abc", re("(?L-i:a|abc)"))
    check m1.found
    check m1.boundaries[0] == 0 .. 3
    let m2 = search("abc", re("(?IL:a|abc)"))
    check m2.found
    check m2.boundaries[0] == 0 .. 3

  test "scoped form preserves captures of longest match":
    let r = re("(?L:(a)|(abc))")
    let m = search("abc", r)
    check m.found
    check m.boundaries[0] == 0 .. 3
    check captureText(m, 2, "abc") == some("abc")

suite "Edge cases":
  test "multiple \\K uses last position":
    let m = search("abc", re("a\\Kb\\Kc"))
    check m.found
    check m.boundaries[0] == 2 .. 3

  test "(?L) with lookahead in alternation":
    let m = search("abc", re("(?L)(?=abc)a|abc"))
    check m.found
    check m.boundaries[0] == 0 .. 3

  test "(?L) preserves captures of longest match":
    let r = re("(?L)(a)|(abc)")
    let m = search("abc", r)
    check m.found
    check m.boundaries[0] == 0 .. 3
    check captureText(m, 2, "abc") == some("abc")

  test "fixed repetition {n}":
    let m1 = search("aaaa", re("a{3}"))
    check m1.found
    check m1.boundaries[0] == 0 .. 3
    let m2 = search("aa", re("a{3}"))
    check not m2.found

  test "replace with nonexistent group reference raises":
    expect RegexError:
      discard replace("abc", re("(\\w+)"), "$2")

  test "findAll on empty subject with zero-width pattern":
    var count = 0
    for m in findAll("", re("^")):
      inc count
    check count == 1

  test "search with negative start raises":
    expect ValueError:
      discard search("abc", re("a"), start = -1)

  test "search with start beyond length raises":
    expect ValueError:
      discard search("abc", re("a"), start = 10)

  test "search with start at length is valid":
    let m = search("abc", re(""), start = 3)
    check m.found

  test "matchAt with negative pos raises":
    expect ValueError:
      discard matchAt("abc", re("a"), pos = -1)

  test "matchAt with pos beyond length raises":
    expect ValueError:
      discard matchAt("abc", re("a"), pos = 10)

  test "searchBackward with start beyond length raises":
    expect ValueError:
      discard searchBackward("abc", re("a"), start = 10)

  test "large exact quantifier does not stack overflow":
    let s = "a".repeat(5000)
    let m = search(s, re("a{5000}"), stepLimit = 0)
    check m.found

  test "a repetition count in the tens of thousands still matches":
    # The matcher used to give up past an internal repetition cap and report
    # no match on a subject that plainly matches; the count is now bounded
    # only by the subject.
    let s = "a".repeat(20000)
    let m = search(s, re("a{20000}"), stepLimit = 0)
    check m.found
    check m.matchSpan == 0 .. 20000

suite "Grapheme mode (?y{w})":
  test "(?y{w}) leaves dot one character wide":
    check search("hello world", re("(?y{w}).")).matchSpan == 0 .. 1
    check search("hello world", re("(?y{w}:.+)")).matchSpan == 0 .. 11

  test "(?y{w}) scoped mode":
    let m = search("hello", re("(?y{w}:\\X)"))
    check m.found
    check m.boundaries[0] == 0 .. 5

  test "(?y{w}) \\X matches word segment":
    let m = search("hello world", re("(?y{w})\\X"))
    check m.found
    check m.boundaries[0] == 0 .. 5

  test "\\Y not-grapheme-boundary between base chars":
    # Two base characters have a grapheme boundary between them, so \Y should NOT match
    let m = search("ab", re("a\\Yb"))
    check not m.found

  test "\\Y matches inside grapheme cluster":
    # e + combining acute accent = one grapheme cluster
    # Between 'e' and combining mark there is no grapheme boundary, so \Y matches
    let m = search("e\xCC\x81", re("e\\Y"))
    check m.found

  test "\\y matches between base chars":
    # Sanity check: \y (grapheme boundary) matches between two base chars
    let m = search("ab", re("a\\yb"))
    check m.found

  test "(?y{w}) letters that are also Extended_Pictographic stay one word":
    # U+1F170 and U+1F171 are Word_Break=ALetter as well as
    # Extended_Pictographic; WB5 keeps them in one segment.
    let m = search("\u{1F170}\u{1F171}", re("(?y{w})\\X"))
    check m.found
    check m.boundaries[0] == 0 .. 8

  test "(?y{w}) WB3c holds for ALetter Extended_Pictographic":
    # ZWJ x Extended_Pictographic: no boundary after the ZWJ.
    let m = search("\u200D\u{1F170}", re("(?y{w})\\X"))
    check m.found
    check m.boundaries[0] == 0 .. 7

suite "ASCII flag modifiers":
  test "(?W) makes \\w ASCII-only":
    let m1 = search("\xe3\x81\x82", re("\\w")) # hiragana 'a'
    check m1.found
    let m2 = search("\xe3\x81\x82", re("(?W)\\w"))
    check not m2.found

  test "(?D) makes \\d ASCII-only":
    # Arabic-Indic digit U+0661
    let m1 = search("\xD9\xA1", re("\\d"))
    check m1.found
    let m2 = search("\xD9\xA1", re("(?D)\\d"))
    check not m2.found

  test "(?S) makes \\s ASCII-only":
    # U+00A0 no-break space
    let m1 = search("\xC2\xA0", re("\\s"))
    check m1.found
    let m2 = search("\xC2\xA0", re("(?S)\\s"))
    check not m2.found

  test "(?I) ASCII-only case insensitive":
    let m = search("A", re("(?Ii)a"))
    check m.found

  test "(?W:...) scoped":
    let m = search("\xe3\x81\x82", re("(?W:\\w)"))
    check not m.found

  test "(?W) affects \\b word boundary":
    # hiragana is a word char in Unicode mode, so \b matches before it
    let m1 = search("\xe3\x81\x82", re("\\b"))
    check m1.found
    # With (?W), hiragana is not a word char, and string start is non-word too => no boundary
    let m2 = search("\xe3\x81\x82", re("(?W)\\b"))
    check not m2.found

  test "re() with flag set argument":
    let m = search("\xe3\x81\x82", re("\\w", {rfAsciiWord}))
    check not m.found

  test "(?P) restricts \\d to ASCII":
    let m = search("\xD9\xA1", re("(?P:\\d)"))
    check not m.found

suite "POSIX character classes (extended)":
  test "[:alnum:] matches letter and digit":
    check search("a", re("[[:alnum:]]")).found
    check search("5", re("[[:alnum:]]")).found
    check not search(" ", re("[[:alnum:]]")).found

  test "[:ascii:] matches ASCII only":
    check search("z", re("[[:ascii:]]")).found
    check not search("\xC3\xA9", re("[[:ascii:]]")).found # é

  test "[:blank:] matches space and tab":
    check search(" ", re("[[:blank:]]")).found
    check search("\t", re("[[:blank:]]")).found
    check not search("\n", re("[[:blank:]]")).found

  test "[:cntrl:] matches control char":
    check search("\x01", re("[[:cntrl:]]")).found
    check not search("a", re("[[:cntrl:]]")).found

  test "[:digit:] matches digit":
    check search("9", re("[[:digit:]]")).found
    check not search("a", re("[[:digit:]]")).found

  test "[:graph:] matches printable non-space":
    check search("!", re("[[:graph:]]")).found
    check not search(" ", re("[[:graph:]]")).found

  test "[:lower:] matches lowercase":
    check search("a", re("[[:lower:]]")).found
    check not search("A", re("[[:lower:]]")).found

  test "[:upper:] matches uppercase":
    check search("A", re("[[:upper:]]")).found
    check not search("a", re("[[:upper:]]")).found

  test "[:print:] matches printable including space":
    check search(" ", re("[[:print:]]")).found
    check search("a", re("[[:print:]]")).found
    check not search("\x01", re("[[:print:]]")).found

  test "[:space:] matches whitespace":
    check search("\n", re("[[:space:]]")).found
    check search("\t", re("[[:space:]]")).found
    check not search("a", re("[[:space:]]")).found

  test "[:xdigit:] matches hex digits":
    check search("f", re("[[:xdigit:]]")).found
    check search("A", re("[[:xdigit:]]")).found
    check not search("g", re("[[:xdigit:]]")).found

  test "[:word:] matches word chars":
    check search("_", re("[[:word:]]")).found
    check search("a", re("[[:word:]]")).found
    check not search(" ", re("[[:word:]]")).found

  test "[:^digit:] negated POSIX class":
    check search("a", re("[[:^digit:]]")).found
    check not search("5", re("[[:^digit:]]")).found

suite "Nested character classes and Unicode properties":
  test "nested character class [[a-z]]":
    check search("m", re("[[a-z]]")).found
    check not search("5", re("[[a-z]]")).found

  test "nested negated class [[^0-9]]":
    check search("a", re("[[^0-9]]")).found
    check not search("5", re("[[^0-9]]")).found

  test "nested class in intersection [a-z&&[[^aeiou]]]":
    check search("b", re("[a-z&&[[^aeiou]]]")).found
    check not search("e", re("[a-z&&[[^aeiou]]]")).found

  test "\\p{Lu} uppercase letter":
    check search("A", re("\\p{Lu}")).found
    check not search("a", re("\\p{Lu}")).found

  test "\\p{Ll} lowercase letter":
    check search("a", re("\\p{Ll}")).found
    check not search("A", re("\\p{Ll}")).found

  test "\\p{Nd} decimal digit":
    check search("7", re("\\p{Nd}")).found
    check not search("a", re("\\p{Nd}")).found

  test "\\p{Sc} currency symbol":
    check search("$", re("\\p{Sc}")).found
    check not search("a", re("\\p{Sc}")).found

  test "\\p{Upper} matches the derived Uppercase property":
    check search("A", re("\\p{Upper}")).found
    check search("\u00c0", re("\\p{Upper}")).found # LATIN CAPITAL LETTER A WITH GRAVE
    # Other_Uppercase, i.e. uppercase but not category Lu
    check search("\u2160", re("\\p{Upper}")).found # ROMAN NUMERAL ONE (Nl)
    check search("\u24b6", re("\\p{Upper}")).found # CIRCLED LATIN CAPITAL A (So)
    check not search("a", re("\\p{Upper}")).found
    check not search("\u2170", re("\\p{Upper}")).found # SMALL ROMAN NUMERAL ONE
    check not search("\u01c5", re("\\p{Upper}")).found # Dz WITH CARON (Lt)
    check not search("1", re("\\p{Upper}")).found

  test "\\p{Lower} matches the derived Lowercase property":
    check search("a", re("\\p{Lower}")).found
    check search("\u00e0", re("\\p{Lower}")).found # LATIN SMALL LETTER A WITH GRAVE
    # Other_Lowercase, i.e. lowercase but not category Ll
    check search("\u2170", re("\\p{Lower}")).found # SMALL ROMAN NUMERAL ONE (Nl)
    check search("\u00aa", re("\\p{Lower}")).found # FEMININE ORDINAL INDICATOR (Lo)
    check search("\u02b0", re("\\p{Lower}")).found # MODIFIER LETTER SMALL H (Lm)
    check not search("A", re("\\p{Lower}")).found
    check not search("\u2160", re("\\p{Lower}")).found # ROMAN NUMERAL ONE
    check not search("\u01c5", re("\\p{Lower}")).found # Dz WITH CARON (Lt)
    check not search("1", re("\\p{Lower}")).found

  test "\\P{Upper} is the complement of \\p{Upper}":
    check search("a", re("\\P{Upper}")).found
    check not search("A", re("\\P{Upper}")).found

  test "\\P{Lower} is the complement of \\p{Lower}":
    check search("A", re("\\P{Lower}")).found
    check not search("a", re("\\P{Lower}")).found

  test "(?P) restricts \\p{Upper}/\\p{Lower} to ASCII":
    check search("A", re("(?P:\\p{Upper})")).found
    check not search("\u00c0", re("(?P:\\p{Upper})")).found
    check search("a", re("(?P:\\p{Lower})")).found
    check not search("\u00e0", re("(?P:\\p{Lower})")).found

  test "\\p{Upper}/\\p{Lower} inside a character class":
    check search("A", re("[\\p{Upper}]")).found
    check not search("a", re("[\\p{Upper}]")).found
    check search("a", re("[\\p{Lower}0-9]")).found
    check search("5", re("[\\p{Lower}0-9]")).found
    check not search("A", re("[\\p{Lower}0-9]")).found

suite "Lookbehind edge cases":
  test "negative lookbehind at string start succeeds":
    let m = search("abc", re("(?<!x)abc"))
    check m.found
    check m.boundaries[0] == 0 .. 3

  test "lookbehind in alternation":
    let m = search("xb", re("(?<=x)b|(?<=y)b"))
    check m.found
    check m.boundaries[0] == 1 .. 2

  test "lookbehind alternation second branch":
    let m = search("yb", re("(?<=x)b|(?<=y)b"))
    check m.found
    check m.boundaries[0] == 1 .. 2

  test "lookbehind alternation no match":
    let m = search("zb", re("(?<=x)b|(?<=y)b"))
    check not m.found

  test "lookbehind with subroutine call containing an absent function is ok":
    # The rule a call reaches is the one written in place: the absent
    # function is allowed in a look-behind body, as in Oniguruma.
    check search("xabc", re("(?<=\\g<1>)((?~abc))")).matchSpan == 0 .. 1
    check search("xabc", re("(?<=\\g<g>)(?<g>(?~abc))")).matchSpan == 0 .. 1
    check search("ab", re("(?<=\\g<1>)((?~))")).matchSpan == 0 .. 0

  test "lookbehind with subroutine call containing a (?~|...) form raises":
    for pattern in ["(?<=(?1))((?~|))", "(?<=(?1))((?~|a))", "(?<=(?&g))(?<g>(?~|a))"]:
      expect(RegexError):
        discard re(pattern)
    # So does one inside an absent function there, as Oniguruma has it.  The
    # absent function alone, nested or not, is fine.
    for pattern in ["(?<=\\g<1>)((?~(?~|a)))", "(?<=\\g<1>)((?~a(?~|)))"]:
      expect(RegexError):
        discard re(pattern)
    discard re("(?<=\\g<1>)((?~(?~a)))")

  test "so does one reached through two calls or more, unlike in Oniguruma":
    # Oniguruma checks only the first call level (``check_called_node_in_look_behind``
    # has no case for a call), so it compiles these, and the range clear
    # then escapes the look-behind and stays widened after it.  That reads
    # as an oversight rather than a rule, so reni keeps rejecting them,
    # however deep the call.
    for pattern in [
      "(?<=\\g<1>)(\\g<2>)((?~|))", "(?<=\\g<1>)(\\g<2>)((?~|a))",
      "(?<=\\g<1>)(\\g<2>)(\\g<3>)((?~|a))", "(?~|b)a(?:(\\g<2>)((?~|))){0}(?<=\\g<1>)b",
    ]:
      expect(RegexError):
        discard re(pattern)

  test "a look-behind body may not hold an end anchor or a look-ahead":
    # Oniguruma 6.9.10 rejects these in ``check_node_in_look_behind``, with
    # "invalid pattern in look-behind".  ``(*FAIL)`` is not a look-ahead
    # there, though reni reads it as ``(?!)``.
    for pattern in [
      "(?<=a\\z)", "(?<!a\\z)", "(?<=a\\Z)", "(?<!a\\Z)", "(?<=a(?=b))", "(?<!a(?=b))",
      "(?<=a(?!b))", "(?<!a(?!b))", "(?<=a(?=b)|c)", "(?<=(?!))", "(?<=(?:a\\z)+)",
      "(?<=(?>a\\z))", "(?<=(?i)a\\z)", "(?=(?<=a\\z))", "(?<!(?~a\\z))",
      "(?<=(?(1)a\\z|b))(a)", "(?<=(?(1)(?=a)|b))(a)",
    ]:
      expect(RegexError):
        discard re(pattern)
    # A look-ahead condition is a look-ahead in the body.  Oniguruma cannot
    # spell it, but it rejects its own ``(?((?=a))a|b)`` here.
    for pattern in ["(?<=(?(?=a)a|b))", "(?<!(?(?!a)a|b))"]:
      expect(RegexError):
        discard re(pattern)

  test "nor a (?~|...) form, in place or in a look-behind condition":
    # Oniguruma accepts the absent expression ``(?~|a|b)`` here; reni does not
    # run it inside a look-behind.  It cannot spell the conditions.
    for pattern in [
      "(?<=(?~|))", "(?<=(?~|a))", "(?<!(?~|a))", "(?<=(?~|a|b))", "(?<=(?<=(?~|a)))",
      "(?<=(?~(?~|a)))", "(?(?<=(?~|a))x|y)", "(?(?<!(?~|))x|y)", "(?(?<=(?~|a|b))x|y)",
    ]:
      expect(RegexError):
        discard re(pattern)
    discard re("(?(?<=(?~a))x|y)")

  test "a positive look-behind may not hold a negative one":
    # Each look-behind checks its whole body under its own polarity, nested
    # look-behinds included, so the positive one in the middle of the last
    # pattern rejects the negative one inside it.
    for pattern in [
      "(?<=(?<!a)b)", "(?<=(?<=(?<!a)))", "(?<=(?<!(?<!a)))", "(?<=(?(?<!a)a|b))",
      "(?<!(?<=(?<!a)))",
    ]:
      expect(RegexError):
        discard re(pattern)

  test "a negative look-behind may not hold a capture":
    for pattern in [
      "(?<!(a))", "(?<!(?<n>a))", "(?<!c|(a))", "(?<!(?<=(a)))", "(?<!(?(1)(a)|b))(a)",
      "(?<!(?~(a)))",
    ]:
      expect(RegexError):
        discard re(pattern)
    # The check runs after unnamed groups are demoted, as Oniguruma's does, so
    # a plain group next to a named one is no capture -- unless
    # ``rfCaptureGroup`` keeps it one.
    check search("xb", re("(?<n>x)(?<!(a))b")).matchSpan == 0 .. 2
    expect(RegexError):
      discard re("(?<n>x)(?<!(a))b", {rfCaptureGroup})
    expect(RegexError):
      discard re("(?<n>x)(?<!(?<m>a))")

  test "and may hold the rest, as in Oniguruma":
    for pattern in [
      "(?<=a$)", "(?<=^a)", "(?<=\\Aa)", "(?<=\\Ga)", "(?<=a\\b)", "(?<=a\\B)",
      "(?<=\\y)", "(?<=\\Ka)", "(?<=(?<=a)b)", "(?<!(?<=a)b)", "(?<!(?<!a)b)",
      "(?<!(?<!(?<!a)))", "(?<=(a))", "(?<!(?:a))", "(?<!(?>a))", "(?<!(?i:a))",
      "(?<=(?~a))", "(?<=(?~))", "(?<=(*FAIL))", "(?<!a(*FAIL)|b)", "(?<!(?(1)a|b))(a)",
    ]:
      discard re(pattern)
    # A called body is checked only for absent operators, as there.
    for pattern in [
      "(?<=\\g<1>)(a\\z)", "(?<=\\g<1>)(a(?=b))", "(?<!\\g<1>)(a)",
      "(?<=\\g<1>)((?<!a))",
    ]:
      discard re(pattern)
    # Look-behind conditions, which Oniguruma cannot spell, follow the
    # look-behind rule.
    for pattern in ["(?<=(?(?<=a)a|b))", "(?<!(?(?<!a)a|b))"]:
      discard re(pattern)
    check search("bc", re("(?<=a(*FAIL)|b)c")).matchSpan == 1 .. 2

  test "a bad reference is reported before the look-behind, as in Oniguruma":
    # Oniguruma finds a bad reference while parsing and checks a look-behind
    # body while tuning, so the reference is what it reports.
    for (pattern, message) in [
      ("(?<!(a))\\5", "invalid group reference"),
      ("(?<!(a))\\k<zz>", "undefined name reference"),
      ("(?<=a\\z)\\g<zz>", "undefined name reference"),
      ("(?<=(?~|a))\\5", "invalid group reference"),
      ("(?<=(?~|))\\g<zz>", "undefined name reference"),
    ]:
      check message in compileError(pattern)

  test "the look-behind error gives where the rejected node starts":
    # A byte offset, as the parser's errors give.  A named group demotes the
    # unnamed ones, which builds the look-arounds, calls and absent operators
    # anew, so those rows check that their positions survive it.  An absent
    # operator reached through a call is reported at the call.  A bare-name
    # condition is parsed from its own text, and its rows check that the
    # offset is still the pattern's, even for a node at the start of the name.
    # The last row calls a clean group again before a group that is not, so
    # the answer kept for the first call does not stand in for the second.
    for (pattern, pos) in [
      ("(?<=a\\z)", 5),
      ("(?<!a(?=b))", 5),
      ("(?<=(?<!a)b)", 4),
      ("(?<!c|(a))", 6),
      ("(?<!(?<n>a))(?<m>b)", 4),
      ("(?<=(?~|a))", 4),
      ("(?<=\\g<1>)((?~|a))", 4),
      ("(?<=(?(?=a)a|b))", 6),
      ("(?<=日本\\z)", 10),
      ("(?<n>x)(?<!c(?=a))", 12),
      ("(?<n>x)(?<=c(?~|a))", 12),
      ("(?<n>(?~|a))(?<=c\\g<n>)", 17),
      ("(?<=xyz(?(a\\z)b|c))", 11),
      ("(?<=xyz(?(\\z)b|c))", 10),
      ("(?<=\\g<1>)(?<=\\g<1>\\g<2>)(a)((?~|b))", 19),
    ]:
      check compileError(pattern) == "invalid pattern in look-behind at position " & $pos

  test "lookahead with subroutine call containing absent is ok":
    discard re("(?=(?1))((?~x))")

  test "negative lookbehind with alternation of different fixed lengths":
    # "abcd" (4 bytes) matches before "ef"
    let m1 = search("abcdef", re("(?<!ab|abcd)ef"))
    check not m1.found

    # "ab" (2 bytes) matches before "ef"
    let m2 = search("abef", re("(?<!ab|abcd)ef"))
    check not m2.found

    # neither alternative matches before "ef"
    let m3 = search("xxef", re("(?<!ab|abcd)ef"))
    check m3.found
    check m3.boundaries[0] == 2 .. 4

  test "negative lookbehind with alternation same length":
    let m1 = search("abxy", re("(?<!ab|cd)xy"))
    check not m1.found

    let m2 = search("cdxy", re("(?<!ab|cd)xy"))
    check not m2.found

    let m3 = search("zzxy", re("(?<!ab|cd)xy"))
    check m3.found

  test "a look-behind that may take more than 65,535 characters is rejected":
    # Oniguruma's ``LOOK_BEHIND_MAX_CHAR_LEN``, held to the reduced body
    # before it is dropped or divided, positive or negative: ``a{0,65536}b``
    # reduces to ``b``, and ``(?:a{65536})?`` would drop.  A body that
    # divides is held to it again piece by piece, ``xy*|a{65536}`` passing as
    # a whole; one that drops, or whose later branch varies, never divides.
    for pattern in [
      "(?<=a{65536})", "(?<!a{65536})", "(?<=a{65536,})", "(?<=(?:aa){32768})",
      "(?<=(?:a{65536})?)", "(?<=b|a{65536})", "(?<!b|a{65536})", "(?<=\\R{40000})",
      "(a)(?<=\\1{65536})", "(a)(?<=b|\\1{65536})", "(a)(?<!b|\\1{65536})",
      "(?<=xy*|a{65536})", "(?<!xy*|a{65536})", "(?<=a{65536}y*|b)",
      "(?<=(?:xy*|a{65536})|b)", "(?<!(?:xy*|a{65536}))", "(a)(?<=\\1y*|a{65536})",
      "(a)(?<!\\1y*|a{65536})",
    ]:
      check compileError(pattern) == "invalid pattern in look-behind"
    for pattern in [
      "(?<=a{65535})", "(?<=a{65535,})", "(?<=a{1,65536})", "(?<=a{0,65536}b)",
      "(a)(?<!\\1{65535}|b)", "(?<=xy*|a{65535})", "(?<=xy*||a{65536})",
      "(?<!xy*||a{65536})", "(?<=xy*|(?:a{65536}|b))",
    ]:
      check compileError(pattern) == ""
    # The longest the matcher steps back over, on a marked body.
    let subject = "a".repeat(65536)
    check search(subject, re("(a)(?<=\\1{65535})")).matchSpan == 65534 .. 65535

suite "a look-behind alternation retries only where Oniguruma divides it":
  # A look-behind commits to its first match, as any assertion does, except
  # where Oniguruma divides one whose body is an alternation into one
  # look-behind per branch -- ``(?<=A|B)`` into ``(?<=A)|(?<=B)`` -- and only
  # then is a later branch tried once the continuation fails.  It divides
  # when every branch after the first has a fixed length and the lengths are
  # not all the same (``CHAR_LEN_TOP_ALT_FIXED`` in ``tune_look_behind``).
  # Every answer below is libonig 6.9.10's.

  test "branches of one length commit to the first that matches":
    check not search("bb", re("(?<=b|(b))\\1")).found
    check not search("bb", re("(?<=x|b|(b))\\1")).found
    check not search("bb", re("(?<=(?:b|(b)))\\1")).found

  test "branches of different lengths are retried":
    let m = search("bb", re("(?<=xy|b|(b))\\1"))
    check m.matchSpan == 1 .. 2
    check m.boundaries[1] == 0 .. 1
    let n = search("abab", re("(?<=b|(.b))\\1"))
    check n.matchSpan == 2 .. 4
    check n.boundaries[1] == 0 .. 2

  test "the first branch is not measured":
    # A variable first branch still divides the look-behind; a variable
    # later one keeps it whole.
    let m = search("bb", re("(?<=(b)+|(b))\\2"))
    check m.matchSpan == 1 .. 2
    check m.boundaries[1] == UnsetSpan
    check m.boundaries[2] == 0 .. 1
    check not search("bb", re("(?<=(b)|(b)+)\\2")).found

  test "lengths are counted in characters, not bytes":
    check not search("\xC3\xA9\xC3\xA9", re("(?<=\xC3\xA9|(.))\\1")).found

  test "a nested alternation divides again":
    let m = search("aaa", re("(?<=(?:a|(.)a)|xyz)\\1"))
    check m.matchSpan == 2 .. 3
    check m.boundaries[1] == 0 .. 1

  test "a branch is measured once its leading repeats are pinned":
    # ``a*a`` pins to ``a``, so both branches are one character long...
    check not search("aa", re("(?<=a*a|(a))\\1")).found
    # ...but ``b*a`` is ``(?>b*)a`` by then, which is no repeat to pin.
    let m = search("aa", re("(?<=b*a|(a))\\1"))
    check m.matchSpan == 1 .. 2
    check m.boundaries[1] == 0 .. 1
    # Under case folding ``\u017F`` is the class of ``s``, ``S`` and itself,
    # which Oniguruma does not hold apart from the class of ``\xE9``: neither
    # stays inside ASCII.  So ``\u017F*`` pins, and the branch is fixed.
    let f = search("b\xC3\xA9b", re("(?i)(?<=b(.)|\xC5\xBF*\xC3\xA9)(?(1)b|x)"))
    check f.matchSpan == 3 .. 4
    check f.boundaries[1] == 1 .. 3
    check not search("b\xC3\xA9b", re("(?i)(?<=b(.)|a*\xC3\xA9)(?(1)b|x)")).found
    # ``(?I)`` holds ``[k]`` apart from the Kelvin sign U+212A, so ``[k]*`` is
    # possessive in front of it and stays: the first branch is variable and
    # the look-behind divides.  Under plain ``(?i)`` they fold together, the
    # repeat pins, and every branch is one character long.
    let k = search("bb", re("(?iI)(?<=[k]*\xE2\x84\xAA|b|(b))\\1"))
    check k.matchSpan == 1 .. 2
    check k.boundaries[1] == 0 .. 1
    check not search("bb", re("(?i)(?<=[k]*\xE2\x84\xAA|b|(b))\\1")).found

  test "a look-behind that surely matches empty is dropped":
    # ``(?<=(a)|)`` always holds, so Oniguruma drops it and never sets the
    # group...
    let m = search("ax", re("(?<=(a)|)x"))
    check m.matchSpan == 1 .. 2
    check m.boundaries[1] == UnsetSpan
    # ...unless something reads the group.
    let r = search("axa", re("(?<=(a)|)x\\1"))
    check r.matchSpan == 1 .. 3
    check r.boundaries[1] == 0 .. 1
    # ``(?(1))`` is a bare assertion there, which can fail: no drop.
    check not search("c", re("(Q)|(?<=a|(?(1))|b)c")).found

  test "a reference counts even from a look-behind that is dropped":
    # Oniguruma marks the groups something refers to before it tunes any
    # look-behind, so the reference in the first one keeps the second whole,
    # though the first is dropped.
    for pattern in ["(?<=(?(1)x)|)(?<=(a)|)x", "(?<=\\1{0}|)(?<=(a)|)x"]:
      let m = search("ax", re(pattern))
      check m.matchSpan == 1 .. 2
      check m.boundaries[1] == 0 .. 1

  test "a look-behind inside is dropped before the one around it is measured":
    # ``(?<=a*)`` is dropped first and leaves an empty branch, so the body
    # around it surely matches empty and is dropped too.
    let m = search("bx", re("(?<=(b)|(?<=a*))x"))
    check m.matchSpan == 1 .. 2
    check m.boundaries[1] == UnsetSpan

  test "a group is measured once, however many references read it":
    # Each group of ``(a)(\1\1)(\2\2)...`` reads the one before it twice.
    # Measured afresh through every reference, the last look-behind cost
    # twice as much per group, and forty of them would not compile.
    var pattern = "(a)"
    for i in 2 .. 40:
      pattern.add "(\\" & $(i - 1) & "\\" & $(i - 1) & ")"
    pattern.add "(?<=x|\\40)"
    check not search("ax", re(pattern)).found

suite "look-behind body window":
  # A look-behind body is matched forward from a candidate start and has to
  # end exactly where the look-behind sits, but Oniguruma also refuses it the
  # subject past that position: the body takes what fits in the window instead
  # of running past it.  It only shows on a body that will not give the
  # overshoot back -- an atomic group, a possessive repeat, and so the
  # possessive repeat an inverted range compiles into.

  test "an atomic body takes only what the window holds":
    # ``\w{2,3}`` would take all of "abc" and then fail the end check at 2.
    let m = search("abc", re("(?<=(?>\\w{2,3}))c"))
    check m.found
    check m.boundaries[0] == 2 .. 3

  test "an inverted range in a look-behind is the same shape":
    # ``{3,2}`` is ``{2,3}`` possessive, so it overshoots the same way.
    let m1 = search("abc", re("(?<=\\w{3,2})c"))
    check m1.found
    check m1.boundaries[0] == 2 .. 3

    let m2 = search("ac", re("(?<=\\w{2,1})c"))
    check m2.found
    check m2.boundaries[0] == 1 .. 2

  test "the window is what the body captured":
    let m = search("abc", re("(?<=((?>\\w{2,3})))c"))
    check m.found
    check m.boundaries[1] == 0 .. 2

  test "a negative look-behind sees the clipped body too":
    # The body now matches, so the assertion fails -- before the clip the
    # overshoot made it succeed.
    check not search("abc", re("(?<!(?>\\w{2,3}))c")).found
    check not search("abc", re("(?<!\\w{3,2})c")).found

  test "an alternation look-behind clips each alternative":
    for pattern in ["(?<=zz|(?>\\w{2,3}))c", "(?<=(?>\\w{2,3})|zz)c"]:
      let m = search("abc", re(pattern))
      check m.found
      check m.boundaries[0] == 2 .. 3

  test "the clip is by character, not by byte":
    let m = search("\xC3\xA1bc", re("(?<=(?>\\w{2,3}))c"))
    check m.found
    check m.boundaries[0] == 3 .. 4

  test "the window does not hand the body a match it has to earn":
    # ``(?>a*)`` eats both a's and the trailing ``a`` then finds nothing
    # left, at every start: clipping the end is not backtracking.
    check not search("aab", re("(?<=(?>a*)a)b")).found
    check not search("abcx", re("(?<=(?>ab|abc))x")).found

  test "the end anchors read past the clip":
    # Oniguruma answers ``$``, ``\z``, ``\Z`` and ``\b`` inside a look-behind
    # from the real subject, so the window's edge is no end of string and no
    # word boundary.  ``\z`` and ``\Z`` are rejected in a look-behind body but
    # not in a body it calls, so they are reached through a call.
    check not search("aab", re("(?<=\\w{1,2}$)b")).found
    check not search("aab", re("(?<=\\g<1>)b(?:(\\w{1,2}\\Z)){0}")).found
    check not search("aab", re("(?<=\\g<1>)b(?:(\\w{1,2}\\z)){0}")).found
    check not search("aab", re("(?<=\\w{1,2}\\b)b")).found

    # The same position is inside a word, which is what ``\B`` wants.
    let m = search("aab", re("(?<=\\w{1,2}\\B)b"))
    check m.found
    check m.boundaries[0] == 2 .. 3

  test "an empty window at the start of the subject has no word after it":
    # ``\b`` reads the *content* of the next character past the window, but a
    # boundary still needs the window to hold a subject at all: there is no
    # boundary anywhere in an empty string, and the string a windowed body
    # runs against is ``[0, window)``.  A body that matched empty at offset 0
    # leaves nothing there, so there is no boundary.
    #
    # Every one of these writes the ``\b`` with something consuming behind it,
    # which is what keeps it inside the window; the tail case is the test
    # below.
    for pattern in ["(?<=\\ba*)", "(?<=\\ba?)", "(?<=\\b\\w{0,2})", "(?<=\\ba*+)"]:
      let m = search("ab", re(pattern))
      check m.found
      check m.boundaries[0] != 0 .. 0

    let lead = search("ab", re("(?<=\\ba*+)"))
    check lead.found
    check lead.boundaries[0] == 1 .. 1

    # ``\B`` takes the position ``\b`` gives up, and reads the empty window
    # the same way: no boundary in it means ``\B`` holds there.
    for pattern in ["(?<=\\Ba*)", "(?<=\\B\\w{0,2})", "(?<=\\Ba*+)"]:
      let b = search("ab", re(pattern))
      check b.found
      check b.boundaries[0] == 0 .. 0

  test "the absent operator does not widen the window away":
    # The window used to be the same end the absent range narrows, and
    # ``(?~)`` was parsed as the range clear, so an empty match silently
    # undid the whole window.  It is the absent function now, and the window
    # is kept apart from the range anyway.
    for pattern in ["(?<=(?~)(?>\\w{2,3}))c", "(?<=(?~)\\w{3,2})c"]:
      let m = search("abc", re(pattern))
      check m.found
      check m.boundaries[0] == 2 .. 3

    # ...and it is still the no-op it is everywhere else.
    check search("abc", re("(?~)abc")).boundaries[0] == 0 .. 3
    check search("abc", re("(?<=(?~)ab)c")).boundaries[0] == 2 .. 3

  test "a leading repeat of a simple atom takes its fewest iterations":
    # Oniguruma pins a look-behind body's leading repeat to its lower bound
    # and drops it when that is zero -- ``node_reduce_in_look_behind``.  The
    # body has to end where the look-behind sits, so a longer run is never
    # needed: whatever it matches, the shorter one matches by starting nearer.
    # ``(?<=a*\b)`` is ``(?<=\b)``, which is a fixed-length body and so runs
    # against the real subject rather than a window.
    for pattern in [
      "(?<=a*\\b)a", "(?<=\\w*\\b)a", "(?<=\\w{0,2}\\b)a", "(?<=a*?\\b)a",
      "(?<=z*\\b)a", "(?<=a*b*\\b)a",
    ]:
      let m = search("abcd", re(pattern))
      check m.found
      check m.boundaries[0] == 0 .. 1

    # Pinned, not deleted, when the lower bound is not zero: ``\w{1,3}`` is
    # ``\w{1}`` and ``\w{3,4}`` is ``\w{3}``, which "abc" has no room for.
    check search("abc", re("(?<=\\w{1,3})c")).boundaries[0] == 2 .. 3
    check search("abc", re("(?<=\\w{2,3})c")).boundaries[0] == 2 .. 3
    check search("abc", re("(?<=[a-z]{1,3})c")).boundaries[0] == 2 .. 3
    check not search("abc", re("(?<=\\w{3,4})c")).found

    # Pinning sees through a bare group the same way emptying does:
    # ``(?:ab){1,2}`` is ``(?:ab){1}``.
    check search("abcabc", re("(?<=(?:ab){1,2}c)")).boundaries[0] == 3 .. 3

    # The walk is along the *front* and stops at the first element it does not
    # empty, so a repeat written behind anything is left alone.
    check not search("abcd", re("(?<=\\ba*)a")).found
    check not search("abcd", re("(?<=a*\\bz*)a")).found
    check not search("abcd", re("(?<=\\bz*a*)a")).found

    # A bare ``(?:...)`` is no obstacle -- onig's parser has taken it away
    # before its reducer runs -- and each alternative is its own body.
    for pattern in [
      "(?<=(?:a*\\b))a", "(?<=(?:(?:a*\\b)))a", "(?<=a*(?:\\b))a", "(?<=a*\\b\\b)a",
      "(?<=a*\\b(?:))a", "(?<=a*\\b|zz)a", "(?<=zz|a*\\b)a", "(?<=(?:a*\\b|zz))a",
    ]:
      let m = search("abcd", re(pattern))
      check m.found
      check m.boundaries[0] == 0 .. 1

    # The group is transparent to the reducer, not just around the body: a
    # string behind one is still a string, and a repeat behind one is still
    # the front element, so both pin to nothing and the body goes unclipped.
    for pattern in ["(?<=(?:ab)*\\b)a", "(?<=(?:a*)\\b)a", "(?<=z*(?:a*b*)\\b)a"]:
      let m = search("abcd", re(pattern))
      check m.found
      check m.boundaries[0] == 0 .. 1

    # A sequence in one is spliced into the sequence around it -- except as
    # its first element, which onig's parser keeps as a node of its own, and
    # the walk stops there.  So does it at an empty group, wherever it stands.
    # Each of these keeps a repeat, and with it the window.
    for pattern in [
      "(?<=(?:a*b*)\\b)a", "(?<=(?:a*\\b)\\b)a", "(?<=a*(?:)b*\\b)a", "(?<=(?:)a*\\b)a"
    ]:
      check not search("abcd", re(pattern)).found
    check search("abcd", re("(?<=a*(?:)\\b)a")).boundaries[0] == 0 .. 1
    check search("a", re("(?<!(?:a*\\b)\\b)a")).boundaries[0] == 0 .. 1

    # Under case folding a string inside a look-behind is one class per
    # character, a sequence by the time the reducer runs, and not a repeat
    # body it pins.  One with no character to fold stays a string.
    check not search("a", re("(?i)(?<=(?:ab)*\\b)a")).found
    check search("a", re("(?i)(?<!(?:ab)*\\b)a")).boundaries[0] == 0 .. 1
    check search("a", re("(?i)(?<=(?:12)*\\b)a")).boundaries[0] == 0 .. 1

    # A backreference behind the repeat is simple too, so it pins the same
    # way: the reduced body holds at ``0`` in "a" where the window would deny
    # it.
    check search("a", re("(?<=\\1*\\b)(a)")).boundaries[0] == 0 .. 1

    # ...while what is not simple behind one stays variable and clipped: a
    # capture, and an alternation, stop the walk where a string does not.
    check not search("abcd", re("(?<=(a)*\\b)a")).found
    check not search("abcd", re("(?<=(?:a|b)*\\b)a")).found

    # ``\B`` reads itself false where ``\b`` reads true, so the reduced body
    # has nowhere to end in "a", which has a boundary at 0.
    check not search("a", re("(?<=\\w*\\B)")).found
    check search("xay", re("(?<!a*\\B).")).boundaries[0] == 0 .. 1

    # The negative reads the same body, so the two stay complements.
    check not search("abcd", re("(?<!a*\\b)a")).found

  test "a repeat the reduction does not reach keeps its window":
    # The reduction is a quantifier over a string, plain char type, char class
    # or backreference, and nothing else.  A possessive repeat, an atomic
    # group, ``\X`` and ``\R`` all survive it, the body stays
    # variable-length, and a variable-length body runs clipped to the position
    # it must end at -- where ``\b`` at offset 0 reads an empty clip and
    # refuses.
    check search("ab", re("(?<=a*\\b)")).boundaries[0] == 0 .. 0
    for pattern in [
      "(?<=a*+\\b)", "(?<=a?+\\b)", "(?<=(?>a*)\\b)", "(?<=\\X*\\b)", "(?<=\\R*\\b)"
    ]:
      let m = search("ab", re(pattern))
      check m.found
      check m.boundaries[0] == 2 .. 2

    for pattern in ["(?<=a*+\\b)a", "(?<=(?>a*)\\b)a"]:
      check not search("abcd", re(pattern)).found
      check not search("axac", re(pattern)).found
    check search("axac", re("(?<=a*\\b)a")).boundaries[0] == 0 .. 1

    # ``\B`` is the complement under the same clip rather than a third answer,
    # so these three part company at 0 the other way round.
    check search("ab", re("(?<=a*\\B)")).boundaries[0] == 1 .. 1
    check search("ab", re("(?<=a*+\\B)")).boundaries[0] == 0 .. 0
    check search("ab", re("(?<=(?>a*)\\B)")).boundaries[0] == 0 .. 0

    # The window still bounds what such a body *consumes*, which is what it
    # is for: ``(?>\w{2,3})`` may not keep the third byte when the body has to
    # end after two.
    check search("abc", re("(?<=(?>\\w{2,3}))c")).boundaries[0] == 2 .. 3

  test "the reduction reads the node kind, as Oniguruma's table does":
    # ``\X`` and ``\R`` are char types here and nowhere in Oniguruma, which
    # expands both into a subexpression while parsing.  Its reduction table
    # never sees a node it accepts, so the repeat stays and the body keeps
    # its window; reducing it would answer ``0 .. 0`` instead.  A plain char
    # type does reduce, in whatever mode -- an option is not a node kind.
    check search("ab", re("(?<=\\X*\\b)")).boundaries[0] == 2 .. 2
    check search("ab", re("(?<=\\R*\\b)")).boundaries[0] == 2 .. 2
    check search("ab", re("(?y{g})(?<=\\X*\\b)")).boundaries[0] == 2 .. 2
    check search("ab", re("(?y{g})(?<=.*\\b)")).boundaries[0] == 0 .. 0
    check search("ab", re("(?y{w})(?<=.*\\b)")).boundaries[0] == 0 .. 0
    check search("ab", re("(?<=.*\\b)")).boundaries[0] == 0 .. 0
    # A mode written *inside* the body is a node, and the leading run stops
    # at the first element it cannot empty -- so the repeat behind it stays.
    check search("ab", re("(?<=(?y{g}).*\\b)")).boundaries[0] == 2 .. 2

  test "a capturing group stops the reduction where a bare one does not":
    # Oniguruma's reducer walks a list and stops at anything that is not a
    # repeat, a capture included -- and its parser has already removed the
    # bare groups, so only the capture is left to stop it.  A capture *behind*
    # the leading repeat is behind the walk and takes nothing away.
    for pattern in [
      "(?<=a*(\\b))a", "(?<=a*(?<x>\\b))a", "(?<=a*(\\b|\\B))a", "(?<=a*((\\b)))a",
      "(?<=a*(?>\\b))a", "(?<=a*(?:(?>(\\b))))a",
    ]:
      let m = search("abcd", re(pattern))
      check m.found
      check m.boundaries[0] == 0 .. 1
    check search("abcd", re("(?<=a*(\\b))")).boundaries[0] == 0 .. 0

    # Wrapped around the repeat instead, it stops the walk before it starts:
    # the body keeps its ``a*``, stays variable-length, and keeps its window.
    check not search("abcd", re("(?<=(a*\\b))a")).found

    # A ``\g<...>`` says nothing about any of this.  The reduction is a fact
    # about the body it rewrites, not about where that body is run from, so a
    # called group answers what it answers.
    check search("abcd", re("(?<=a*(\\b))a\\g<1>?")).boundaries[0] == 0 .. 1
    check search("abcd", re("(?<=a*(\\b))a\\g<0>?")).boundaries[0] == 0 .. 1

  test "a trailing zero-width shape keeps the body fixed-length":
    # What the reduction leaves has to read as fixed-length for the body to go
    # unclipped, and ``lengthBounds`` is what reads it.  Answering -1 for
    # something that plainly consumes nothing is the failure mode, and it is
    # silent: the look-behind simply stops holding.  ``(?:\b\b)+`` was that
    # -- an unbounded repeat answered -1 without looking at what it repeats --
    # and so was ``(?(...)\b|\b)``, a conditional answering -1 with two
    # branches of the same length.  The repeats are of two ``\b``: Oniguruma
    # repeats no lone anchor.  It agrees on the bounded ones and holds no
    # look-behind through ``(?:\b\b)+``, nor through any other unbounded
    # repeat at least once of a body that consumes nothing (``(\b)+``,
    # ``(?>\b)+``, ``(?:\b\b){2,}``; ``*`` and ``{1,1000}`` hold), so
    # that row is reni's own rule followed through, as are the conditions,
    # which it reads as no conditions at all (-113).  The conditions are
    # look-behinds: a look-ahead condition is a look-ahead in the body, which a
    # look-behind may not hold.
    for pattern in [
      "(?<=a*\\b)a", # the shape they all have to match
      "(?<=a*(?(?<=a)\\b|\\b))a", "(?<=a*(?(?<=z)\\b|\\b))a", "(?<=a*(?:\\b\\b){1,2})a",
      "(?<=a*(?:\\b\\b){1})a", "(?<=a*(?:\\b\\b){2})a", "(?<=a*(?:\\b\\b)+)a",
      "(?<=a*(?:(?:\\b\\b){1,2}){1,2})a",
    ]:
      let m = search("abcd", re(pattern))
      check m.found
      check m.boundaries[0] == 0 .. 1

    # A group-test conditional reads the same way.
    check search("abcd", re("(z)?(?<=a*(?(1)\\b|\\b))")).boundaries[0] == 0 .. 0

    # Branches of *different* lengths leave the body variable, and it is then
    # clipped like any other -- no exemption for the zero-width branch.
    check not search("abcd", re("(?<=a*(?(?<=a)(?:\\b){1,2}|zz))a")).found

    # The negative reads the same body, so the two stay complements.
    check not search("abcd", re("(?<!a*(?(?<=a)\\b|\\b))a")).found
    check not search("abcd", re("(?<!a*(?:\\b\\b){1,2})a")).found

    # A repeat that can consume is not zero-width: a later iteration runs
    # behind the ``\b``, which is ``(?<=a*\bz*)``'s case by another spelling.
    check not search("abcd", re("(?<=a*(?:\\bz*){1,2})a")).found

    # A ``{0}`` repeat consumes nothing whatever it repeats, even when the
    # atom itself has no fixed width: ``\w{0}`` is fixed-length, so the body
    # goes unclipped and holds at ``0``.
    check search("ab", re("(?<=\\w{0}\\b)")).boundaries[0] == 0 .. 0

  test "a piece that consumes nothing earns no window":
    # A body that consumes nothing is fixed-length at zero, whatever it is
    # built from, so it runs against the real subject -- ``(?<=(?>\b))``
    # holds at ``0`` in "ab" exactly as ``(?<=\b)`` does, and a window would
    # deny both.  Oniguruma agrees on every one of these.
    for pattern in [
      "(?<=(?>\\b))", "(?<=(?>\\b)\\b)", "(?<=\\b(?>\\b))", "(?<=(?>(?:)))",
      "(?<=(?>\\b)?)", "(?<=a{0}+\\b)", "(?<=(?>\\b)*+)",
    ]:
      let m = search("ab", re(pattern))
      check m.found
      check m.boundaries[0] == 0 .. 0

    # A piece that does consume still earns one, zero-width neighbours and all.
    check search("abc", re("(?<=\\b(?>\\w{2,3}))c")).boundaries[0] == 2 .. 3

  test "a body that needs no window keeps the real subject's boundaries":
    # A fixed-length body that backtracks gets no window at all, so ``\b``
    # answers from the subject and holds at ``0`` -- where a window would
    # have denied it.  Oniguruma agrees on every one of these, the last three
    # included: an absent operator repeated away leaves no length behind.
    for pattern in [
      "(?<=\\b)", "(?<=^\\b)", "(?<=\\b\\b)", "(?<=(?:)\\b)", "(?<=a{0}\\b)",
      "(?<=\\b|zz)", "(?<=zz|\\b)", "(?<=(?~){0}\\b)", "(?<=(?:(?~a)){0}\\b)",
      "(?<=\\b(?:(?~)){0})",
    ]:
      let m = search("ab", re(pattern))
      check m.found
      check m.boundaries[0] == 0 .. 0

    # ``\B`` is its complement there, as it is outside a look-behind.
    let b = search("ab", re("(?<=\\B)"))
    check b.found
    check b.boundaries[0] == 1 .. 1

  test "an absent operator keeps its body clipped":
    # ``(?~)`` consumes nothing, but a body holding one still runs under a
    # window: the absent operator is not a repeat the reduction touches, so
    # the body stays variable.  ``(?<=(?~)\b)`` answers where the clip leaves
    # a boundary, while the same body without it answers at ``0``.
    check search("ab", re("(?<=\\b)")).boundaries[0] == 0 .. 0
    check search("a", re("(?<=(?~)\\b)")).boundaries[0] == 1 .. 1
    check search("ab", re("(?<=(?~)\\b)")).boundaries[0] == 2 .. 2
    check search("a", re("(?<=\\b(?~))")).boundaries[0] == 1 .. 1
    # Repeated, it is still not fixed-length, unless repeated away.
    check search("a", re("(?<=(?~)+\\b)")).boundaries[0] == 1 .. 1
    check search("a", re("(?<=(?~)*\\b)")).boundaries[0] == 1 .. 1

  test "(?~) does not send a body back to the start of the subject":
    # ``(?~)`` consumes nothing, so it adds nothing to how far back a body may
    # start, even though the body keeps its window.  Counted as unbounded, it
    # had every attempt walk back to 0, and a few thousand characters ran into
    # the step limit.
    check lengthBounds(re("(?~)").ast, {}) == LenBounds(maxLen: 0, fixedLen: -1)
    check lengthBounds(re("(?:(?~))+").ast, {}) == LenBounds(maxLen: 0, fixedLen: -1)
    let s = "cb".repeat(2000)
    for pattern in ["(?<=(?~)a)b", "(?<=(?~)a|zz)b", "(?<=(?~)+a)b"]:
      check not search(s, re(pattern)).found
      check search(s & "ab", re(pattern)).boundaries[0] == 4001 .. 4002

  test "nor does any other absent function that only matches empty":
    # What makes ``(?~)`` match only empty is that its pattern matches
    # wherever it starts, and so does any pattern that cannot fail.  Judged by
    # spelling, these were counted as unbounded and ran into the step limit.
    for pattern in ["(?~(?:))", "(?~a*)", "(?~a?|x)", "(?~(a*))", "(?~(?>a*)b*)"]:
      check lengthBounds(re(pattern).ast, {}) == LenBounds(maxLen: 0, fixedLen: -1)
    let s = "cb".repeat(2000)
    for pattern in ["(?<=(?~(?:))a)b", "(?<=(?~a*)a)b", "(?<=(?~a?|x)a)b"]:
      check not search(s, re(pattern)).found
      check search(s & "ab", re(pattern)).boundaries[0] == 4001 .. 4002
    # A pattern that only might match empty still bounds nothing: the
    # function scans for it like any other.  Spans are libonig 6.9.10's.
    for pattern in ["(?~a*b)", "(?~(?=b))", "(?~\\b)", "(?~a+)"]:
      check lengthBounds(re(pattern).ast, {}) == LenBounds(maxLen: -1, fixedLen: -1)
    check search("aab", re("(?~(?=b))")).boundaries[0] == 0 .. 2
    check search("aab", re("(?~a*b)")).boundaries[0] == 0 .. 0
    # An absent operator in the pattern fails on the scan's path, so
    # ``(?~(?~))`` never finds its pattern and runs to the end, while a repeat
    # can still skip it and match empty.
    check search("ab", re("(?~(?~))")).boundaries[0] == 0 .. 2
    check search("ab", re("(?~(?~)*)")).boundaries[0] == 0 .. 0

  test "nor does one whose pattern is an assertion that always holds":
    # ``\K`` holds wherever it is tried, and so does a positive lookaround
    # whose body matches everywhere -- a look-behind's too, its body being
    # clipped where it has to end.  Left out, these ran into the step limit
    # as ``(?~)`` did.  Spans are libonig 6.9.10's.
    for pattern in [
      "(?~\\K)", "(?~(?=))", "(?~(?<=))", "(?~(?=a*))", "(?~(?<=a*))",
      "(?~(?<=(?>a|)))", "(?~(?=\\K)a*)",
    ]:
      check lengthBounds(re(pattern).ast, {}) == LenBounds(maxLen: 0, fixedLen: -1)
      check search("ab", re(pattern)).boundaries[0] == 0 .. 0
    let s = "cb".repeat(2000)
    for pattern in ["(?<=(?~\\K)a)b", "(?<=(?~(?<=))a)b", "(?<=(?~(?<=a*))a)b"]:
      check not search(s, re(pattern)).found
      check search(s & "ab", re(pattern)).boundaries[0] == 4001 .. 4002
    # One that might fail still scans.
    for pattern in ["(?~(?<=a))", "(?~(?!a))", "(?~(?<!a))", "(?~(?=a+))"]:
      check lengthBounds(re(pattern).ast, {}) == LenBounds(maxLen: -1, fixedLen: -1)
    check search("ab", re("(?~(?<=a))")).boundaries[0] == 0 .. 1
    check search("ab", re("(?~(?!a))")).boundaries[0] == 0 .. 1

  test "a called look-ahead reads past the clip, unlike in Oniguruma":
    # The clip bounds what the body may consume, not what an assertion inside
    # it may look at -- the same line the end anchors are on.  A trailing
    # ``(?=...)`` wants exactly the bytes the window took away.  A look-behind
    # body may not hold a look-ahead, but a body it calls may, and there reni
    # follows PCRE, Perl and Python: the look-ahead sees the real subject.
    # Oniguruma answers it from the window instead, so the two variable-length
    # bodies, ``a?b(?=c)`` and ``a?a(?!c)``, differ there: no match, and (1,2).
    for pattern in [
      "(?<=\\g<1>)c(?:(ab(?=c))){0}", "(?<=\\g<1>)c(?:(a?b(?=c))){0}",
      "(?<=\\g<1>|zz)c(?:(ab(?=c))){0}",
    ]:
      let m = search("abc", re(pattern))
      check m.found
      check m.boundaries[0] == 2 .. 3

    # ...so an assertion and its negation do not both hold at one position.
    check not search("abc", re("(?<!\\g<1>)c(?:(ab(?=c))){0}")).found
    check not search("ac", re("(?<=\\g<1>)c(?:(a(?!c))){0}")).found
    check not search("ac", re("(?<=\\g<1>)c(?:(a?a(?!c))){0}")).found

  test "every alternative reads a called look-ahead past one window, unlike in Oniguruma":
    # The fixed-length and the variable-length alternative have to agree, on
    # the clip and on the look-ahead reading past it.  Oniguruma answers the
    # variable-length rows from the window: no match, then (2,3).
    let m = search("abc", re("(?<=\\g<1>|zz)c(?:(a?b(?=c))){0}"))
    check m.found
    check m.boundaries[0] == 2 .. 3
    check not search("abc", re("(?<!\\g<1>|zz)c(?:(ab(?=c))){0}")).found
    check not search("abc", re("(?<!\\g<1>|zz)c(?:(a?b(?=c))){0}")).found

  test "a grapheme cluster ends at the window too":
    # ``\X`` resolves its cluster forward, so it is one more shape that will
    # not give an overshoot back: over "a" + U+0301 the cluster runs to 3,
    # but a look-behind sitting at 1 only holds the "a".
    let m1 = search("a\xCC\x81", re("(?<=\\X)"))
    check m1.found
    check m1.boundaries[0] == 1 .. 1

    let m2 = search("a\xCC\x81b", re("(?<=\\X)\xCC\x81"))
    check m2.found
    check m2.boundaries[0] == 1 .. 3

    check not search("a\xCC\x81b", re("(?<!\\X)\xCC\x81")).found

    # ``.`` reads one character in grapheme mode too, so the look-behind at 1
    # holds the "a" and the ``.`` takes U+0301.
    let m3 = search("a\xCC\x81b", re("(?y{g})(?<=.)."))
    check m3.found
    check m3.boundaries[0] == 1 .. 3

suite "look-around bodies that write nothing":
  # A body of one class or type is tested in place at each start the
  # look-behind tries, and any other body that writes no group rolls back
  # without a copy of the captures.  Every answer here is libonig 6.9.10's.

  test "a class or type body steps back one character, not one byte":
    check search("\xC3\xA9x", re("(?<=\\w)x")).matchSpan == 2 .. 3
    check not search("-x", re("(?<=\\w)x")).found
    check search("\xE6\x97\xA51", re("(?<=\\p{L})1")).matchSpan == 3 .. 4
    check search("\xE6\x97\xA5z z", re("(?<!\\S)z")).matchSpan == 5 .. 6
    check search("\xC3\xA9foo foo", re("(?<![\\w-])foo")).matchSpan == 6 .. 9
    check search("\xC3\xA9let let", re("(?<![_$[:alnum:]])let")).matchSpan == 6 .. 9
    check search("Fg", re("(?<=[0-9a-fA-F])g")).matchSpan == 1 .. 2

  test "a class body reaches a multi-character fold":
    # Under ``(?i)``, ``[ß]`` stands for "ss" too, two bytes against its own
    # two: the in-place test tries every way the matcher would.
    check search("ssx", re("(?i)(?<=[\xC3\x9F])x")).matchSpan == 2 .. 3
    check search("\xC3\x9Fx", re("(?i)(?<=[\xC3\x9F])x")).matchSpan == 2 .. 3

  test "a divided look-behind tries a class branch in place":
    check search("x", re("(?<=^|[\\s@])x")).matchSpan == 0 .. 1
    check search("a@x", re("(?<=^|[\\s@])x")).matchSpan == 2 .. 3
    check not search("ax", re("(?<=^|[\\s@])x")).found
    check search("\xC3\xAFz", re("(?<=\\d|[\xC3\xA9-\xC3\xAF])z")).matchSpan == 2 .. 3
    check search("...y", re("(?<=\\.\\.\\.|\\w)y")).matchSpan == 3 .. 4

  test "a leaf body's scan has no start at the subject start":
    # A leaf consumes a character, so its scan opens one character back and
    # at position 0 tries nothing: a negative look-behind holds there.
    check search("x", re("(?<!\\w)x")).matchSpan == 0 .. 1
    check not search("x", re("(?<=\\w)x")).found
    check search("z", re("(?<!\\S)z")).matchSpan == 0 .. 1
    check search("let", re("(?<![_$[:alnum:]])let")).matchSpan == 0 .. 3
    check search("1", re("(?<!\\p{L})1")).matchSpan == 0 .. 1
    check search("z", re("(?<!\\d|[\xC3\xA9-\xC3\xAF])z")).matchSpan == 0 .. 1
    check not search("\xC3\xA9z", re("(?<!\\d|[\xC3\xA9-\xC3\xAF])z")).found
    check not search("z", re("(?<=\\d|[\xC3\xA9-\xC3\xAF])z")).found
    check not search("sx", re("(?i)(?<=[\xC3\x9F])x")).found

  test "a one-character body is tried where a character ends at the target":
    # One character back is the only start well-formed text offers, whatever
    # its width; an alternative branch and a (?i) literal get the same.
    check search("ab z", re("(?<!\\S)z")).matchSpan == 3 .. 4
    check search("\xE6\x97\xA5 x", re("(?<!\\w)x")).matchSpan == 4 .. 5
    check not search("\xE6\x97\xA5x", re("(?<!\\w)x")).found
    check search("a\xE6\x97\xA5x", re("(?<=\\p{Han})x")).matchSpan == 4 .. 5
    check search("abx ax -x", re("(?<!ab|\\w)x")).matchSpan == 8 .. 9
    check search("\xE2\x84\xAAx", re("(?i)(?<=k)x")).matchSpan == 3 .. 4
    check search("a\xE2\x84\xAAx", re("(?i)(?<![^k])x")).matchSpan == 4 .. 5

  test "a start further back is still tried over malformed bytes":
    # Not libonig's answers, which are no match: ``\xC3`` declares two bytes,
    # so from it ``"\xC3-"`` reads as one word character ending at ``x``.
    # Only malformed bytes put such a start behind the character before the
    # target, and the scan still tries it, as the full scan did.
    check search("\xC3-x", re("(?<=\\w)x")).matchSpan == 2 .. 3
    check search("\xE6\x97-x", re("(?<=\\w)x")).matchSpan == 3 .. 4

  test "a body of several pieces rolls back without the captures":
    check search("foobar xfoobar -foobar", re("(?<!\\Wfoo|^foo)bar")).matchSpan ==
      11 .. 14
    check search("abde", re("(?<=(?:ab|c)d)e")).matchSpan == 3 .. 4
    check search("acd ab ae", re("a(?!b|cd)")).matchSpan == 7 .. 8
    check search("acd", re("a(?=b|cd)")).matchSpan == 0 .. 1

  test "the groups around a body that writes nothing keep their spans":
    let m1 = search("ab", re("(a)(?<=\\w)(b)"))
    check m1.matchSpan == 0 .. 2
    check m1.boundaries[1] == 0 .. 1
    check m1.boundaries[2] == 1 .. 2
    # The first way, group 1 = "a", passes the look-behind and fails at
    # "c"; the second passes it again and keeps its own span.
    let m2 = search("abc", re("(a|ab)(?<!xb)c"))
    check m2.matchSpan == 0 .. 3
    check m2.boundaries[1] == 0 .. 2
    let m3 = search("abc ac", re("(a|ab)(?<!a\\w)c"))
    check m3.matchSpan == 4 .. 6
    check m3.boundaries[1] == 4 .. 5
    let m4 = search("ab...", re("(\\w+)(?<=\\.\\.\\.|\\w)(?!\\w)"))
    check m4.matchSpan == 0 .. 2
    check m4.boundaries[1] == 0 .. 2

  test "a body that writes a group still keeps it":
    let m = search("bcd", re("(?<=(a|bc))d"))
    check m.matchSpan == 2 .. 3
    check m.boundaries[1] == 0 .. 2

suite "Extended mode edge cases":
  test "(?x) whitespace in character class is literal":
    let m = search(" ", re("(?x)[ ]"))
    check m.found

  test "(?-x) disables extended mode":
    let m = search(" ", re("(?x)(?-x: )"))
    check m.found

suite "Error handling":
  test "unmatched closing paren":
    expect(RegexError):
      discard re("a)")

  test "unterminated character class":
    expect(RegexError):
      discard re("[abc")

  test "empty alternation is valid":
    let m = search("", re("|"))
    check m.found

  test "dangling backslash":
    expect(RegexError):
      discard re("\\")

  test "an unknown Unicode property name is an error":
    # As in Oniguruma (ONIGERR_INVALID_CHAR_PROPERTY_NAME).  It used to match
    # nothing, which hid every name reni lacked.
    for pattern in [
      "\\p{InvalidPropName}", "\\P{Foo}", "\\p{^Foo}", "[\\p{Foo}]", "[\\P{Foo}]",
      "\\p{L&}", "\\p{Lat\u00edn}", "\\p{2}", "\\p{In_Nowhere}",
    ]:
      expect(RegexError):
        discard re(pattern)
    # Spaces do not count, but only a leading ``^`` negates.
    for pattern in ["\\p{ ^Latin}", "\\P{ ^Latin}", "[\\p{ ^Latin}]", "\\p{ }"]:
      expect(RegexError):
        discard re(pattern)
    check compileError("\\p{Foo}").startsWith("invalid character property name {Foo}")
    check compileError("\\p{Fo o}").startsWith("invalid character property name {Fo o}")
    # The error points at the name, past a ``^``, in a class or not.
    for (pattern, at) in [
      ("x\\p{Foo}y", 4),
      ("x\\P{^Foo}y", 5),
      ("[\\p{L|}]", 4),
      ("x[\\P{^Foo}]", 6),
      ("[a[\\p{Foo}]]", 6),
    ]:
      check compileError(pattern).endsWith(" at position " & $at)
    # The empty name, with or without ``^``, gets the same error.
    for pattern in ["\\p{}", "\\P{}", "\\p{^}", "[\\p{}]", "[\\P{^}]"]:
      check compileError(pattern).startsWith("invalid character property name {}")
    # reni's own \p{Posix*} spellings stay.
    check search("a", re("\\p{PosixAlnum}")).found

suite "replace edge cases":
  test "replace ${name with missing closing brace":
    expect RegexError:
      discard replace("abc", re("(\\w+)"), "${1")

  test "replace ${} empty name raises":
    expect RegexError:
      discard replace("abc", re("(\\w+)"), "${}")

  test "replace consecutive named templates":
    check replace("John Smith", re("(?<first>\\w+) (?<last>\\w+)"), "${first} ${last}") ==
      "John Smith"

  test "replace callback with zero-width match":
    let result = replace(
      "abc",
      re(""),
      proc(m: Match, s: string): string =
        "-",
    )
    check result == "-a-b-c-"

  test "replace callback returning empty string":
    let result = replace(
      "a1b2c",
      re("\\d"),
      proc(m: Match, s: string): string =
        "",
    )
    check result == "abc"

  test "replace nonexistent group raises":
    expect RegexError:
      discard replace("abc", re("(\\w+)"), "$2")

suite "split edge cases":
  test "split empty subject":
    check split("", re(",")) == @[""]

  test "split with zero-width pattern":
    # A zero-width separator consumes nothing, so the character the scan has
    # to step over to make progress stays in the field that follows.
    check split("abc", re("(?=\\w)")) == @["", "a", "b", "c"]

suite "graphemeMode backtracking":
  test "graphemeMode does not leak from failed quantifier":
    # (?y{g}) inside a quantifier body that backtracks should not leak
    let m = search("abc", re("(?:(?y{g})x)?abc"))
    check m.found

  test "graphemeMode scoped to flag group body":
    let m = search("abc", re("(?y{g}:x?)abc"))
    check m.found

suite "absent operator nesting":
  # An absent operator narrows the range at the first position its own
  # pattern matches.  Oniguruma reaches that by narrowing and then failing on
  # purpose, so a *nested* absent operator -- whose own tail puts the range
  # back as the failure unwinds through it -- takes the narrowing with it.
  # Every span below is libonig 6.9.x's.
  proc span(subject, pattern: string): Span =
    search(subject, re(pattern)).matchSpan

  const Alphabet = "abcdefghijklmnopqrstuvwxyz"

  test "an empty match of the absent pattern still narrows":
    check span("abc", "(?~)") == 0 .. 0
    check span("abc", "(?~(?:))") == 0 .. 0
    check span("bbb", "(?~a*)") == 0 .. 0
    check span("abc", "(?~(?:a|))") == 0 .. 0
    # A zero-width assertion narrows where it holds and nowhere else.
    check span("abc", "(?~\\b)") == 0 .. 0
    check span("abc", "(?~\\B)") == 0 .. 1

  test "a path that runs an absent operator does not narrow":
    check span("abc", "(?~(?~))") == 0 .. 3
    check span("abc", "(?~(?~|))") == 0 .. 3
    check span("abc", "(?~(?~a))") == 0 .. 3
    check span("abc", "(?~(?~)(?~))") == 0 .. 3
    check span("abc", "(?~a*(?~))") == 0 .. 3
    check span("abc", "(?~(?~)a)") == 0 .. 3
    check span("abc", "(?~(?:(?~)))") == 0 .. 3
    check span("abc", "(?~(?~)|(?~))") == 0 .. 3
    check span(Alphabet, "a(?~(?~)).") == 0 .. 26

  test "but another path to the same position does":
    # The scan backtracks into whatever else the pattern can match, and an
    # absent-free way through narrows as it always did.
    check span("bab", "(?~(?:a|(?~)))") == 0 .. 1
    check span("bab", "(?~(?:(?~)|a))") == 0 .. 1
    check span("xaz", "(?~a|b(?~))") == 0 .. 1
    # Skipping the operator is such a path.
    check span("abc", "(?~(?:(?~))?)") == 0 .. 0
    # And with no other path, nothing narrows.
    check span("xyz", "(?~a|(?~))") == 0 .. 3

  test "a scope that discards its backtracking narrows again":
    # Nothing can unwind back into an atomic group or a lookaround, so the
    # absent operator inside one behaves as it would outside.
    check span("abc", "(?~(?>(?~)))") == 0 .. 0
    check span("abc", "(?~(?=(?~)))") == 0 .. 0
    check span("abc", "(?~(?<=(?~)))") == 0 .. 0

suite "UTF-8 validation":
  test "overlong 2-byte encoding (0xC0 0x80)":
    expect RegexError:
      discard re("\xC0\x80")

  test "overlong 2-byte encoding (0xC1 0xBF)":
    expect RegexError:
      discard re("\xC1\xBF")

  test "overlong 3-byte encoding (U+007F as 3 bytes)":
    expect RegexError:
      discard re("\xE0\x81\xBF")

  test "surrogate codepoint U+D800":
    expect RegexError:
      discard re("\xED\xA0\x80")

  test "surrogate codepoint U+DFFF":
    expect RegexError:
      discard re("\xED\xBF\xBF")

  test "overlong 4-byte encoding (U+FFFF as 4 bytes)":
    expect RegexError:
      discard re("\xF0\x8F\xBF\xBF")

  test "codepoint above U+10FFFF":
    expect RegexError:
      discard re("\xF4\x90\x80\x80")

  test "valid 2-byte (U+0080) accepted":
    let m = search("\xC2\x80", re("\xC2\x80"))
    check m.found

  test "valid 3-byte (U+0800) accepted":
    let m = search("\xE0\xA0\x80", re("\xE0\xA0\x80"))
    check m.found

  test "valid 4-byte (U+10000) accepted":
    let m = search("\xF0\x90\x80\x80", re("\xF0\x90\x80\x80"))
    check m.found

  test "valid 4-byte (U+10FFFF) accepted":
    let m = search("\xF4\x8F\xBF\xBF", re("\xF4\x8F\xBF\xBF"))
    check m.found

suite "Step limit":
  test "catastrophic backtracking hits step limit":
    expect(RegexLimitError):
      discard search("a".repeat(30) & "!b", re("(a+)+b"))

  test "custom step limit":
    expect(RegexLimitError):
      discard search("a".repeat(10) & "!b", re("(a+)+b"), stepLimit = 100)

suite "Match accessors":
  test "matchSpan returns overall match":
    let m = search("hello world", re("world"))
    check m.found
    check m.matchSpan.a == 6
    check m.matchSpan.b == 11

  test "captureSpan returns group span":
    let m = search("abc123", re("([a-z]+)(\\d+)"))
    check m.found
    check m.captureSpan(1) == 0 .. 3
    check m.captureSpan(2) == 3 .. 6

  test "groupCount returns number of capture groups":
    let m = search("abc", re("(a)(b)(c)"))
    check m.found
    check m.groupCount == 3

  test "groupCount is 0 with no captures":
    let m = search("abc", re("abc"))
    check m.found
    check m.groupCount == 0

suite "stepLimit for replace and split":
  test "replace with stepLimit":
    let r = re("\\w+")
    check replace("hello world", r, "X", stepLimit = 1_000_000) == "X X"

  test "replace with stepLimit raises on catastrophic pattern":
    let r = re("(a+)+$")
    expect(RegexLimitError):
      discard replace("aaaaaaaaaaaaaaaaaab", r, "X", stepLimit = 10_000)

  test "replace callback with stepLimit":
    let r = re("\\d+")
    let result = replace(
      "a1b2c3",
      r,
      proc(m: Match, s: string): string =
        "[" & s[m.matchSpan.a ..< m.matchSpan.b] & "]",
      stepLimit = 1_000_000,
    )
    check result == "a[1]b[2]c[3]"

  test "split with stepLimit":
    let r = re(",")
    check split("a,b,c", r, stepLimit = 1_000_000) == @["a", "b", "c"]

  test "split with stepLimit raises on catastrophic pattern":
    let r = re("(a+)+$")
    expect(RegexLimitError):
      discard split("aaaaaaaaaaaaaaaaaab", r, stepLimit = 10_000)

suite "zero-width match iteration":
  test "findAll with empty pattern matches at each position":
    var spans: seq[Span]
    for m in findAll("abc", re("")):
      spans.add m.matchSpan
    check spans.len == 4 # positions 0, 1, 2, 3
    check spans[0] == 0 .. 0
    check spans[1] == 1 .. 1
    check spans[2] == 2 .. 2
    check spans[3] == 3 .. 3

  test "replace with empty pattern inserts between chars":
    check replace("abc", re(""), "-") == "-a-b-c-"

  test "split with zero-width lookahead":
    check split("abc", re("(?=b)")) == @["a", "bc"]

suite "an empty iteration that moves a group a reference reads is progress":
  # An iteration that consumes nothing ends a repetition, except where it
  # changed a group that a backreference or ``(?(n)...)`` reads from outside
  # the repetition: then the next iteration may read it differently, and the
  # repetition goes on (Oniguruma's ``EMPTY_CHECK_END_MEMST``).  Every answer
  # below is libonig 6.9.10's.

  test "a group set by an empty iteration lets the next one consume":
    # The first iteration fails ``a\1`` (group 1 unset) and takes ``()``.
    let m = search("a", re("(?:a\\1|())*"))
    check m.matchSpan == 0 .. 1
    check m.boundaries[1] == 1 .. 1
    check search("a", re("(?:a\\1|())*+")).matchSpan == 0 .. 1
    let lazy = search("a", re("(?:a\\1|())*?$"))
    check lazy.matchSpan == 0 .. 1
    check lazy.boundaries[1] == 0 .. 0

  test "groups up to 31 are watched, past any number of unwatched ones":
    # The groups in front are never read, so only the last group's bit is
    # set.  From group 32 up there is no bit (``MEM_STATUS_LIMIT_ON``), and
    # the empty iteration ends the repetition.  ``\k<n>``, since ``\16`` and
    # up name no group defined yet and read as an octal escape.
    proc emptyRun(groupsBefore: int, reference: string): Span =
      search("a", re("(x)?".repeat(groupsBefore) & "(?:a" & reference & "|())*")).matchSpan

    check emptyRun(15, "\\k<16>") == 0 .. 1
    check emptyRun(30, "\\k<31>") == 0 .. 1
    check emptyRun(31, "\\k<32>") == 0 .. 0

  test "so does a required iteration":
    # No other engine needs the rule for this one: PCRE2 and Perl run both
    # required iterations whatever they consume.
    let m = search("a", re("^(?:a\\1|()){2}$"))
    check m.matchSpan == 0 .. 1
    check m.boundaries[1] == 0 .. 0

  test "and one a reference after the repetition reads":
    let m = search("axa", re("(.*?x?){0,2}x\\1"))
    check m.matchSpan == 0 .. 3
    check m.boundaries[1] == 0 .. 1
    let n = search("qqqqa", re("(q*?){0,2}\\1*a"))
    check n.matchSpan == 0 .. 5
    check n.boundaries[1] == 0 .. 1

  test "a read Oniguruma counts as inside the repetition changes nothing":
    # Oniguruma means to watch only reads from outside, and decides
    # "inside" by parent pointers it sets for the first element of each
    # list and alternation alone.  So a read first in its sequence is
    # inside, and one anywhere later is not.
    let m = search("a", re("(?:\\1a|())*"))
    check m.matchSpan == 0 .. 0
    check m.boundaries[1] == 0 .. 0
    check search("a", re("(?:(?:\\1)a|())*")).matchSpan == 0 .. 0
    check search("a", re("(?:(?:x|\\1)a|())*")).matchSpan == 0 .. 1

  test "only the groups a reference reads count":
    # Groups 3 and 4 are set by iterations that changed nothing watched, and
    # are rolled back with them.
    let m = search("", re("(?:()|()|()|()|()|())*\\2\\5"))
    check m.matchSpan == 0 .. 0
    for i in [1, 2, 5]:
      check m.boundaries[i] == 0 .. 0
    for i in [3, 4, 6]:
      check m.boundaries[i] == UnsetSpan

  test "an empty group moved to another empty span has not changed":
    # A backreference reads an empty span the same wherever it sits.
    let m = search("bb", re("^(?:()|b*?)*?\\1$"))
    check m.matchSpan == 0 .. 2
    check m.boundaries[1] == 0 .. 0

  test "a group in a negative look-around is not watched":
    # ``(?(?!X)...)`` keeps X's captures when X matches, where Oniguruma keeps
    # nothing of a negative look-around (libonig rejects these patterns).
    # Watched, groups 1 and 2 would move each other back and forth at 0
    # forever.
    let m = search("aa", re("(?:(?(?!(a(?!\\2)|aa))x)(?(?!(\\1))x))*\\1\\2"))
    check m.matchSpan == 0 .. 2
    check m.boundaries[1] == 0 .. 1
    check m.boundaries[2] == 0 .. 1

  test "a chain of references through groups compiles in linear time":
    # Whether a repeat may match empty reads each group through every
    # reference to it.  Measured afresh each time, group ``k`` of
    # ``()(\1\1)(\2\2)...`` would cost twice group ``k - 1``: 2^40 walks here.
    var pattern = "()"
    for k in 1 ..< 40:
      pattern.add("(\\" & $k & "\\" & $k & ")")
    pattern.add("(?:\\40)*")
    check search("", re(pattern)).matchSpan == 0 .. 0

  test "a group inside X{1} belongs to the repetition around it":
    # Oniguruma's parser puts X in the place of X{1}, so here ``*`` watches
    # group 1, which ``a\1`` reads from outside it, as it does without the
    # ``{1}``.
    let m = search("a", re("(?:b?(?:a\\1|()){1})*"))
    check m.matchSpan == 0 .. 1
    check m.boundaries[1] == 1 .. 1
    # Group 3 changes in the first iteration, so a second one sets group 2.
    let n = search("", re("(?:(()|(){1}))*\\3"))
    check n.matchSpan == 0 .. 0
    check n.boundaries[2] == 0 .. 0
    check n.boundaries[3] == 0 .. 0
    check search("", re("(?:(((())){1}()|(\\2)))+\\6")).matchSpan == 0 .. 0

suite "a group reads as unset until it closes":
  # Oniguruma clears a group a reference reads as the group opens
  # (``MEM_START_PUSH``), so a reference or a ``(?(n)...)`` inside it finds it
  # unset, on a later iteration too.  PCRE2 and Perl read the span the
  # previous iteration left.  Every answer below is libonig 6.9.10's.

  test "a reference inside its own group fails":
    let m = search("bab", re("(b|a\\1)+"))
    check m.matchSpan == 0 .. 1
    check m.boundaries[1] == 0 .. 1
    check search("bab", re("(?<n>b|a\\k<n>)+")).matchSpan == 0 .. 1

  test "a conditional inside its own group takes the no branch":
    let d = search("bad", re("(b|a(?(1)c|d))+"))
    check d.matchSpan == 0 .. 3
    check d.boundaries[1] == 1 .. 3
    check search("bac", re("(b|a(?(1)c|d))+")).matchSpan == 0 .. 1
    check search("bad", re("(?<n>b|a(?(<n>)c|d))+")).matchSpan == 0 .. 3

  test "an empty iteration that set the group is progress, and the next fails":
    # The first iteration sets group 1, which ``\1`` reads from outside the
    # repetition, so the repetition goes on; the second finds it unset again
    # and ends the same way.
    let m = search("a", re("(a\\1|)*"))
    check m.matchSpan == 0 .. 0
    check m.boundaries[1] == 0 .. 0
    check search("a", re("(a\\1|())*")).matchSpan == 0 .. 0
    let anchored = search("a", re("((?:a\\1|()))*$"))
    check anchored.matchSpan == 1 .. 1
    check anchored.boundaries[1] == 1 .. 1

  test "a reference with a level reads the last span the group closed":
    # ``BACKREF_WITH_LEVEL`` walks the stack for it rather than reading the
    # cleared slot.
    let m = search("bab", re("(b|a\\k<1+0>)+"))
    check m.matchSpan == 0 .. 3
    check m.boundaries[1] == 1 .. 3
    check search("bab", re("(?<n>b|a\\k<n+0>)+")).matchSpan == 0 .. 3

  test "so does it when a plain reference reads the group too":
    # ``\1`` makes the group clear as it opens; the level reference inside
    # still finds the first iteration's "b".
    let m = search("bab", re("(b|a\\k<1+0>)+(?:x\\1)?"))
    check m.matchSpan == 0 .. 3
    check m.boundaries[1] == 1 .. 3
    check search("bab", re("(?<n>b|a\\k<n+0>)+(?:x\\k<n>)?")).matchSpan == 0 .. 3
    # The plain reference inside the group still finds it unset.
    check search("bab", re("(b|a\\1)+(?:x\\k<1+0>)?")).matchSpan == 0 .. 1

  test "a call closes the group for the caller still inside it":
    let m = search("bbaa", re("(a|b\\g<1>\\1)"))
    check m.matchSpan == 1 .. 4
    check m.boundaries[1] == 1 .. 4

  test "a group given up on gets back the span it held":
    # The second iteration opens group 1 again.  When ``\1`` fails after it,
    # backtracking out of the group puts the first iteration's "b" back, and
    # ``\1`` reads that.
    let m = search("bb", re("(?:(b|cx))*\\1"))
    check m.matchSpan == 0 .. 2
    check m.boundaries[1] == 0 .. 1

suite "a name reads the groups declared before it":
  # Oniguruma looks a name up as it parses the reference, so ``\k<n>`` and
  # ``(?(<n>)...)`` read the groups called ``n`` opened by then, the one they
  # sit in too, and none declared later.  Every answer below is libonig
  # 6.9.10's but the last test's, a pattern it rejects.

  test "a backreference does not read a later group of its name":
    # On the first iteration ``\k<n>`` finds only the first ``n``, unset.
    let m = search("aab", re("(?<n>x)?(?:\\k<n>b|(?<n>a))+"))
    check m.matchSpan == 0 .. 2
    check m.boundaries[1] == UnsetSpan
    check m.boundaries[2] == 1 .. 2
    let n = search("a", re("(?<n>x)?(?<n>y)?(?:a\\k<n>|(?<n>))*"))
    check n.matchSpan == 0 .. 0
    check n.boundaries[3] == 0 .. 0

  test "nor does a conditional":
    let m = search("bcac", re("(?<n>x)?(?:(?(<n>)a|b)(?<n>c))+"))
    check m.matchSpan == 0 .. 2
    check m.boundaries[2] == 1 .. 2
    check search("bcac", re("(?<n>x)?(?:(?('n')a|b)(?<n>c))+")).matchSpan == 0 .. 2

  test "a later group of the name is not watched by a repetition":
    # Setting the second ``n`` changes nothing ``\k<n>`` reads, so the first
    # iteration, empty, ends the repetition.
    let m = search("a", re("(?<n>)\\k<n>(?<n>|a){2}$"))
    check m.matchSpan == 0 .. 1
    check m.boundaries[2] == 1 .. 1
    # The second iteration's condition finds the first ``m`` open, so unset,
    # and does not see the second, set by the first iteration.
    let n = search("b", re("(?<m>(?(<m>)b|(?<m>)))+\\k<m>"))
    check n.matchSpan == 0 .. 0
    check n.boundaries[1] == 0 .. 0

  test "a name no group has yet reads the later one":
    # libonig rejects these (ONIGERR_UNDEFINED_NAME_REFERENCE); reni reads
    # every group so named, as PCRE2 does.
    check search("aab", re("(?:\\k<n>b|(?<n>a))+")).matchSpan == 0 .. 3
    check search("aab", re("(?:(?(<n>)b|a)(?<n>))+")).matchSpan == 0 .. 1

suite "a name declared twice reads one group, the one Oniguruma picks":
  # ``\k<n>`` over several groups called ``n`` takes one of them and leaves
  # no choice for the rest: without a level the last-declared group that is
  # set and matches here (``BACKREF_MULTI``), with level 0 the closed span
  # opened last, matching or not (``BACKREF_WITH_LEVEL``).  Every answer
  # below is libonig 6.9.10's.

  test "a backreference tries the last-declared group first":
    let m = search("aa", re("(?<n>a)(?<n>)\\k<n>"))
    check m.matchSpan == 0 .. 1
    check m.boundaries[1] == 0 .. 1
    check m.boundaries[2] == 1 .. 1
    check search("aab", re("(?<n>a)(?<n>)\\k<n>b")).matchSpan == 1 .. 3
    check search("aA", re("(?i)(?<n>a)(?<n>)\\k<n>")).matchSpan == 0 .. 1

  test "an earlier group is tried when a later one is unset or does not match":
    check search("aba", re("(?<n>a)(?<n>b)\\k<n>")).matchSpan == 0 .. 3
    let m = search("aa", re("(?<n>a)(?<n>b)?\\k<n>"))
    check m.matchSpan == 0 .. 2
    check m.boundaries[2] == UnsetSpan

  test "a failing continuation does not try another group":
    # The empty second ``n`` matches, ``$`` fails after it, and the first
    # ``n``, which would have reached the end, is not tried.
    check not search("aa", re("^(?<n>a)(?<n>)\\k<n>$")).found
    check not search("abax", re("(?<n>|a(?<n>)){2}b\\k<n>x")).found

  test "a reference with a level reads the span opened last":
    check search("aa", re("(?<n>a)(?<n>)\\k<n+0>")).matchSpan == 0 .. 1
    # Nested, the inner group opened last.
    let nested = search("xaba", re("(?<n>x(?<n>a)b)\\k<n+0>"))
    check nested.matchSpan == 0 .. 4
    check nested.boundaries[2] == 1 .. 2

  test "and only that span, though another group would match":
    # The last iteration opened the first ``n``, "a", which fails on "b";
    # the second ``n``, "b", is not tried.  Without a level it is.
    check not search("bab", re("(?:(?<n>a)|(?<n>b))+\\k<n+0>")).found
    check not search("baB", re("(?i)(?:(?<n>a)|(?<n>b))+\\k<n+0>")).found
    check search("bab", re("(?:(?<n>a)|(?<n>b))+\\k<n>")).matchSpan == 0 .. 3
    # ``\k<n>`` reads the second ``n``, "a"; ``\k<n+0>`` then reads it too,
    # fails at the end, and the empty first ``n`` is not tried.
    let m = search("aa", re("(?<n>)(?<n>a)(?:\\k<n>\\k<n+0>|)"))
    check m.matchSpan == 0 .. 1

  test "opened last is when the group was entered, not where it starts":
    # A look-ahead enters its group before the group after it, which starts
    # earlier; a look-behind enters its group after the one before it, which
    # starts later.
    let ahead = search("ba", re("(?<n>)(?=.(?<n>a))(?<n>)b\\k<n+0>"))
    check ahead.matchSpan == 0 .. 1
    check ahead.boundaries[2] == 1 .. 2
    check not search("x", re("(?=x(?<m>))(?<m>.)\\k<m+0>")).found
    check not search("ab", re("(?<n>)(?<=(?<n>a))b\\k<n+0>")).found
    check search("aba", re("(?<n>)(?<=(?<n>a))b\\k<n+0>")).matchSpan == 1 .. 3
    # After the second ``n`` matches empty at 1, another iteration enters the
    # first ``n`` there too.  That one is read, fails at the end, and the
    # match backs off to the empty iteration.
    let tie = search("aa", re("(?:(?<n>a)|(?<n>)(?=a))*\\k<n+0>"))
    check tie.matchSpan == 0 .. 1
    check tie.boundaries[1] == 0 .. 1
    check tie.boundaries[2] == 1 .. 1

  test "a reference with another level tries the groups in declaration order":
    # reni reads such a level by call depth, not by Oniguruma's stack walk,
    # so this is no rule of Oniguruma's; on this pattern the two agree.
    let m = search("baa", re("(?<r>(?<n>a)|b(?<n>b?)\\g<r>\\k<n+1>)"))
    check m.matchSpan == 0 .. 3
    check m.boundaries[3] == 1 .. 1

  test "a group beside the name is not compared with its groups":
    # Only the groups of ``n`` are compared by when they opened: ``m``
    # between them, groups before them and a name of one group, read with a
    # level too, keep to their own spans.
    let between = search("abcc", re("(?<n>a)(?<m>b)(?<n>c)?\\k<n+0>"))
    check between.matchSpan == 0 .. 4
    check between.boundaries[2] == 1 .. 2
    check search("aba", re("(?<n>a)(?<m>b)(?<n>c)?\\k<n+0>")).matchSpan == 0 .. 3
    let inLoop = re("(?:(?<n>a)|(?<m>x)|(?<n>b))+\\k<n+0>")
    check search("axbb", inLoop).matchSpan == 0 .. 4
    check not search("axba", inLoop).found
    let alone = re("(?<m>x)(?:(?<n>a)|(?<n>b))+\\k<n+0>\\k<m+0>")
    check search("xbaax", alone).matchSpan == 0 .. 5
    check not search("xbabx", alone).found
    let before = re("(?<a>.)(?<b>.)(?:(?<n>a)|(?<n>b))+\\k<n+0>\\k<a+0>")
    check search("xybaay", before).matchSpan == 1 .. 6

suite "extractFirstChar with zero-width prefixes":
  test "word boundary before literal":
    let r = re("\\babc")
    check r.firstCharInfo.kind == fcByte
    check r.firstCharInfo.byte == uint8('a')

  test "lookahead before literal":
    let r = re("(?=x)xyz")
    check r.firstCharInfo.kind == fcByte
    check r.firstCharInfo.byte == uint8('x')

  test "line-start anchor before literal extracts literal":
    let r = re("^abc")
    # ^ is akLineBegin (not akStringBegin), so it's skipped as zero-width
    check r.firstCharInfo.kind == fcByte
    check r.firstCharInfo.byte == uint8('a')

  test "\\A anchor before literal gives fcAnchorStart":
    let r = re("\\Aabc")
    check r.firstCharInfo.kind == fcAnchorStart

  test "negative lookahead before literal":
    let r = re("(?!z)abc")
    check r.firstCharInfo.kind == fcByte
    check r.firstCharInfo.byte == uint8('a')

suite "searchBackward firstChar optimization":
  test "backward search finds rightmost literal match":
    let m = searchBackward("abcabc", re("abc"))
    check m.found
    check m.matchSpan == 3 .. 6

  test "backward search with anchored pattern":
    let m = searchBackward("xxxabc", re("\\Axxx"))
    check m.found
    check m.matchSpan == 0 .. 3

  test "backward search anchored pattern no match at non-zero":
    let m = searchBackward("abcxxx", re("\\Axxx"))
    check not m.found

  test "backward search finds rightmost single char":
    let m = searchBackward("aaabbb", re("b"))
    check m.found
    check m.matchSpan == 5 .. 6

  test "backward search with character class":
    let m = searchBackward("xxyz", re("[yz]"))
    check m.found
    check m.matchSpan == 3 .. 4

  test "backward search empty subject":
    let m = searchBackward("", re("a"))
    check not m.found

suite "deep patterns and long runs":
  test "deeply nested alternation raises RegexLimitError":
    # Build a pattern with deep nkConcat nesting using non-mergeable nodes:
    # (?:a.){N} expands to concat chains of [literal, charType] inside groups
    # that cannot be merged into nkString.
    #
    # 700 repetitions is ~2100 levels of nesting, which the recursive matcher
    # could not walk without running out of the stack budget. The machine
    # keeps the nesting on the heap, so the only thing that bounds this is
    # the pattern's own size.
    var pat = ""
    for i in 0 ..< 700:
      pat.add "(?:a.)"
    let subject = "ab".repeat(700)
    let r = re(pat)
    let m = search(subject, r, stepLimit = 0)
    check m.found
    check m.matchSpan == 0 .. 1400

  test "long literal pattern works after nkString merge":
    var pat = ""
    for i in 0 ..< 500:
      pat.add "a"
    let subject = "a".repeat(500)
    let r = re(pat)
    let m = search(subject, r, stepLimit = 0)
    check m.found
    check m.matchSpan == 0 .. 500

  test "normal nesting works fine":
    let m = search("abc", re("((a)(b)(c))"))
    check m.found
    check m.matchSpan == 0 .. 3

  test "a long run of absent markers neither aborts nor raises":
    # Consecutive absent ranges in one concat used to hold a native frame
    # per marker past every guard (stepLimit, byte budget, MaxCallDepth),
    # so 1500 of them killed a debug build with an uncatchable call depth
    # abort. The markers now walk iteratively: reaching this check at all
    # is most of the assertion, and the answer is an ordinary match.
    let m = search("b", re("(?~|a)".repeat(1500) & "b"), stepLimit = 0)
    check m.found
    check m.matchSpan == 0 .. 1

suite "long repetition runs":
  # Runs long enough that the recursive matcher would have held a native frame
  # per repetition. What they check is the answer, not the mechanism: the
  # captures a long run leaves behind are the ones a short run would.
  test "a capturing body keeps the last repetition's capture":
    let m = search("a".repeat(5_000), re("(a)*"), stepLimit = 0)
    check m.found
    check m.matchSpan == 0 .. 5_000
    check m.captureSpan(1) == 4_999 .. 5_000

  test "a multi-element body captures each of its groups":
    let m = search("ab".repeat(3_000), re("(?:(a)(b))*"), stepLimit = 0)
    check m.found
    check m.matchSpan == 0 .. 6_000
    check m.captureSpan(1) == 5_998 .. 5_999
    check m.captureSpan(2) == 5_999 .. 6_000

  test "a body with internal choice runs as long as the subject":
    # A body that can match in more than one way needs real backtracking, so
    # the matcher used to answer this with RegexLimitError past a few hundred
    # repetitions. Its choice points are on the heap now, and the length that
    # bounds it is the subject's.
    let m = search("a".repeat(5_000) & "b", re("(?:a|aa)*b"), stepLimit = 0)
    check m.found
    check m.matchSpan == 0 .. 5_001

  test "an ambiguous body backtracks to the answer a short run gives":
    # (?:ab|a)* over "abab..." can take either branch at every step; the
    # trailing "c" forces the run to unwind and re-drive earlier repetitions,
    # which is the case a body committed to its first success answers wrongly.
    for n in [3, 50, 2_000]:
      let m = search("ab".repeat(n) & "c", re("(?:ab|a)*c"), stepLimit = 0)
      check m.found
      check m.matchSpan == 0 .. (2 * n + 1)

suite "subject length is not a matching limit":
  # A quantifier body with any internal choice used to cost native stack per
  # repetition, so these patterns answered RegexLimitError on subjects a user
  # would call short. The ceiling each one had is in its comment; the counts
  # here are two orders of magnitude past them.
  #
  # What is checked is the answer, not that no exception is raised: a run this
  # long has to reach the same span and the same captures a three-character
  # subject does.
  const Reps = 20_000

  test "(a|b)*c":
    # ceiling was 271 repetitions, 542 characters
    let m = search("ab".repeat(Reps) & "c", re("(a|b)*c"), stepLimit = 0)
    check m.found
    check m.matchSpan == 0 .. (2 * Reps + 1)
    check m.captureSpan(1) == (2 * Reps - 1) .. (2 * Reps)

  test "(x|y)+z":
    # ceiling was 271 repetitions
    let m = search("xy".repeat(Reps) & "z", re("(x|y)+z"), stepLimit = 0)
    check m.found
    check m.matchSpan == 0 .. (2 * Reps + 1)

  test "(?:a|b)*c":
    # ceiling was 321 repetitions
    let m = search("ab".repeat(Reps) & "c", re("(?:a|b)*c"), stepLimit = 0)
    check m.found
    check m.matchSpan == 0 .. (2 * Reps + 1)

  test "(?:a(?:b|c))*d":
    # ceiling was 303 repetitions; the choice is nested one level down
    let m = search("ab".repeat(Reps) & "d", re("(?:a(?:b|c))*d"), stepLimit = 0)
    check m.found
    check m.matchSpan == 0 .. (2 * Reps + 1)

  test "(?:ab|a)*c":
    # ceiling was 632 repetitions; both branches match at every step, so this
    # one needs the run to stay re-drivable, not just to fit
    let m = search("ab".repeat(Reps) & "c", re("(?:ab|a)*c"), stepLimit = 0)
    check m.found
    check m.matchSpan == 0 .. (2 * Reps + 1)

  test "a lazy alternation body repeats as long as the subject":
    let m = search("ab".repeat(Reps) & "c", re("(?:a|b)*?c"), stepLimit = 0)
    check m.found
    check m.matchSpan == 0 .. (2 * Reps + 1)

suite "captureSpan bounds checking":
  test "captureSpan out of range returns unset span":
    let m = search("abc", re("(a)"))
    check m.found
    # Valid group
    check m.captureSpan(1).a >= 0
    # Out of range
    check m.captureSpan(5).a < 0
    check m.captureSpan(5).b < 0

  test "captureSpan negative index returns unset span":
    let m = search("abc", re("(a)"))
    check m.found
    check m.captureSpan(-1).a < 0
    check m.captureSpan(-1).b < 0

suite "Backreference case fold":
  # Oniguruma 6.9.10's ``string_cmp_ic``: each character of the group and the
  # one at the same place in the subject fold to the same string, inside a
  # window of the group's byte length.
  test "a character folds against one character, not two":
    check not search("ßss", re("(?i)(ß)\\1")).found
    check not search("ssß", re("(?i)(ss)\\1")).found
    check not search("ﬀff", re("(?i)(ﬀ)\\1")).found
    check search("ßß", re("(?i)(ß)\\1")).matchSpan == 0 .. 4
    check not search("ßab", re("(?i)(ß)\\1")).found

  test "the subject holds as many bytes as the group":
    # ẞ is three bytes and ß two: ``ẞß`` leaves two after the group, and the
    # ``x`` makes it three.
    check not search("ẞß", re("(?i)(ẞ)\\1")).found
    let m = search("ẞßx", re("(?i)(ẞ)\\1"))
    check m.matchSpan == 0 .. 5
    check m.captureSpan(1) == 0 .. 3
    check not search("ſs", re("(?i)(ſ)\\1")).found
    check search("ſsx", re("(?i)(ſ)\\1")).matchSpan == 0 .. 3

  test "the window ends inside a character":
    # One byte of ſ is left in the window, and ``\xC5`` alone is Å.
    check not search("sſ", re("(?i)(s)\\1")).found
    check not search("k\u212A", re("(?i)(k)\\1")).found
    check search("\u212Akab", re("(?i)(\u212A)\\1")).matchSpan == 0 .. 4
    # The window holds ſ and the ``\xC3`` of the ã after it, which as Ã
    # folds to ã, so the match takes all of that ã; é does not fold to ã.
    check search("sãſã", re("(?i)(sã)\\1")).matchSpan == 0 .. 7
    check not search("séſé", re("(?i)(sé)\\1")).found

  test "ascii-only folds no non-ASCII character":
    check not search("ßss", re("(?iI)(ß)\\1")).found
    check not search("\u212Akab", re("(?iI)(\u212A)\\1")).found
    check search("kK", re("(?iI)(k)\\1")).matchSpan == 0 .. 2

  test "ASCII backref still works under ignore-case":
    let m = search("abcABC", re("(?i)(abc)\\1"))
    check m.found
    check m.matchSpan == 0 .. 6

  test "a name read twice compares each group the same way":
    check not search("ßss", re("(?i)(?<n>ß)(?<n>x)?\\k<n>")).found
    check search("ſss", re("(?i)(?<n>ſ)(?<n>s)\\k<n>")).matchSpan == 0 .. 4
    # The unset ``x`` group falls back to the ſ one, whose window runs past
    # the ``s`` it takes.
    let m = search("ſsx", re("(?i)(?<n>ſ)(?<n>x)?\\k<n>"))
    check m.matchSpan == 0 .. 3
    check m.captureSpan(2).a < 0

  test "a look-behind of a fixed number of characters leaves the window whole":
    # Oniguruma runs these bodies against the subject, so the window of ſ
    # holds the ``x`` past the look-behind.
    check search("ſsx", re("(?i)(ſ)s(?<=\\1)x")).matchSpan == 0 .. 4
    check search("ſsx", re("(?i)(ſ)s(?<=\\1|abc)x")).matchSpan == 0 .. 4
    check search("ſsx", re("(?i)(?<n>ſ)s(?<=\\k<n>)x")).matchSpan == 0 .. 4
    check not search("ſsx", re("(?i)(ſ)s(?<!\\1)x")).found
    check not search("ſsx", re("(?i)(ſ)s(?<!\\1|abc)x")).found
    check search("ſsx", re("(?i)(ſ)s(?<=[sé](?<=\\1))x")).matchSpan == 0 .. 4
    # An empty group: ``\b`` at 0 reads the subject, not an empty window.
    check search("a", re("()(?<=\\1\\b)a")).matchSpan == 0 .. 1
    check search("a", re("()(?<=\\g<1>\\b)a")).matchSpan == 0 .. 1
    check not search("a", re("()(?<!\\g<1>\\b)a")).found
    # Each branch of a divided body decides on its own, past the sixteenth
    # too, and so does each of a first branch that divides again.
    check search("ſsx", re("(?i)(ſ)s(?<=ab|c|d|e|f|g|h|i|j|k|l|m|n|o|p|q|\\1)x")).matchSpan ==
      0 .. 4
    check not search("ſsx", re("(?i)(ſ)s(?<!ab|c|d|e|f|g|h|i|j|k|l|m|n|o|p|q|\\1)x")).found
    check not search("ſsx", re("(?i)(ſ)s(?<!(?:\\1|bb)|c)x")).found
    check not search("ſsx", re("(?i)(ſ)s(?<!(?:a*\\1|b)|cc)x")).found
    check not search("ſsx", re("(?i)(ſ)s(?<!(?:(?:\\1|bb)|c)|dd)x")).found
    check search("ſkskxx", re("(?i)(ſk)sk(?<=\\1)xx")).matchSpan == 0 .. 7
    # A call runs its group, and a reference in it reads the subject so too.
    check search("ſysx", re("(?i)(ſ)(?:(\\1)|y)s(?<=\\g<2>)x")).matchSpan == 0 .. 5
    check not search("ſysx", re("(?i)(ſ)(?:(\\1)|y)s(?<!\\g<2>)x")).found
    check search("ſysx", re("(?i)(?<n>ſ)(?:(?<m>\\k<n>)|y)s(?<=\\g<m>)x")).matchSpan ==
      0 .. 5

  test "such a body runs once, from as many characters back":
    check search("aa", re("(a)(?<=\\1\\1)")).matchSpan == 1 .. 2
    check not search("a", re("(a)(?<=\\1\\1)")).found
    check search("a", re("(a)(?<!\\1\\1)")).matchSpan == 0 .. 1
    # From any start nearer, the call would run on to the position and into
    # the same look-behind again.
    check not search("kk", re("(k(?<=\\wbb|\\g<1>\\b[ak]))")).found
    check search("xyzkk", re("(k(?<!\\wbb|\\g<1>\\b[ak]))")).matchSpan == 3 .. 4
    # Each step goes back over continuation bytes to the nearest byte that is
    # not one, as Oniguruma's does, however malformed: two back from the end
    # of ``"\xC3\xE1\xBE"`` is 0, where ``(..)`` took ``\xC3\xE1`` and
    # ``\xBE``, and a run of continuation bytes is one step.
    check search("\xC3\xE1\xBE", re("(..)(?<=\\1)")).matchSpan == 0 .. 3
    check not search("\xC3\xE1\xBE", re("(..)(?<!\\1)")).found
    check search("\xC3\xE1\xBEx", re("(..)(?<!\\1)")).matchSpan == 2 .. 4
    check not search("\x80\x80\x80", re("(..)(?<=\\1)")).found
    check search("\x80\x80\x80", re("(..)(?<!\\1)")).matchSpan == 0 .. 2
    check not search("Kk", re("(?i)(k(?<=\\wß{2}|\\g<1>\\b[ſk]))")).found
    # Two characters back, the ẞ cannot take ``ss``.
    check search("éſSss", re("(?i)(s)ss(?<!ẞ\\1)")).matchSpan == 2 .. 6
    check not search("éſSss", re("(?i)(s)ss(?<=ẞ\\1)")).found
    # Oniguruma keeps no ``X{1}``, so the repeat around one takes ``\1``
    # itself, and the reduction pins that to one character.
    check search("ſsx", re("(?i)(ſ)s(?<=\\1{1,1}+)x")).matchSpan == 0 .. 4
    check search("ſsx", re("(?i)(ſ)s(?<=(?:\\1){1}+)x")).matchSpan == 0 .. 4
    check search("ſsx", re("(?i)(ſ)s(?<=(?:\\1{1})+)x")).matchSpan == 0 .. 4
    check not search("ſsx", re("(?i)(ſ)s(?<!\\1{1,1}+)x")).found
    check search("ſsSSſssKſ", re("(?i)(s)s(?<=\\1{1}+{1})")).matchSpan == 0 .. 3
    # And a body of one alternation repeated once divides as the alternation.
    check search("kk", re("(?<=(?:(k)|kk|(k)){1})\\2")).matchSpan == 1 .. 2
    check not search("kk", re("(?<=(?:(k)|kk|(k)){1}?)\\2")).found
    # ``\X`` takes a cluster, which no count of characters measures, so a
    # body reaching one keeps its window and answers as the same body
    # without the reference does.
    check search("aé", re("(a)\\X(?<=\\1\\X)")).matchSpan == 0 .. 4
    check search("aé", re("(a)\\X(?<=a\\X)")).matchSpan == 0 .. 4
    check search("aéx", re("(\\X)(?<=\\1)x")).matchSpan == 1 .. 5
    # A ``.`` is one character under ``(?y{g})`` too, and steps back as one.
    check search("aé", re("(?y{g})(a).(?<=\\1.)")).matchSpan == 0 .. 2
    check search("aé", re("(?y{g})(a).(?<=a.)")).matchSpan == 0 .. 2
    check search("aéx", re("(?y{g})(.)(?<=\\1)x")).matchSpan == 2 .. 5

  test "a (?i) class holding a fold of several characters varies in length":
    # Oniguruma's parser makes ``[ß]`` the class or ``ss``, inside a
    # look-behind too, where the literal ``ß`` stays one character.
    check not search("ſßsx", re("(?i)(ſ)ßs(?<=[ß]\\1)x")).found
    check search("ſßsx", re("(?i)(ſ)ßs(?<![ß]\\1)x")).matchSpan == 0 .. 6
    check search("ſßsx", re("(?i)(ſ)ßs(?<=ß\\1)x")).matchSpan == 0 .. 6
    check not search("ſẞsx", re("(?i)(ſ)ẞs(?<=[ẞ]\\1)x")).found
    check search("ſẞsx", re("(?i)(ſ)ẞs(?<![ẞ]\\1)x")).matchSpan == 0 .. 7
    check search("ßſẞss\r\nẞx", re("(?i)(\\b)(?<!\\g<1>|ſ[sß]\\w)")).matchSpan ==
      0 .. 0
    # A branch after the first that varies keeps the body whole, so the
    # first branch to match is not retried.
    check not search("kk", re("(?i)(?<=(k)|[sß]k|(k))\\2")).found
    check not search("kk", re("(?i)(?<=(k)|[ﬃ]k|(k))\\2")).found
    check search("kk", re("(?i)(?<=(k)|ßk|(k))\\2")).matchSpan == 1 .. 2
    check search("kk", re("(?i)(?<=(k)|[^ß]k|(k))\\2")).matchSpan == 1 .. 2
    check search("kk", re("(?iI)(?<=(k)|[sß]k|(k))\\2")).matchSpan == 1 .. 2

  test "a group with a fold of several characters varies in length":
    # Oniguruma unravels ``(?i)(ẞ)`` into ``(ẞ|ss)``, and so on, before it
    # measures the look-behind: its body varies, and runs clipped.
    check not search("ẞßx", re("(?i)(ẞ)ß(?<=\\1)x")).found
    check not search("ẞßx", re("(?i)(ẞ)ß(?<=ab|\\1)x")).found
    check not search("ſſssxx", re("(?i)(ſſ)ss(?<=\\1)xx")).found
    check not search("ſtstxx", re("(?i)(ſt)st(?<=\\1)xx")).found
    check not search("ẞßx", re("(?i)([ẞ])ß(?<=\\1)x")).found
    check search("ſsséſK", re("(?i)(ẞ)ſ(?<!\\1)")).matchSpan == 0 .. 4
    # A call runs the group as unravelled, and varies with it.
    check not search("ſssx", re("(?i)(?:(ß)|(ſ))ss(?<=\\g<1>\\2)x")).found
    check not search("ſsssx", re("(?i)(?:(ß)|(ſ))sss(?<=\\g<1>\\2)x")).found
    # Under ``(?I)`` nothing folds to several.
    check search("ẞẞx", re("(?iI)(ẞ)ẞ(?<=\\1)x")).matchSpan == 0 .. 7

  test "a look-behind of varying length clips the window":
    check not search("ſsx", re("(?i)(ſ)s(?<=\\1x?)x")).found
    check search("ſsx", re("(?i)(ſ)s(?<!\\1x?)x")).matchSpan == 0 .. 4
    check not search("ſsx", re("(?i)(ſ|ab)s(?<=\\1)x")).found
    check not search("ſsx", re("(?i)(ſ)s(?<=[sé]x?(?<=\\1))x")).found
    # Not divided, as a branch after the first varies: one window for both.
    check not search("ſsx", re("(?i)(ſ)s(?<=\\1|ab+)x")).found
    check search("ſsx", re("(?i)(ſ)s(?<!\\1|ab+)x")).matchSpan == 0 .. 4
    check search("ſsx", re("(?i)(ſ)s(?<!cc|(?:\\1|bb))x")).matchSpan == 0 .. 4

  test "a reference with a level reads its window to the end of the subject":
    let m = search("ſsx", re("(?i)(?<n>ſ)(?~|x)\\k<n+0>"))
    check m.matchSpan == 0 .. 3
    check search("ẞßx", re("(?i)(?<n>ẞ)(?~|x)\\k<n+0>")).matchSpan == 0 .. 5
    check search("ſsx", re("(?i)(?<n>ſ)s(?<=\\k<n+0>x?)x")).matchSpan == 0 .. 4

suite "replace invalid reference":
  test "numeric reference out of range raises":
    expect RegexError:
      discard replace("abc", re("(\\w+)"), "$99")

  test "numeric reference beyond captureCount raises":
    expect RegexError:
      discard replace("abc", re("(\\w+)"), "$2")

  test "numeric reference too long for an int raises":
    # Past high(int): accumulating every digit would overflow.
    expect RegexError:
      discard replace("a", re("(a)"), "[$" & "9".repeat(19) & "]")
    expect RegexError:
      discard replace("a", re("(a)"), "[$" & "1".repeat(40) & "]")

  test "invalid numeric reference is reported as written":
    try:
      discard replace("a", re("(a)"), "$" & "9".repeat(19))
      fail()
    except RegexError as e:
      check ("'$" & "9".repeat(19) & "'") in e.msg

  test "leading zeros in a numeric reference":
    check replace("a", re("(a)"), "[$0001]") == "[a]"
    check replace("a", re("(a)"), "[$" & "0".repeat(30) & "1]") == "[a]"

  test "braced numeric reference":
    check replace("a", re("(a)"), "${1}2") == "a2"
    check replace("a", re("(a)"), "[${0}]") == "[a]"
    check replace("a", re("(a)"), "[${01}]") == "[a]"
    # Named groups are numbered too.
    check replace("ab", re("(?<x>a)(?<y>b)"), "${2}${1}") == "ba"

  test "braced numeric reference out of range raises":
    expect RegexError:
      discard replace("a", re("(a)"), "${2}")
    expect RegexError:
      discard replace("a", re("(a)"), "${" & "9".repeat(19) & "}")

  test "invalid braced numeric reference is reported as written":
    try:
      discard replace("a", re("(a)"), "${" & "9".repeat(19) & "}")
      fail()
    except RegexError as e:
      check ("'${" & "9".repeat(19) & "}'") in e.msg

  test "braced reference starting with a digit is a number":
    # No group name starts with a digit, so this is a malformed number.
    expect RegexError:
      discard replace("a", re("(a)"), "${1a}")
    expect RegexError:
      discard replace("a", re("(?<a>a)"), "${0a}")

  test "invalid reference raises when nothing matches":
    expect RegexError:
      discard replace("xyz", re("(a)"), "$2")
    expect RegexError:
      discard replace("xyz", re("(a)"), "$" & "9".repeat(30))
    expect RegexError:
      discard replace("xyz", re("(a)"), "${2}")
    expect RegexError:
      discard replace("xyz", re("(?<n>a)"), "${unknown}")
    expect RegexError:
      discard replace("xyz", re("(a)"), "${1")

  test "unknown named reference raises":
    expect RegexError:
      discard replace("abc", re("(?<n>\\w+)"), "${unknown}")

  test "defined group that did not participate returns empty":
    # (a)|(b) — only one branch captures; referring to the other is legal.
    check replace("b", re("(a)|(b)"), "[$1]") == "[]"

  test "callback form is unaffected":
    check replace(
      "ab",
      re("(\\w)"),
      proc(m: Match, s: string): string =
        "x",
    ) == "xx"

  test "valid numeric reference still works":
    check replace("abc", re("(\\w+)"), "[$1]") == "[abc]"

  test "valid named reference still works":
    check replace("abc", re("(?<n>\\w+)"), "[${n}]") == "[abc]"

suite "matchSpan on non-matching result":
  test "matchSpan returns UnsetSpan when not found":
    let m = search("abc", re("zzz"))
    check not m.found
    check m.matchSpan == UnsetSpan
    check m.matchSpan.a == -1
    check m.matchSpan.b == -1

  test "matchSpan UnsetSpan exported constant":
    check UnsetSpan.a == -1
    check UnsetSpan.b == -1

suite "MatchContext-based API":
  test "searchIntoCtx parity with search on simple literal":
    let ctx = newMatchContext()
    var m: Match
    check searchIntoCtx(ctx, "xxab", re("ab"), m)
    let ref0 = search("xxab", re("ab"))
    check m.found == ref0.found
    check m.boundaries == ref0.boundaries

  test "searchIntoCtx not-found clears boundaries":
    let ctx = newMatchContext()
    var m: Match
    check not searchIntoCtx(ctx, "abc", re("zzz"), m)
    check not m.found
    check m.boundaries.len == 0
    check m.matchSpan == UnsetSpan

  test "reusing ctx across many calls matches fresh search":
    let ctx = newMatchContext()
    var m: Match
    let subjects = @["hello world", "foo bar baz", "", "a", "abcabc"]
    let patterns = @[re("\\w+"), re("o.+"), re("a"), re("z?"), re("(abc)+")]
    for s in subjects:
      for r in patterns:
        let expected = search(s, r)
        discard searchIntoCtx(ctx, s, r, m)
        check m.found == expected.found
        check m.boundaries == expected.boundaries

  test "reusing ctx across patterns with different capture counts":
    let ctx = newMatchContext()
    var m: Match
    # Pattern with 3 groups first, then 1, then 0 — boundaries must shrink/grow.
    check searchIntoCtx(ctx, "2026-04-29", re("(\\d+)-(\\d+)-(\\d+)"), m)
    check m.boundaries.len == 4
    check captureText(m, 1, "2026-04-29").get == "2026"
    check captureText(m, 3, "2026-04-29").get == "29"

    check searchIntoCtx(ctx, "abc123", re("(\\d+)"), m)
    check m.boundaries.len == 2
    check captureText(m, 1, "abc123").get == "123"

    check searchIntoCtx(ctx, "hello", re("ell"), m)
    check m.boundaries.len == 1
    check m.matchSpan.a == 1
    check m.matchSpan.b == 4

  test "reusing ctx with back-reference (captureStacks path)":
    # Back-references touch ctx.captureStacks; reusing must not leak stale
    # frames into the next call.
    let ctx = newMatchContext()
    var m: Match
    let r = re("(\\w+) \\1")
    check searchIntoCtx(ctx, "go go", r, m)
    check captureText(m, 1, "go go").get == "go"
    # Different subject, no back-ref match this time.
    check not searchIntoCtx(ctx, "go stop", r, m)
    # Same regex again should still work after a not-found run.
    check searchIntoCtx(ctx, "ha ha", r, m)
    check captureText(m, 1, "ha ha").get == "ha"

  test "reusing ctx between back-ref pattern and plain pattern":
    let ctx = newMatchContext()
    var m: Match
    discard searchIntoCtx(ctx, "abab", re("(ab)\\1"), m)
    check m.found
    discard searchIntoCtx(ctx, "xxxx", re("x+"), m)
    check m.found
    check m.boundaries.len == 1
    check m.matchSpan.a == 0
    check m.matchSpan.b == 4

  test "reusing ctx across a deep run and the quiet runs after it":
    # The scratch buffers grow with the subject and are handed back only after
    # several small searches in a row. What is checked here is the answer, not
    # the capacity: every search past the growth and past the release must
    # agree with a fresh context. A policy regression that only wastes memory
    # stays invisible to this test by construction.
    let ctx = newMatchContext()
    var m: Match
    let deep = re("(a|b)*c")
    let big = "ab".repeat(20_000) & "c"
    check searchIntoCtx(ctx, big, deep, m, stepLimit = 0)
    check m.found
    check m.matchSpan == 0 .. (2 * 20_000 + 1)
    # More small searches than the quiet-run mark, each checked for parity so
    # a stale length surviving the release cannot hide.
    let smalls = @["abc", "xxab", "hello", "aab", ""]
    let pats = @[re("abc"), re("ab"), re("(a+?)(b)"), re("z"), re("")]
    for i in 0 ..< 20:
      for s in smalls:
        for r in pats:
          let expected = search(s, r)
          discard searchIntoCtx(ctx, s, r, m)
          check m.found == expected.found
          check m.boundaries == expected.boundaries
    # The deep run again after the release: re-growth must answer the same.
    check searchIntoCtx(ctx, big, deep, m, stepLimit = 0)
    check m.found
    check m.matchSpan == 0 .. (2 * 20_000 + 1)

  test "scratch buffers are handed back after quiet runs":
    # Upper-bound check on the release policy: a deep run grows the buffers
    # with the subject, and several small searches in a row must hand the
    # capacity back. Only the direction and the order of magnitude are
    # asserted, so retuning the keep marks does not break this test.
    let ctx = newMatchContext()
    var m: Match
    let deep = re("(a|b)*c")
    let big = "ab".repeat(20_000) & "c"
    check searchIntoCtx(ctx, big, deep, m, stepLimit = 0)
    check m.found
    let grown = scratchCaps(ctx)
    # The deep run must actually grow the buffers, or the comparison below
    # would pass vacuously.
    check grown.frames > 16_384
    check grown.choices > 16_384
    # More small searches than the quiet-run mark before the release fires.
    for i in 0 ..< 20:
      discard searchIntoCtx(ctx, "abc", re("abc"), m)
      check m.found
    let handedBack = scratchCaps(ctx)
    check handedBack.frames < grown.frames div 8
    check handedBack.choices < grown.choices div 8
    # The released buffers must still answer correctly.
    check searchIntoCtx(ctx, big, deep, m, stepLimit = 0)
    check m.found
    check m.matchSpan == 0 .. (2 * 20_000 + 1)

  test "searchIntoCtx with start offset":
    let ctx = newMatchContext()
    var m: Match
    check searchIntoCtx(ctx, "abXab", re("ab"), m, start = 1)
    check m.matchSpan.a == 3
    check m.matchSpan.b == 5

  test "searchIntoCtx raises on out-of-range start":
    let ctx = newMatchContext()
    var m: Match
    expect ValueError:
      discard searchIntoCtx(ctx, "abc", re("a"), m, start = -1)
    expect ValueError:
      discard searchIntoCtx(ctx, "abc", re("a"), m, start = 4)

  test "searchBackwardIntoCtx parity with searchBackward (default start)":
    let ctx = newMatchContext()
    var m: Match
    check searchBackwardIntoCtx(ctx, "abXab", re("ab"), m)
    let expected = searchBackward("abXab", re("ab"))
    check m.boundaries == expected.boundaries

  test "searchBackwardIntoCtx with explicit start":
    let ctx = newMatchContext()
    var m: Match
    check searchBackwardIntoCtx(ctx, "abXabYab", re("ab"), m, start = 5)
    let expected = searchBackward("abXabYab", re("ab"), start = 5)
    check m.boundaries == expected.boundaries

  test "searchBackwardIntoCtx raises on out-of-range start":
    let ctx = newMatchContext()
    var m: Match
    expect ValueError:
      discard searchBackwardIntoCtx(ctx, "abc", re("a"), m, start = 4)

  test "matchAtIntoCtx parity with matchAt":
    let ctx = newMatchContext()
    var m: Match
    check matchAtIntoCtx(ctx, "abc", re("ab"), m, pos = 0)
    check m.matchSpan.a == 0 and m.matchSpan.b == 2
    # No forward scan — must fail at pos=1.
    check not matchAtIntoCtx(ctx, "abc", re("ab"), m, pos = 1)
    check not m.found

  test "matchAtIntoCtx raises on out-of-range pos":
    let ctx = newMatchContext()
    var m: Match
    expect ValueError:
      discard matchAtIntoCtx(ctx, "abc", re("a"), m, pos = -1)
    expect ValueError:
      discard matchAtIntoCtx(ctx, "abc", re("a"), m, pos = 4)

  test "captures from previous call do not bleed after not-found":
    let ctx = newMatchContext()
    var m: Match
    check searchIntoCtx(ctx, "key=val", re("(\\w+)=(\\w+)"), m)
    check captureText(m, 1, "key=val").get == "key"
    check not searchIntoCtx(ctx, "no-equals", re("(\\w+)=(\\w+)"), m)
    check not m.found
    check m.boundaries.len == 0

  test "newMatchContext with pre-sized capacity behaves the same":
    let ctx = newMatchContext(maxCapCount = 3)
    var m: Match
    check searchIntoCtx(ctx, "1-2-3", re("(\\d)-(\\d)-(\\d)"), m)
    check m.boundaries.len == 4
    check captureText(m, 2, "1-2-3").get == "2"

  test "loop driven by searchIntoCtx finds all matches like findAll":
    let ctx = newMatchContext()
    var m: Match
    var spans: seq[Span]
    var pos = 0
    let subject = "a1 b22 c333"
    let r = re("\\d+")
    while pos <= subject.len:
      if not searchIntoCtx(ctx, subject, r, m, start = pos):
        break
      spans.add m.matchSpan
      # ``\d+`` has no ``\K``, so every match reports what it consumed and
      # the one-span cursor rule is enough here.  A scan that cannot count on
      # that is what ``MatchScanner`` is for.
      pos =
        if m.matchSpan.b == m.matchSpan.a:
          nextRunePos(subject, m.matchSpan.a)
        else:
          m.matchSpan.b
    var expected: seq[Span]
    for em in findAll(subject, r):
      expected.add em.matchSpan
    check spans == expected

  test "ctx reuse across regex with shrinking capture count keeps captureStacks capacity":
    # First regex has more capture groups; second has fewer.  A bug where
    # ``resetForRegex`` shrinks ``captureStacks`` would discard inner
    # ``seq`` capacity and corrupt subsequent reads if the third regex
    # regrows past the second's capCount.  This test exercises that
    # capacity-preservation contract by alternating sizes.
    let ctx = newMatchContext()
    var m: Match
    let big = re("(\\w)(\\w)(\\w)(\\w)") # captureCount = 4
    let small = re("(\\d)") # captureCount = 1
    check searchIntoCtx(ctx, "abcd", big, m)
    check m.boundaries.len == 5
    check captureText(m, 4, "abcd").get == "d"
    check searchIntoCtx(ctx, "x9y", small, m)
    check m.boundaries.len == 2
    check captureText(m, 1, "x9y").get == "9"
    # Switch back to a big regex — captureStacks must still service group 4.
    check searchIntoCtx(ctx, "wxyz", big, m)
    check m.boundaries.len == 5
    check captureText(m, 4, "wxyz").get == "z"

  test "lookbehind with capture inside, reused via ctx":
    # captureStacks state must not leak past the lookbehind boundary even
    # when the body captures and the same ctx is reused across calls.
    let ctx = newMatchContext()
    var m: Match
    let r = re("(?<=(\\d))\\w")
    check searchIntoCtx(ctx, "1a", r, m)
    check m.matchSpan == 1 .. 2
    check captureText(m, 1, "1a").get == "1"
    check not searchIntoCtx(ctx, "ab", r, m)
    check searchIntoCtx(ctx, "9z", r, m)
    check captureText(m, 1, "9z").get == "9"

  test "negative lookbehind with capture leaves outer captures intact":
    # Body captures inside a negative lookbehind must not be exposed when
    # the lookbehind succeeds (since negative => body did not match).  A
    # negative look-behind may not hold a capture, but a body it calls may.
    let ctx = newMatchContext()
    var m: Match
    let r = re("(?<!\\g<1>)[a-z](?:(\\d)){0}")
    check searchIntoCtx(ctx, "9a b", r, m)
    # At pos 0 ('9'): not a-z, skip. pos 1 ('a'): preceded by '9', neg fails.
    # pos 2 (' '): not a-z. pos 3 ('b'): preceded by ' ', neg succeeds.
    check m.matchSpan == 3 .. 4
    check not captured(m, 1)

  test "lookahead containing capture, reused":
    let ctx = newMatchContext()
    var m: Match
    let r = re("(?=(\\d+))\\w+")
    check searchIntoCtx(ctx, "abc123def", r, m)
    check m.matchSpan == 3 .. 9
    check captureText(m, 1, "abc123def").get == "123"
    # Reuse: same regex, different subject — captureStacks must reset.
    check searchIntoCtx(ctx, "x4y", r, m)
    check captureText(m, 1, "x4y").get == "4"

  test "alternation in lookbehind with captures":
    let ctx = newMatchContext()
    var m: Match
    let r = re("(?<=(a)|(bb))X")
    check searchIntoCtx(ctx, "aX", r, m)
    check captureText(m, 1, "aX").get == "a"
    check not captured(m, 2)
    check searchIntoCtx(ctx, "bbX", r, m)
    check not captured(m, 1)
    check captureText(m, 2, "bbX").get == "bb"

  test "searchBackwardIntoCtx rejects start < -1":
    let ctx = newMatchContext()
    var m: Match
    expect ValueError:
      discard searchBackwardIntoCtx(ctx, "abc", re("a"), m, start = -2)
    expect ValueError:
      discard searchBackwardIntoCtx(ctx, "abc", re("a"), m, start = -100)

  test "searchBackward rejects start < -1":
    expect ValueError:
      discard searchBackward("abc", re("a"), start = -2)

suite "literal alternation trie":
  # A trie answers the alternation in place of its branches, so what it has to
  # preserve is the order the branches were written in -- the matcher owes the
  # continuation the *first* branch that matches here, not the longest -- and
  # it has to keep offering the rest on a backtrack.  Each test therefore
  # pins a shape where a plain "longest wins" or "first found wins" walk gives
  # a different answer, and ``hasTrie`` pins that the trie is what ran.

  proc hasTrie(pattern: string, flags: RegexFlags = {}): bool =
    proc walk(n: Node): bool =
      if n == nil:
        return false
      if n.kind == nkAlternation and n.altTrie != nil:
        return true
      for c in n.childNodes:
        if walk(c):
          return true
      false

    walk(re(pattern, flags).ast)

  test "a trie is built for an alternation of plain literals":
    check hasTrie("(int|int8|uint|float)")
    check hasTrie("a|bb")
    # One branch that is not a literal takes the whole alternation back to the
    # first-byte hints.
    check not hasTrie("(int|int8|\\w|float)")
    check not hasTrie("(int|int8|(u)|float)")
    # An empty branch is zero-width, which the trie does not express.
    check not hasTrie("(int|int8||float)")

  test "case folding takes the alternation off the trie":
    # Folding for the whole match is known when the tree is annotated, so no
    # trie is built at all.
    check not hasTrie("(int|int8|uint|float)", {rfIgnoreCase})
    # So is a ``(?i)`` spanning the whole pattern, which is lifted into the
    # flags the pattern is compiled under.
    check not hasTrie("(?i)(int|int8|uint|float)")
    check not hasTrie("(?i:int|int8|uint|float)")
    # A ``(?i)`` further in is not: the tree is annotated once, under no
    # particular position's flags, so the trie is built and the matcher is
    # what refuses it -- which it must, since the branches would then have to
    # match folded.
    check hasTrie("x(?i)(int|int8|uint|float)")
    check search("xINT8", re("x(?i)(int8|int)")).matchSpan == 0 .. 5
    check search("INT8", re("(?i)(int8|int)")).matchSpan == 0 .. 4
    check search("Int", re("(?i)(int8|int)")).matchSpan == 0 .. 3
    check search("uINT", re("(?i)(int|uint)\\b")).matchSpan == 0 .. 4
    check search("INT8", re("(int8|int)", {rfIgnoreCase})).matchSpan == 0 .. 4
    # Folding switched on past the alternation leaves it on the trie: the
    # scoped group restores the flag on the way out, so a backtrack into the
    # alternation is back to the bytes it was walked with.
    check hasTrie("(int|int8|uint|float)(?i:x)")
    check search("intX", re("(int|int8)(?i:x)")).matchSpan == 0 .. 4

  test "the first branch written wins, not the longest":
    check search("int8", re("(int|int8)")).matchSpan == 0 .. 3
    check search("int8", re("(int8|int)")).matchSpan == 0 .. 4

  test "a longer branch is still reachable through the continuation":
    # ``int`` matches first and the ``\b`` after it fails, so the alternation
    # has to hand back ``int8`` -- the walk found both and kept the order.
    let r = re("\\b(int|int8|int16)\\b")
    check search("int8 ", r).matchSpan == 0 .. 4
    check search("int16 ", r).matchSpan == 0 .. 5
    check search("int ", r).matchSpan == 0 .. 3
    check not search("int32 ", r).found

  test "every prefix is offered, deepest branch first where written first":
    let r = re("(abcd|abc|ab|a)x")
    check search("abcdx", r).matchSpan == 0 .. 5
    check search("abcx", r).matchSpan == 0 .. 4
    check search("abx", r).matchSpan == 0 .. 3
    check search("ax", r).matchSpan == 0 .. 2

  test "two branches spelling the same string are two branches":
    # The second is unreachable in the span it matches, but it is what the
    # group is left holding when the first is rolled back -- both name the
    # same text, so the answer is the same either way and the retry must not
    # crash or drop the match.
    let r = re("(ab|ab|abc)\\b")
    check search("abc ", r).matchSpan == 0 .. 3
    check search("ab ", r).matchSpan == 0 .. 2

  test "a branch is passed over when the subject does not spell it":
    let r = re("(cat|car|cab)")
    check not search("cap", r).found
    check search("carp", r).matchSpan == 0 .. 3

  test "multibyte literals walk the trie by bytes":
    let r = re("(日本|日本語|日)")
    check search("日本語", r).matchSpan == 0 .. 6
    check search("日本", r).matchSpan == 0 .. 6
    check search("日", r).matchSpan == 0 .. 3
    # The branch order decides again: 日本 is written first, so the longer
    # 日本語 is only reached when the continuation refuses the shorter one.
    check search("日本語", re("(日本|日本語)$")).matchSpan == 0 .. 9

  test "the group holds the branch the trie picked":
    let r = re("(int|int8|uint)\\b")
    let m = search("int8 ", r)
    check captureText(m, 1, "int8 ").get == "int8"
    let m2 = search("uint ", r)
    check captureText(m2, 1, "uint ").get == "uint"

  test "a quantified trie alternation repeats and gives back":
    check search("abab", re("^(?:ab|abab)+$")).matchSpan == 0 .. 4
    check search("aaa", re("^(?:a|aa)+$")).matchSpan == 0 .. 3
    check search("ab", re("^(?:ab|a)+b?$")).matchSpan == 0 .. 2

  test "findLongest takes the longest branch, not the first":
    check search("int8", re("(?L)(int|int8)")).matchSpan == 0 .. 4

  test "a trie alternation inside a lookaround":
    check search("int8", re("(?=int8)(int|int8)")).matchSpan == 0 .. 3
    # The assertion refuses position 0, so the scan takes the match one
    # position along rather than not at all.
    check search("into", re("(?!int|uint|float)\\w+")).matchSpan == 1 .. 4
    check search("byte", re("(?!int|uint|float)\\w+")).matchSpan == 0 .. 4

  test "an atomic trie alternation keeps the branch it took":
    # The atomic group refuses to hand ``int8`` back, so the ``\b`` after it
    # has nothing to retry and the whole match fails.
    check not search("int8 ", re("(?>int|int8)\\b")).found
    check search("int ", re("(?>int|int8)\\b")).matchSpan == 0 .. 3

  test "a branch the narrowed end cut short stays cut short on the way back":
    # ``(?~|...)`` pulls the absent end in and ``(?~|)`` pushes it back out,
    # but backtracking past ``(?~|)`` pulls it in again, so a branch that does
    # not fit while the end is narrow is not offered after the widening fails.
    # libonig 6.9.10 finds no match in any of these.
    check hasTrie("(?~|bX)(a|ab)(?~|)X")
    check not search("abX", re("(?~|bX)(a|ab)(?~|)X")).found
    check not search("abcd", re("(?~|c)(ab|abcd|aa|abx)(?~|)\\b")).found
    check not search("abcabc", re("(?~|b)(?:a|abc|abcd)(?~|)ab")).found
    # An atomic group around the clear puts the end back too, so the walk on
    # the way back sees the end the choice was pushed under.
    check not search("abX", re("(?~|bX)(a|ab)(?>(?~|))X")).found

  test "nothing matches at the end of the subject":
    check not search("in", re("(int|uint|float)")).found
    check not search("", re("(int|uint|float)")).found

suite "a case-sensitive literal compared in place":
  # The matcher compares a case-sensitive literal's bytes where it stands
  # instead of walking the ways a literal can match.  What bounds the walk
  # has to bound the compare too: the end an absent range or a look-behind
  # sets, a character the decoder does not start where the literal does, and
  # ``(?i)`` turned on or off partway.  An alternation of plain literals is
  # answered by its trie and never reaches the compare, so the branches below
  # carry a capture.  Every answer is libonig 6.9.10's.

  test "a branch on the generic path still captures what it read":
    let m = search("bb=", re("(?:(b)|(b))+="))
    check m.matchSpan == 0 .. 3
    check m.boundaries[1] == 1 .. 2
    check m.boundaries[2] == UnsetSpan

  test "an absent range ends what the literal may consume":
    check not search("ab=", re("(?~|=)(?:(a)|b)+=")).found
    check search("ab=", re("(?~|=)(?:(a)|b)+(?~|)=")).matchSpan == 0 .. 3
    check not search("eéx", re("(?~|é)(?:(é)|e)+(?~|)x")).found

  test "a look-behind body stops at its window":
    # The atomic group cannot hand ``b`` back, so a ``(b)`` read past the
    # window at 1 would fail the look-behind there.
    let m = search("ab", re("(?<=(?>(a)(b)?))"))
    check m.matchSpan == 1 .. 1
    check m.boundaries[2] == UnsetSpan
    check search("abc", re("(?<=(?>(a)(b)?))c")).boundaries[2] == 1 .. 2

  test "escapes and characters of several bytes":
    check search(".-.=", re("(?:(\\.)|-)+=")).boundaries[1] == 2 .. 3
    let m = search("éeéx", re("(?:(é)|e)+x"))
    check m.matchSpan == 0 .. 6
    check m.boundaries[1] == 3 .. 5
    check search("Éex", re("(?:(é)|e)+x")).matchSpan == 2 .. 4

  test "malformed bytes are not the character they would decode to":
    # ``\xC1\x81`` is an overlong ``A``; ``\xC3`` swallows the ``\xC3`` of the
    # ``é`` behind it, so that ``é`` starts inside a character.
    check not search("\xC1\x81", re("(?:x|y)?A")).found
    check search("\xC1\x81A", re("(?:x|y)?A")).matchSpan == 2 .. 3
    check not search("\xC3\xC3\xA9y", re("(?:x|(é))+y")).found
    check search("\xC3\xA9y", re("(?:x|(é))+y")).matchSpan == 0 .. 3

  test "\\b reads the characters beside it as Oniguruma does":
    # The character before is read from the first byte back that is no
    # continuation byte, however far, through the bytes its lead declares,
    # past the position too: ``\xE3\x81f`` is U+3066, a word character.  A
    # sequence the end truncates is a character, ``\xC3`` alone U+00C3.
    # Each answer is libonig 6.9.10's.
    check not search("aa\xE3\x81fooxyz", re("()\\bfox?")).found
    check not search("aa\xE3\x81fooxyz", re("(?:(?:a|)oobo|\\bfo)")).found
    check not search("a\x81\x81\x81\x81f", re("\\bf")).found
    check not search("f\xC3", re("f\\b")).found
    check search("f\xC3", re("f\\B")).matchSpan == 0 .. 1
    check not search("x\xE3\x81", re("x\\b")).found
    check search("\xE9foo", re("(?=f)(?:f|\\bf)")).matchSpan == 1 .. 2
    # The same reading for ``\<`` and ``\>``.
    check not search("a\x81\x81\x81\x81f", re("\\<f", {rfWordBeginEnd})).found
    check not search("f\xC3", re("f\\>", {rfWordBeginEnd})).found

  test "(?i) turned on and off partway":
    check search("aBcabC", re("(?:a(?i)b(?-i)c)+")).matchSpan == 0 .. 3

suite "a class under (?i) answered from what it holds":
  # The compiler derives, for each class read under ``(?i)``, the ASCII bytes
  # its atoms accept folding and which multi-character fold sources it
  # holds; the matcher reads both instead of walking the atoms at each test.
  # Every answer here is libonig 6.9.10's.

  test "an ASCII byte through a member that folds to it":
    check search("k", re("(?i)[\xE2\x84\xAA]")).matchSpan == 0 .. 1
    check search("K", re("(?i)[\xE2\x84\xAA]")).matchSpan == 0 .. 1
    check not search("k", re("(?I)[\xE2\x84\xAA]")).found
    check search("s", re("(?i)[\xC5\xBF]")).matchSpan == 0 .. 1
    check search("Ab_9-", re("(?i)[_$[:alnum:]]+")).matchSpan == 0 .. 4
    check search("xK", re("(?i)[^k]")).matchSpan == 0 .. 1
    check not search("K", re("(?i)[^k]")).found

  test "a fold source keeps its expansion, and a class without one its way":
    check search("ss", re("(?i)[\xC3\x9F]")).matchSpan == 0 .. 2
    check search("aSSb", re("(?i)[a-z\xC3\x9F]+")).matchSpan == 0 .. 4
    check search("AbC1", re("(?i)[a-z]+")).matchSpan == 0 .. 3
    check search("\xE2\x84\xAA", re("(?i)[k]")).matchSpan == 0 .. 3

  test "an expansion starts at a byte of either case, and at no other":
    # A fold variant is turned away before the class is read when the
    # subject's ASCII byte cannot start its expansion.
    check search("SS", re("(?i)[\xC3\x9F]")).matchSpan == 0 .. 2
    check search("xss", re("(?i)[\xC3\x9F]")).matchSpan == 1 .. 3
    check search("\xC5\xBFs", re("(?i)[\xC3\x9F]")).matchSpan == 0 .. 3
    check search("ST", re("(?i)[\xEF\xAC\x85]")).matchSpan == 0 .. 2
    check search("st", re("(?i)[\xEF\xAC\x85]")).matchSpan == 0 .. 2
    check search("xfFi", re("(?i)[\xEF\xAC\x83]")).matchSpan == 1 .. 4
    check search("\xCA\xBCn", re("(?i)[\xC5\x89]")).matchSpan == 0 .. 3
    check not search("n", re("(?i)[\xC5\x89]")).found
    check search("xs", re("(?i)[a-z\xC3\x9F]+")).matchSpan == 0 .. 2
    check search("qz", re("(?i)[\\x{7f}-\\x{10ffff}a-z]+")).matchSpan == 0 .. 2
    check search("q-z", re("(?i)[\\x{7f}-\\x{10ffff}a-z]+")).matchSpan == 0 .. 1
    check not search("qz", re("(?i)[\\x{7f}-\\x{10ffff}]+")).found
    check search("\xD0\x96\xD0\xB6ss", re("(?i)[\xD0\xB0-\xD1\x8F\xC3\x9F]+")).matchSpan ==
      0 .. 6
    check search(
      "\xE6\xBC\xA2\xE5\xAD\x97SS", re("(?i)[\xE4\xB8\x80-\xE9\xBE\xA5\xC3\x9F]+")
    ).matchSpan == 0 .. 8
    check not search("\xC5s", re("(?i)[\xC3\x9F]")).found
    # An overlong form reads as the character it spells: \xE0\x85\xBF is ſ.
    check search("\xE0\x85\xBFs", re("(?i)[\xC3\x9F]")).matchSpan == 0 .. 4
    check search("\xF0\x80\x85\xBFs", re("(?i)[\xC3\x9F]")).matchSpan == 0 .. 5

  test "every expansion starts at each character sharing its first one's fold":
    # One search for each fold variant and each character its expansion can
    # start at, ASCII or not.
    var searched = 0
    for f in MultiCharFolds:
      var rest = ""
      for k in 1 ..< f.len:
        rest.add toUTF8(Rune(f.expansion[k]))
      let pattern = re("(?i)[" & toUTF8(Rune(f.source)) & "]")
      for v in caseFoldVariants(Rune(f.expansion[0])):
        let subject = toUTF8(v) & rest
        checkpoint subject.escape
        check search(subject, pattern).matchSpan == 0 .. subject.len
        inc searched
    check searched >= 47 # under Unicode 17.0.0; a later release may add more

  test "the flags in force decide, not the pattern's":
    check not search("AA", re("(?i:[a-z])[a-z]")).found
    check search("Aa", re("(?i:[a-z])[a-z]")).matchSpan == 0 .. 2

  test "a look-behind on a class without a fold source":
    check not search("Ax", re("(?i)(?<![a-z])x")).found
    check search("-x", re("(?i)(?<![a-z])x")).matchSpan == 1 .. 2
    check not search("\xE2\x84\xAAx", re("(?i)(?<![a-z])x")).found
    check search("ssx", re("(?i)(?<=[\xC3\x9F])x")).matchSpan == 2 .. 3

suite "a class under (?i) tries one character before a fold expansion":
  # Where a class can take one character or a multi-character fold (ß for
  # "ss", ﬁ for "fi"), Oniguruma takes the character first and reaches the
  # expansions only by backtracking, in code-point order.  ``(?I)`` expands
  # no member at all.  Each row is every group's span from a forward search /
  # from a backward search, all libonig 6.9.10's.  One test for all of
  # them: each ``test`` costs four module-level globals, and this file is
  # near ``refc``'s limit.
  proc spans(subject, pattern: string): string =
    let r = re(pattern)
    var parts: seq[string]
    for m in [search(subject, r), searchBackward(subject, r)]:
      if m.found:
        var groups: seq[string]
        for s in m.boundaries:
          groups.add(
            if s.a < 0:
              "-"
            else:
              $s.a & ".." & $s.b
          )
        parts.add groups.join(" ")
      else:
        parts.add "none"
    parts.join(" / ")

  proc checkRows(rows: openArray[(string, string, string)]) =
    for (pattern, subject, want) in rows:
      checkpoint pattern & " on " & subject.escape
      check spans(subject, pattern) == want

  # The character first, whatever order the class lists them in.
  const CharacterFirst = [
    ("(?i)[s\xC3\x9F]", "ss", "0..1 / 1..2"),
    ("(?i)[\xC3\x9Fs]", "ss", "0..1 / 1..2"),
    ("(?i)[s\xC3\x9F]", "Ss", "0..1 / 1..2"),
    ("(?i)[\\w]", "ss", "0..1 / 1..2"),
    ("(?i)[\\p{L}]", "ss", "0..1 / 1..2"),
    ("(?i)[\\x{7f}-\\x{10ffff}]", "ss", "0..1 / 1..2"),
    ("(?i)[\\w.]", "fi", "0..1 / 1..2"),
    ("(?i)[\xEF\xAC\x81f]", "fi", "0..1 / 0..1"),
    ("(?i)[\xEF\xAC\x83f]", "ffi", "0..1 / 1..2"),
    ("(?i)[\xCE\xB1-\xCF\x89\xCE\x90]+", "\xCE\x99\xCC\x88\xCC\x81", "0..2 / 0..2"),
    ("(?i)([s\xC3\x9F])", "ss", "0..1 0..1 / 1..2 1..2"),
  ]

  # Backtracking reaches the expansions, in code-point order.
  const Backtracking = [
    ("(?i)[\xC3\x9F]", "ss", "0..2 / 0..2"),
    ("(?i)[\xEF\xAC\x80\xEF\xAC\x83]", "ffi", "0..2 / 0..2"),
    ("(?i)[s\xC3\x9F]x", "ssx", "0..3 / 1..3"),
    ("(?i)\\A[s\xC3\x9F]\\z", "ss", "0..2 / 0..2"),
    ("(?i)[s\xC3\x9F]$", "ss", "0..2 / 1..2"),
    ("(?i)[s\xC3\x9F]{2}", "sss", "0..2 / 1..3"),
    ("(?i)[s\xC3\x9F]{2}$", "sss", "0..3 / 1..3"),
    ("(?i)[s\xC3\x9F]+?$", "ss", "0..2 / 1..2"),
  ]

  # An atomic group keeps the first way, the character.
  const Atomic = [
    ("(?i)(?>[s\xC3\x9F])", "ss", "0..1 / 1..2"),
    ("(?i)(?>[s\xC3\x9F])s", "ss", "0..2 / 0..2"),
    ("(?i)(?>[s\xC3\x9F])$", "ss", "1..2 / 1..2"),
    ("(?i)[s\xC3\x9F]++s", "sss", "none / none"),
  ]

  # The order shows under every flag scope.
  const Scopes = [
    ("(?iW)[s\xC3\x9F]", "ss", "0..1 / 1..2"),
    ("(?iW)[\xC3\x9F]", "ss", "0..2 / 0..2"),
    ("(?iD)[s\xC3\x9F]", "ss", "0..1 / 1..2"),
    ("(?iS)[s\xC3\x9F]", "ss", "0..1 / 1..2"),
    ("(?iP)[s\xC3\x9F]", "ss", "0..1 / 1..2"),
    ("(?i:[s\xC3\x9F])", "ss", "0..1 / 1..2"),
    ("(?i:[\xC3\x9F])", "ss", "0..2 / 0..2"),
    ("(?i)(?-i:[s\xC3\x9F])", "ss", "0..1 / 1..2"),
    ("(?i)(?-i:[\xC3\x9F])", "ss", "none / none"),
  ]

  # ``(?I)`` expands no member to several characters.
  const AsciiOnly = [
    ("(?iI)[\xC3\x9F]", "ss", "none / none"),
    ("(?iI)[\xEF\xAC\x85]", "st", "none / none"),
    ("(?iI)(?>[\xC3\x9F])", "ss", "none / none"),
    ("(?iI)(?<=[\xC3\x9F])x", "ssx", "none / none"),
    ("(?iI)[s\xC3\x9F]", "ss", "0..1 / 1..2"),
    ("(?iI)[a-z\xC3\x9F]+", "ss", "0..2 / 1..2"),
    ("(?iI)[\xC3\x9F]", "\xC3\x9F", "0..2 / 0..2"),
    ("(?iI)[\xC3\x9F]", "\xE1\xBA\x9E", "none / none"),
  ]

  test "the character first, the expansions by backtracking, none under (?I)":
    checkRows(CharacterFirst)
    checkRows(Backtracking)
    checkRows(Atomic)
    checkRows(Scopes)
    checkRows(AsciiOnly)

suite "an alternation takes no capture snapshot":
  # Backtracking into an alternation does not copy the capture vector back:
  # every capture written after its choice point carries an undo of its own,
  # popped first.  So each row writes group 1 after the alternation, fails,
  # and takes a later branch that never writes it, through each of the three
  # choice points (the trie, the first-byte hints, the plain walk) and each
  # way a capture leaves an undo behind.  Every answer is libonig 6.9.10's.
  proc readsUnset(pattern: string): bool =
    let m = search("abc", re(pattern))
    m.matchSpan == 0 .. 3 and m.boundaries[1] == UnsetSpan

  test "a group closed in the continuation":
    check readsUnset("(?:a|ab)(?:(b)x|c)") # trie
    check readsUnset("(?:a|a.|b)(?:(b)x|c)") # first-byte hints
    check readsUnset("(?:a|a.)(?:(b)x|c)") # plain

  test "a group written inside a construct that commits":
    check readsUnset("(?:a|ab)(?:(?=(b))x|c)")
    check readsUnset("(?:a|a.)(?:(?=(b))x|c)")
    check readsUnset("(?:a|a.)(?:(?>(b))x|c)")
    check readsUnset("(?:a|a.|b)(?:(?>(b)+)x|c)")

  test "a group written next to \\K and a backreference":
    check readsUnset("(?:a|a.)(?:\\K(b)x|c)")
    check readsUnset("(?:a|a.)(?:(b)\\1x|c)")

suite "a repetition watching no group takes no capture snapshot":
  # A repetition's choice puts back the scalars only, unless its empty check
  # watches a group: as for an alternation, every capture an iteration
  # writes carries an undo of its own, popped before the choice is reached.
  # Each row writes group 1 in an iteration it gives up, and the match that
  # wins never writes it.
  proc readsUnset(pattern: string): bool =
    let m = search("abc", re(pattern))
    m.matchSpan == 0 .. 3 and m.boundaries[1] == UnsetSpan

  test "a group closed in the iteration":
    check readsUnset("a(?:(b)x)*bc")
    check readsUnset("a(?:(b)x)+?|abc")
    check readsUnset("a(?:(b)x|b)*?c")

  test "a group written inside a construct that commits":
    check readsUnset("a(?:(?=(b))bx)*bc")
    check readsUnset("a(?:(?>(b))x)*bc")
    check readsUnset("a(?:(?=(b))bx|b)*?c")

suite "a kept look-ahead undoes the groups it wrote":
  # A look-ahead keeps its body's captures behind one entry: a run of the
  # groups that changed, or past a share of them the whole snapshot.  Both
  # put back every group when the match backtracks past the look-ahead.
  proc allUnset(pattern: string): bool =
    let m = search("abc", re(pattern))
    if m.matchSpan != 0 .. 3:
      return false
    for i in 1 ..< m.boundaries.len:
      if m.boundaries[i] != UnsetSpan:
        return false
    true

  test "a few groups of many":
    check allUnset("(z)?".repeat(30) & "a(?:(?=(b)(c)?)bx|bc)")

  test "every group":
    check allUnset("a(?:(?=(b)(c)?" & "()".repeat(30) & ")bx|bc)")

suite "a (?i) string unravels as Oniguruma's fold windows":
  # Oniguruma's ``unravel_case_fold_string`` cuts a ``(?i)`` string left to
  # right into windows: three or two characters whose folds spell a
  # multi-character fold (``ffi``, ``ss``), the longer first, else one.  A
  # window, and a fold source written alone (``ß``), is a choice of plain
  # strings; any other character a class of its case variants.  Every row is
  # libonig 6.9.10's answer.
  const LongS3 = "\xE0\x85\xBF" # ſ, overlong
  const LongS4 = "\xF0\x80\x85\xBF" # ſ, overlong
  const LongSharpS = "\xE0\x83\x9F" # ß, overlong

  test "a fold matches inside one window, not across two":
    check search("ßs", re("(?i)sss")).matchSpan == 0 .. 3
    check not search("sß", re("(?i)sss")).found
    check search("ßß", re("(?i)ssss")).matchSpan == 0 .. 4
    check not search("sßß", re("(?i)sssss")).found
    check not search("sﬆ", re("(?i)sst")).found
    check search("aßt", re("(?i)asst")).matchSpan == 0 .. 4
    check search("xß", re("(?i)xss")).matchSpan == 0 .. 3

  test "the three-character window comes first":
    check search("ﬃ", re("(?i)ffi")).matchSpan == 0 .. 3
    check not search("ﬀi", re("(?i)ffi")).found
    check not search("fﬁ", re("(?i)ffi")).found
    check search("ﬀf", re("(?i)fff")).matchSpan == 0 .. 4
    check not search("fﬀ", re("(?i)fff")).found

  test "a window matches its characters' case variants one by one":
    check search("sſ", re("(?i)ss")).matchSpan == 0 .. 3
    check search("\xC5\xBF\xC5\xBF", re("(?i)ss")).matchSpan == 0 .. 4
    check search("ẞ", re("(?i)ss")).matchSpan == 0 .. 3
    check search("ﬆ", re("(?i)ſt")).matchSpan == 0 .. 3

  test "a window takes no overlong or stray-byte form":
    check not search(LongS3 & "s", re("(?i)ss")).found
    check not search("s" & LongS3, re("(?i)ss")).found
    check not search(LongS4 & LongS4, re("(?i)ss")).found
    check not matchAt(LongS4 & LongS4, re("(?i)ss\\Z"), 0).found
    check not search(LongS4 & "t", re("(?i)st")).found
    check not search(LongSharpS, re("(?i)ss")).found
    check not matchAt("\xF0\x8F\xAC\x80", re("(?i)ff\\Z"), 0).found
    check not search("\xC5?s", re("(?i)ss")).found
    # Outside a window an s is a class, which reads an overlong ſ.
    check search(LongS4 & "a", re("(?i)sa")).matchSpan == 0 .. 5
    check search("\xC5?a", re("(?i)sa")).matchSpan == 0 .. 3

  test "a fold source written alone takes no overlong form":
    check not search("1" & LongSharpS, re("(?i)\\x{DF}")).found
    check not search("s" & LongS3, re("(?i)ß")).found
    check search("sſ", re("(?i)ß")).matchSpan == 0 .. 3
    check search("ẞ", re("(?i)ß")).matchSpan == 0 .. 3
    # A class still reads it.
    check search("1" & LongSharpS, re("(?i)[\\x{DF}]")).matchSpan == 1 .. 4

  test "a look-behind keeps reni's reading":
    # Oniguruma unravels a string one character for one there, so an overlong
    # ſ matches; it also applies no multi-character fold, which reni still
    # does (``(?<=(?i)ss)x`` on ``ßx``).
    check search(LongS3 & "sx", re("(?<=(?i)ss)x")).matchSpan == 4 .. 5
    check search(LongS3 & "sx", re("(?i)(?<=ss)x")).matchSpan == 4 .. 5
