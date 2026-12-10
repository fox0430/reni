## ``rfSimpleCaseFold``: ``(?i)`` by Unicode's simple case folding, one
## character for one.  Every answer is libonig 6.9.10's with
## ``INTERNAL_ONIGENC_CASE_FOLD_MULTI_CHAR`` taken out of its case fold flag,
## which drops the S mappings of CaseFolding.txt with the F ones.

import std/unittest

import reni

proc sf(pattern: string, flags: RegexFlags = {rfIgnoreCase}): Regex =
  re(pattern, flags + {rfSimpleCaseFold})

suite "rfSimpleCaseFold":
  test "a fold source matches itself alone":
    check search("xßx", sf("ß")).matchSpan == 1 .. 3
    check not search("xẞx", sf("ß")).found
    check not search("xßx", sf("ẞ")).found
    check search("xẞx", sf("ẞ")).matchSpan == 1 .. 4
    check not search("ᾼ", sf("ᾳ")).found
    check not search("ﬆ", sf("ﬅ")).found
    check search("ﬁ", sf("ﬁ")).matchSpan == 0 .. 3
    check not search("ss", sf("ß")).found
    check not search("SS", sf("\\x{DF}")).found
    check not search("fi", sf("ﬁ")).found
    check not search("ffi", sf("(?:ﬃ)+")).found

  test "a string takes no fold source":
    check not search("ß", sf("ss")).found
    check not search("ẞ", sf("ss")).found
    check not search("ﬁ", sf("fi")).found
    check not search("ﬃ", sf("ffi")).found
    check not search("ﬆ", sf("st")).found
    check not search("STRASSE", sf("straße")).found
    check not search("Straße", sf("strasse")).found
    check not search("STRAẞE", sf("straße")).found
    check search("STRAßE", sf("straße")).matchSpan == 0 .. 7
    check search("aßt", sf("aßt")).matchSpan == 0 .. 4

  test "a bracket class takes no expansion":
    check not search("ss", sf("[ß]")).found
    check not search("fi", sf("[aﬁ]")).found
    check not search("ẞ", sf("[ß]")).found
    check not search("ẞ", sf("[\\x{DF}-\\x{E0}]")).found
    check not search("ᾈ", sf("[\\x{1F80}-\\x{1F87}]")).found
    check not search("ß", sf("[\\p{Lu}]")).found
    check search("ẞ", sf("[^ß]")).matchSpan == 0 .. 3
    check search("ßss", sf("[a-zß]+")).matchSpan == 0 .. 4
    check search("ßss", sf("[ß]+")).matchSpan == 0 .. 2
    check search("ﬁ", sf("[^f]")).matchSpan == 0 .. 3

  test "a repeat takes one character at a time":
    check search("ßßẞss", sf("ß+")).matchSpan == 0 .. 4
    check search("ssß", sf("s+")).matchSpan == 0 .. 2
    check search("ssß", sf("(?:ss)+")).matchSpan == 0 .. 2
    check search("ßs", sf("(?~ss)")).matchSpan == 0 .. 3
    check search("ßss", sf("(?~ss)")).matchSpan == 0 .. 2
    check search("ssß", sf("(?~ß)")).matchSpan == 0 .. 2

  test "the folds of one character to another stay":
    check search("ſ", sf("s")).matchSpan == 0 .. 2
    check search("S", sf("ſ")).matchSpan == 0 .. 1
    check search("K", sf("k")).matchSpan == 0 .. 3
    check search("ἀι", sf("ἈΙ")).matchSpan == 0 .. 5
    check search("ǅ", sf("ǆ")).matchSpan == 0 .. 2

  test "a look-behind and a backreference":
    check not search("ssx", sf("(?<=ß)x")).found
    check not search("ßx", sf("(?<=ss)x")).found
    check not search("ssx", sf("(?<=[ß])x")).found
    check not search("ẞx", sf("(?<=ß)x")).found
    check search("ẞx", sf("(?<=ẞ)x")).matchSpan == 3 .. 4
    check not search("ᾼa", sf("(?<=ᾳ)a")).found
    check search("ßßz", sf("(ß)(?<=\\1{2})z")).matchSpan == 2 .. 5
    check search("ßß", sf("(ß)\\1")).matchSpan == 0 .. 4
    check not search("ßss", sf("(ß)\\1")).found
    check not search("ssß", sf("(ss)\\1")).found

  test "a fold source refuses an overlong form and a stray byte":
    # Every fold source stays its own bytes.  A character with a case
    # variant is a class, which reads the overlong form leniently.
    check not search("\xE0\x83\x9F", sf("ß")).found
    check not search("\xE0\x83\x9Fz", sf("(?<=ß)z")).found
    check not search("\xC3_", sf("ß")).found
    check not search("\xF0\x8F\xAC\x81", sf("ﬁ")).found
    check not search("\xF0\x8F\xAC\x81z", sf("(?<=ﬁ)z")).found
    check search("\xE0\x85\xBF", sf("s")).matchSpan == 0 .. 3

  test "an inline (?i) folds simply too":
    check not search("ss", sf("(?i)ß", {})).found
    check not search("ss", sf("x|(?i:ß)", {})).found
    check search("ß", sf("x|(?i:ß)", {})).matchSpan == 0 .. 2
    check not search("ẞ", sf("x|(?i:ß)", {})).found
    check not search("xßx", sf("x(?i)ss", {})).found
    check not search("ẞ", sf("(?-i:ß)")).found

  test "without (?i), or under (?I), it changes nothing":
    check not search("ẞ", sf("ß", {})).found
    check search("ß", sf("ß", {})).matchSpan == 0 .. 2
    check not search("ẞ", sf("(?iI)ß", {})).found
    check not search("ss", sf("(?iI)ß", {})).found
    check search("S", sf("(?iI)s", {})).matchSpan == 0 .. 1

  test "the flag is kept":
    check rfSimpleCaseFold in sf("a").flags
    check rfSimpleCaseFold in sf("(?-i)a").flags
    let r = sf("straße")
    check not search("STRASSE", re(r.pattern, r.flags)).found

  test "with rfSmartCase":
    let r = re("straße", {rfSmartCase, rfSimpleCaseFold})
    check rfIgnoreCase in r.flags
    check search("STRAßE", r).found
    check not search("STRAẞE", r).found
    check not search("STRASSE", r).found

  test "a scan and a backward search":
    var spans: seq[Span]
    for m in "ßssẞß".findAll(sf("ß")):
      spans.add m.matchSpan
    check spans == @[span(0, 2), span(7, 9)]
    check searchBackward("ßssẞss", sf("ß")).matchSpan == 0 .. 2
    check not searchBackward("ss", sf("ß")).found

  test "a small repeat runs its copies with no empty check":
    # Oniguruma writes these out as copies: no pair expands into a fold
    # source's alternatives, and no class into its expansions.
    check search("ssss", sf("(?:^(?:ss)?){2}")).matchSpan == 0 .. 2
    check search("fifi", sf("(?:^(?:fi)?){2}")).matchSpan == 0 .. 2
    check search("stst", sf("(?:^(?:st)?){2}")).matchSpan == 0 .. 2
    check search("ßß", sf("x?(?:\\b(?:[sß])?){2}")).matchSpan == 0 .. 2
    check search("aﬆ", sf("x?(?:\\B(?:K)?ﬆ?){2,}$")).matchSpan == 1 .. 4
    # A character with no case variant stays in Oniguruma's string, where a
    # run of one byte length is one operation: ``日本日`` is one, not three.
    const subject = "日本日本日日日日abcab日123"
    check search(subject, sf("(?:\\b(?:日本日)?){2}")).matchSpan == 0 .. 9
    check search(subject, sf("(?:\\b(?:日本日本)?){2}")).matchSpan == 0 .. 12
    # A fold source has no variant there: Oniguruma drops the S mappings
    # (``ß`` and ``ẞ``, ``ᾳ`` and ``ᾼ``) with the multi-character folds, so
    # ``ßßß`` is one operation, not three.
    check search("ßßßßßßßß", sf("(?:\\b(?:ßßß)?){2}")).matchSpan == 0 .. 6
    check search("ᾳᾳᾳᾳᾳᾳᾳ", sf("(?:\\b(?:ᾳᾳᾳ)?){2}")).matchSpan ==
      0 .. 9
    check search("ﬅﬅﬅﬅﬅﬅ", sf("(?:\\b(?:ﬅﬅﬅ)?){2}")).matchSpan ==
      0 .. 9
    check search("ßß日ßß日", sf("(?:\\b(?:ßß日)?){2}")).matchSpan == 0 .. 7

  test "a match before \\Z past a stray lead byte":
    check search("x\xF0fi", sf("fi\\Z")).matchSpan == 2 .. 4
    check search("\xF0ŉ", sf("ŉ\\Z")).matchSpan == 1 .. 3
    check search("\xF0İ", sf("İ\\Z")).matchSpan == 1 .. 3
    check search("x\xF0ß", sf("ß\\Z")).matchSpan == 2 .. 4
    check search("x\xF0ẞ", sf("ẞ\\Z")).matchSpan == 2 .. 5
    check search("\xF0ᾳ", sf("ᾳ\\Z")).matchSpan == 1 .. 4
    # A class whose fold stays ASCII and holds no ``s`` or ``k`` takes one
    # byte.
    check search("\xF01", sf("[0-9]\\Z")).matchSpan == 1 .. 2
    check search("\xF0a", sf("[a-j]\\Z")).matchSpan == 1 .. 2
    check not search("\xF0k", sf("[a-k]\\Z")).found

  test "a fold source is searched as its bytes":
    check search("\xC5ß", sf("ß")).matchSpan == 1 .. 3
    check search("tF\xC5ﬁa", sf("ﬁ")).matchSpan == 3 .. 6
    check search("\xC5ŉ", sf("ŉ")).matchSpan == 1 .. 3
    check search("tF\xC5ﬁx", sf("ﬁx")).matchSpan == 3 .. 7
    # After a character with a case variant too: ``xﬁ`` is ``[xX]ﬁ`` there.
    check search("\xC5xﬁ", sf("xﬁ")).matchSpan == 1 .. 5
    check search("\xC5Xxﬁ", sf("Xxﬁ")).matchSpan == 1 .. 6
    check search("\xC5ﬁxﬁ", sf("ﬁxﬁ")).matchSpan == 1 .. 8
    check not search("\xC5\xE2\x84\xAAﬁ", sf("kﬁ")).found

  test "line mode":
    let r = re("ß$", {rfIgnoreCase, rfSimpleCaseFold, rfLineMode})
    check not search("ss\nx", r).found
    check not search("ss\nẞ\n", r).found
    check search("ss\nß\n", r).matchSpan == 3 .. 5
