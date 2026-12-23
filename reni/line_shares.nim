## Line mode: how often a byte occurs in a line, and ends one, which decides
## whether a search finds its lines by what they hold or by how they end
## ([lineTailLed]).

import types

# Parts per million of lines that hold each byte (``LineHasShare``) and that
# end in it (``LineEndShare``), over a corpus of source code: every file under
# a developer's ``~/git`` that ``rg`` types as C, C++, Rust, Python,
# JavaScript, TypeScript, Go, Java, Nim, shell, Lua, Ruby, C#, Kotlin,
# Swift, PHP, Haskell, OCaml or Zig, without ``nimcache`` or files past 5 MB:
# 46,692 files, 407 MB, 10.58 M lines of 38 bytes on average.  A corpus
# heavy with data files gives other shares (``\t`` in 5% of lines, ``1`` in
# 47%), and keeps ``\t$`` lead-led; see notes/SHIRABE_LINE_COST.md §5.4.
# ``ByteWeight`` does not stand in: it weighs ``)`` as a control byte, yet
# ``)`` is in 29% of lines.
const
  LineHasShare: array[256, uint32] = [
    0'u32, 0'u32, 0'u32, 0'u32, 0'u32, 0'u32, 0'u32, 0'u32, 1'u32, 258634'u32, 0'u32,
    0'u32, 0'u32, 10613'u32, 0'u32, 0'u32, 0'u32, 0'u32, 0'u32, 0'u32, 0'u32, 0'u32,
    0'u32, 0'u32, 0'u32, 0'u32, 0'u32, 1'u32, 0'u32, 0'u32, 0'u32, 0'u32, 802530'u32,
    23767'u32, 126602'u32, 51355'u32, 14796'u32, 5542'u32, 21505'u32, 47347'u32,
    286468'u32, 288877'u32, 88328'u32, 20138'u32, 260697'u32, 61850'u32, 314052'u32,
    103635'u32, 106263'u32, 87383'u32, 64662'u32, 46424'u32, 42005'u32, 31912'u32,
    37406'u32, 24910'u32, 34060'u32, 27227'u32, 232311'u32, 114029'u32, 22369'u32,
    233216'u32, 28688'u32, 10340'u32, 20880'u32, 86173'u32, 64057'u32, 123655'u32,
    74854'u32, 105793'u32, 67168'u32, 37817'u32, 35493'u32, 94864'u32, 9420'u32,
    27244'u32, 77109'u32, 69250'u32, 80423'u32, 69986'u32, 89607'u32, 6876'u32,
    85127'u32, 140420'u32, 119340'u32, 39606'u32, 35714'u32, 32169'u32, 10465'u32,
    13319'u32, 8694'u32, 67788'u32, 11826'u32, 67516'u32, 2243'u32, 65216'u32,
    19841'u32, 500441'u32, 191202'u32, 413700'u32, 375931'u32, 655454'u32, 302881'u32,
    241499'u32, 257094'u32, 531737'u32, 38197'u32, 153831'u32, 431768'u32, 280709'u32,
    541802'u32, 504366'u32, 329386'u32, 35581'u32, 543438'u32, 503964'u32, 591684'u32,
    371280'u32, 156855'u32, 134277'u32, 159354'u32, 185400'u32, 33334'u32, 135759'u32,
    14101'u32, 136059'u32, 627'u32, 0'u32, 3100'u32, 2346'u32, 2358'u32, 1381'u32,
    1324'u32, 768'u32, 999'u32, 826'u32, 1755'u32, 1533'u32, 921'u32, 1482'u32,
    1393'u32, 1113'u32, 412'u32, 1108'u32, 797'u32, 752'u32, 1025'u32, 666'u32,
    1759'u32, 1110'u32, 1025'u32, 1380'u32, 694'u32, 1160'u32, 710'u32, 1018'u32,
    947'u32, 584'u32, 602'u32, 1062'u32, 780'u32, 1155'u32, 655'u32, 566'u32, 893'u32,
    1005'u32, 970'u32, 1174'u32, 1300'u32, 600'u32, 1294'u32, 1224'u32, 536'u32,
    829'u32, 1544'u32, 1173'u32, 876'u32, 662'u32, 418'u32, 849'u32, 800'u32, 455'u32,
    481'u32, 423'u32, 1209'u32, 621'u32, 927'u32, 1052'u32, 1662'u32, 664'u32, 933'u32,
    923'u32, 0'u32, 0'u32, 132'u32, 502'u32, 114'u32, 82'u32, 21'u32, 2'u32, 11'u32,
    9'u32, 5'u32, 4'u32, 19'u32, 2'u32, 44'u32, 18'u32, 105'u32, 96'u32, 3'u32, 2'u32,
    1'u32, 3'u32, 5'u32, 22'u32, 75'u32, 74'u32, 21'u32, 40'u32, 0'u32, 0'u32, 1'u32,
    1'u32, 59'u32, 104'u32, 2079'u32, 2424'u32, 1311'u32, 2128'u32, 2203'u32, 1671'u32,
    1637'u32, 1228'u32, 12'u32, 15'u32, 21'u32, 12'u32, 0'u32, 990'u32, 241'u32, 0'u32,
    0'u32, 2'u32, 0'u32, 0'u32, 0'u32, 0'u32, 0'u32, 0'u32, 0'u32, 0'u32, 0'u32, 0'u32,
    0'u32, 0'u32,
  ]
  LineEndShare: array[256, uint32] = [
    0'u32, 0'u32, 0'u32, 0'u32, 0'u32, 0'u32, 0'u32, 0'u32, 0'u32, 125'u32, 0'u32,
    0'u32, 0'u32, 10613'u32, 0'u32, 0'u32, 0'u32, 0'u32, 0'u32, 0'u32, 0'u32, 0'u32,
    0'u32, 0'u32, 0'u32, 0'u32, 0'u32, 0'u32, 0'u32, 0'u32, 0'u32, 0'u32, 556'u32,
    215'u32, 22486'u32, 7173'u32, 24'u32, 21'u32, 2196'u32, 3600'u32, 11552'u32,
    122145'u32, 14022'u32, 1580'u32, 115033'u32, 1151'u32, 41737'u32, 13872'u32,
    8977'u32, 5495'u32, 4196'u32, 1788'u32, 2865'u32, 1248'u32, 1247'u32, 790'u32,
    1409'u32, 757'u32, 52219'u32, 97732'u32, 101'u32, 11783'u32, 1789'u32, 223'u32,
    9'u32, 446'u32, 223'u32, 403'u32, 447'u32, 587'u32, 1439'u32, 87'u32, 231'u32,
    205'u32, 10'u32, 108'u32, 223'u32, 95'u32, 344'u32, 104'u32, 87'u32, 11'u32,
    222'u32, 269'u32, 813'u32, 76'u32, 27'u32, 59'u32, 117'u32, 140'u32, 22'u32,
    3177'u32, 639'u32, 11112'u32, 92'u32, 236'u32, 4071'u32, 2179'u32, 1092'u32,
    1655'u32, 12395'u32, 30705'u32, 2095'u32, 5159'u32, 2185'u32, 1186'u32, 173'u32,
    4746'u32, 8978'u32, 1486'u32, 12295'u32, 2469'u32, 1736'u32, 132'u32, 14020'u32,
    14612'u32, 18253'u32, 83'u32, 576'u32, 872'u32, 1844'u32, 3783'u32, 81'u32,
    91172'u32, 1403'u32, 76142'u32, 10'u32, 0'u32, 15'u32, 50'u32, 215'u32, 0'u32,
    60'u32, 0'u32, 19'u32, 3'u32, 15'u32, 95'u32, 5'u32, 93'u32, 20'u32, 20'u32, 4'u32,
    10'u32, 6'u32, 15'u32, 17'u32, 3'u32, 29'u32, 1'u32, 3'u32, 16'u32, 8'u32, 26'u32,
    5'u32, 1'u32, 2'u32, 5'u32, 2'u32, 11'u32, 5'u32, 1'u32, 2'u32, 1'u32, 4'u32, 6'u32,
    11'u32, 14'u32, 14'u32, 1'u32, 2'u32, 16'u32, 0'u32, 1'u32, 29'u32, 22'u32, 11'u32,
    2'u32, 2'u32, 2'u32, 4'u32, 0'u32, 2'u32, 9'u32, 5'u32, 1'u32, 3'u32, 5'u32, 4'u32,
    1'u32, 4'u32, 2'u32, 0'u32, 0'u32, 0'u32, 0'u32, 0'u32, 0'u32, 0'u32, 0'u32, 0'u32,
    0'u32, 0'u32, 0'u32, 0'u32, 0'u32, 0'u32, 0'u32, 0'u32, 0'u32, 0'u32, 0'u32, 0'u32,
    0'u32, 0'u32, 0'u32, 0'u32, 0'u32, 0'u32, 0'u32, 0'u32, 0'u32, 0'u32, 0'u32, 0'u32,
    0'u32, 0'u32, 0'u32, 0'u32, 0'u32, 0'u32, 0'u32, 0'u32, 0'u32, 0'u32, 0'u32, 0'u32,
    0'u32, 0'u32, 0'u32, 0'u32, 0'u32, 0'u32, 0'u32, 0'u32, 0'u32, 0'u32, 0'u32, 0'u32,
    0'u32, 0'u32, 0'u32, 0'u32, 0'u32, 0'u32, 0'u32,
  ]

const
  LineBytes = 38 ## Bytes a line holds on average, the corpus's.
  LeadLineCost = 345
    ## Instructions the lead-led walk spends on a line that holds the lead,
    ## past its scan, reading it back to its start and on to its end.
  LeadByteCost = 0.1 ## Instructions a byte of the lead-led walk's scan.
  TailLineCost = 170
    ## Instructions the tail-led walk spends on a line that ends in the tail
    ## set: the scan's re-entry, the line's start, the lead test.
  TailByteCost32 = 0.55 ## Instructions a byte of [findLineTail] under AVX2.
  TailByteCost16 = 1.0 ## The same under SSE2.
  TailMargin = 2.0
    ## How many times the tail-led walk's cost the lead-led walk's must pass.
    ## ``;\s*$`` and ``\{\s*$`` come out near even, and read tail-led they
    ## cost a data-heavy corpus about 36% more.

func shareOf(bytes: set[uint8], table: array[256, uint32]): float =
  ## The share of lines holding (or ending in) a byte of ``bytes``, as the sum
  ## of each byte's, at most 1.
  var ppm = 0'u32
  for b in bytes:
    ppm += table[b]
  min(1.0, float(ppm) / 1e6)

func leadShare(
    lineLit: RequiredLiteral,
    requiredByte: RequiredByteInfo,
    firstChar: FirstCharInfo,
    prefixLines: bool,
    hasLineRun: bool,
): float =
  ## The share of lines ``line_mode.lineCandidate`` finds, or -1 where it is
  ## not known: a run, a prefix of sets, a caseless string, or a string of
  ## two bytes or more other than a run of one blank (an indentation); a
  ## string's rate lies far below any of its bytes': ``end`` in 0.65% of
  ## lines, ``d`` in 12%.
  ##
  ## Where a string that alternatives share took the place of ``lineLit``,
  ## that is the literal from before, and the share an upper bound:
  ## ``lineCandidate`` finds only the lines that hold the string as well.
  if hasLineRun or prefixLines:
    return -1
  case lineLit.kind
  of rlString:
    let b = lineLit.str[0]
    if lineLit.str.len > 1:
      if b notin {' ', '\t'}:
        return -1
      for c in lineLit.str:
        if c != b:
          return -1
    return shareOf({uint8(b)}, LineHasShare)
  of rlSet:
    return shareOf(lineLit.set, LineHasShare)
  of rlFoldString, rlRun:
    return -1
  of rlNone:
    discard
  if requiredByte.valid:
    return shareOf({requiredByte.byte}, LineHasShare)
  case firstChar.kind
  of fcByte:
    shareOf({firstChar.byte}, LineHasShare)
  of fcByteSet:
    shareOf(firstChar.bytes, LineHasShare)
  of fcNone, fcAnchorStart, fcLineStart:
    1.0

func lineShare*(b: uint8): float =
  ## The share of lines that hold ``b``; a line's own end is in every one.
  if b in {uint8('\n'), uint8('\r')}:
    1.0
  else:
    shareOf({b}, LineHasShare)

func lineTailLed*(
    lineTail: set[uint8],
    lineLit: RequiredLiteral,
    requiredByte: RequiredByteInfo,
    firstChar: FirstCharInfo,
    prefixLines: bool,
    hasLineRun: bool,
    width: int,
): bool =
  ## Whether a forward line-mode search should find its lines by their last
  ## byte, one of ``lineTail``, and test each for its lead, rather than by
  ## the lead and test each line's end: where the lead-led walk costs more
  ## than [TailMargin] times the tail-led one, by the corpus shares above.
  ## ``width`` is the block the tail scan reads, 32 under AVX2, 16 under
  ## SSE2, 0 without a block scan (never tail-led).  Per line: lead-led
  ## costs the lead's share × [LeadLineCost] and its scan; tail-led the tail
  ## scan and the share ending in ``lineTail`` × [TailLineCost].  A line
  ## that matches costs the same either way and is left out.
  ##
  ## A string that took the place of ``lineLit`` is not weighed.  Its rate is
  ## a guess: led by ``self.``, ``(?:self\.a|self\.b).*\)$`` took 20 times as
  ## long over lines that all hold it and do not end in ``)``.  Where the
  ## string is rare the tail-led walk skips by it too.
  if lineTail == {} or width == 0:
    return false
  let lead = leadShare(lineLit, requiredByte, firstChar, prefixLines, hasLineRun)
  if lead < 0:
    return false
  let tail = shareOf(lineTail, LineEndShare)
  let byteCost = if width >= 32: TailByteCost32 else: TailByteCost16
  let leadCost = lead * LeadLineCost + LeadByteCost * LineBytes
  let tailCost = byteCost * LineBytes + tail * TailLineCost
  leadCost > TailMargin * tailCost
