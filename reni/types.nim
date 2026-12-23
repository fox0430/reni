## Core type definitions shared across the reni regex engine.
##
## This module defines the AST node tags, character-class atoms, flag and
## anchor enums, the compiled ``Regex`` object, and the ``Match`` / ``Span``
## result types used by the parser, compiler, and engine.  It also hosts the
## first-character and required-byte optimization analyses that the compiler
## runs on the parsed AST.
##
## Most of the surface exposed here (``Node``, ``NodeKind``, ``CcAtom``,
## ``ast``, etc.) is **internal API** — exported only so sibling modules in
## this package can cooperate — and is not part of the stable public
## contract.  User code should consume the documented API re-exported from
## ``reni`` instead.

import std/[bitops, hashes, tables, unicode]
import byte_scan, unicode_props_data
from pkg/unicodedb/casing import resolveCaseFold

type
  RegexError* = object of CatchableError
  RegexLimitError* = object of RegexError

  RegexFlag* = enum
    rfIgnoreCase ## (?i)
    rfMultiLine ## (?m) - dot matches newline (Oniguruma semantics)
    rfExtended ## (?x) - free-spacing mode
    rfAsciiWord ## (?W)
    rfAsciiDigit ## (?D)
    rfAsciiSpace ## (?S)
    rfAsciiPosix ## (?P)
    rfIgnoreCaseAscii ## (?I) - case-insensitive matching for ASCII only
    rfFindLongest ## (?L) - find longest match
    rfCaptureGroup ## Keep numbered captures alongside named ones (compile option).
    rfLineMode
      ## Search each line, without its ``\n``, as a subject of its own
      ## (compile option).  A match never holds a ``\n``; ``\A`` and ``^``
      ## hold at a line's start, ``\z``, ``\Z`` and ``$`` at its end; a
      ## look-around stops at both; a character never runs past the end of its
      ## line.  A final ``\n`` ends the last line rather than beginning an
      ## empty one, so the empty subject has no line.  The pattern may not
      ## spell a ``\n``: a literal one, or a bracket class of nothing else,
      ## is a ``RegexError``.
      ##
      ## A byte that is no part of well-formed UTF-8 (RFC 3629: no overlong
      ## form, no surrogate, nothing past U+10FFFF) is matched by nothing, as
      ## in rg, where the Oniguruma reading would let a stray lead byte take
      ## the bytes after it into one character.  So no match holds one: each
      ## stretch between them is a subject of its own, but a cut is no line
      ## edge, so ``^``, ``\A``, ``$``, ``\z`` and ``\Z`` hold only at the
      ## line's own start or end, and ``\B`` not beside the malformed byte.
      ## ``\b``, ``\<`` and ``\>`` read it as a non-word side, except that,
      ## as rg does, they and ``\B`` read the character before stray
      ## continuation bytes, in the same line, as the one before them, when it
      ## and they fit in four bytes: up to three such bytes after an ASCII
      ## character, none after a 4-byte one.  Under ``rfAsciiWord`` or
      ## ``rfAsciiPosix`` the byte is a non-word side to all four, and ``\B``
      ## is ``\b`` negated there too.  ``\y`` holds on both sides of it, as a
      ## cluster never spans it, and ``\Y`` on neither.  A look-around stops
      ## at the malformed byte, so ``(?!.)`` holds before one though ``$``
      ## does not.  A position a caller gives (``start``, ``pos``) must be a
      ## character's boundary: one inside a well-formed character is taken as
      ## it is, and the character's remaining bytes may then match.
      ##
      ## ``moNotBeginString`` takes ``\A`` from the line at offset 0 only,
      ## the one whose start is the buffer's; ``moNotBeginPosition`` takes
      ## ``\G`` from the line holding ``start``.  A scan (``findAll``,
      ## ``MatchScanner``) keeps the line it is in, and so does a loop of
      ## ``searchIntoCtx`` or ``matchAtIntoCtx`` under ``sameSubject``,
      ## until a call on the same context without the promise (every
      ## ``scanNext`` of a scanner without ``rfLineMode`` among them) drops
      ## it; one of ``searchIntoCtx``,
      ## ``searchBackwardIntoCtx`` or ``matchAtIntoCtx`` without it reads to
      ## both ends of the line holding its position on every call.
      ## Only a forward search skips the lines that lack a byte every match
      ## needs; a backward one searches each line it passes.
    rfCrlf
      ## Under ``rfLineMode``: a ``\r`` that is a line's last byte, before
      ## its ``\n`` or at the subject end, is not part of the line (compile
      ## option).  So ``foo$`` matches ``foo\r\n``, and ``a.`` does not.  A
      ## ``\r`` inside a line is an ordinary character.  The ``\n`` of a
      ## ``\r\n``, and the subject end after a final ``\r``, hold no line: a
      ## search from there begins with the next line, a backward one at the
      ## end of the line before, and ``matchAt`` there finds nothing.  The
      ## pattern may not spell a ``\r`` either, nor a bracket class of
      ## nothing but ``\r`` and ``\n``.  Without ``rfLineMode`` it is a
      ## ``RegexError``.
    rfWordBeginEnd
      ## Read ``\<`` as the start of a word and ``\>`` as its end, as GNU
      ## grep and rg do (compile option).  ``\<`` holds where a word
      ## character follows and none precedes, ``\>`` where one precedes and
      ## none follows; "word" is ``\w`` and ``\b``'s, so ``(?W)`` or
      ## ``(?P)`` makes both ASCII-only.
      ## Oniguruma's ``ONIG_SYN_OP_ESC_LTGT_WORD_BEGIN_END``.  Without it
      ## both are a literal ``<`` and ``>``.  Inside a bracket class they are
      ## literals either way.
    rfSmartCase
      ## Fold case when the pattern holds a literal and no uppercase one, as
      ## rg's ``--smart-case`` does (compile option): ``foo`` folds, ``Foo``
      ## does not.  A literal is a character the pattern writes out, plainly
      ## or as an escape (``\x41``), in a bracket class too (``[A-Z]``,
      ## both ends of a range).  A class escape or property names no
      ## literal: ``\p{Lu}foo`` and ``[[:upper:]]foo`` fold.  A pattern with
      ## no literal at all does not fold (``^\p{Ll}+$``).  "Uppercase" is
      ## the Unicode ``Uppercase`` property, as ``\p{Upper}`` reads it.  A
      ## UTF-8 byte sequence (``\xC3\xA9``) is the one character it encodes,
      ## ``é``, where rg reads ``\xC3`` as ``Ã``; the ``\M`` of ``\M-x`` is
      ## no literal.  Without ``rfWordBeginEnd``, ``\<`` and ``\>`` are the
      ## literals ``<`` and ``>``, where rg always reads them as word edges,
      ## so a grep front end gives both options.  It reads the pattern as
      ## written: an inline ``(?-i)`` still turns folding off, and
      ## ``rfIgnoreCase`` given as well folds regardless.
      ## When it folds, ``flags`` on the compiled ``Regex`` holds
      ## ``rfIgnoreCase``.
    rfSimpleCaseFold
      ## Fold case one character for one, as Oniguruma's case fold flag
      ## without ``INTERNAL_ONIGENC_CASE_FOLD_MULTI_CHAR`` does: by the C
      ## mappings of CaseFolding.txt, with no multi-character fold (compile
      ## option).  Under ``(?i)``, ``ß`` matches itself alone: not ``ss``,
      ## and not ``ẞ``, whose S mapping goes with the multi-character folds
      ## (so does ``ᾈ``'s to ``ᾀ``).  ``ss`` and ``[ß]`` do not match ``ß``
      ## and ``ss`` either, and ``ﬁ`` matches nothing but itself.  ``ſ`` and
      ## ``K`` (U+212A) still match ``s`` and ``k``.  A backreference
      ## compares the captured byte length under the full case folds either
      ## way.  Changes nothing without ``(?i)``, nor under ``(?I)``, which
      ## folds ASCII letters alone.

  RegexFlags* = set[RegexFlag]

  MatchOption* = enum
    moNotBeginString ## Disable ``\A`` for this call (ONIG_OPTION_NOT_BEGIN_STRING).
    moNotBeginPosition ## Disable ``\G`` for this call (ONIG_OPTION_NOT_BEGIN_POSITION).

  MatchOptions* = set[MatchOption]
    ## Per-call options; independent of the immutable compiled pattern.

  QuantKind* = enum
    qkGreedy
    qkLazy ## *?, +?, ??
    qkPossessive ## *+, ++, ?+

  AnchorKind* = enum
    akLineBegin ## ^
    akLineEnd ## $
    akStringBegin ## \A
    akStringEnd ## \z
    akStringEndOrNewline ## \Z
    akWordBoundary ## \b
    akNotWordBoundary ## \B
    akSearchBegin ## \G
    akKeep ## \K
    akGraphemeBoundary ## \y
    akNotGraphemeBoundary ## \Y
    akWordBegin ## \< under ``rfWordBeginEnd``
    akWordEnd ## \> under ``rfWordBeginEnd``

  CharTypeKind* = enum
    ctWord ## \w
    ctNotWord ## \W
    ctDigit ## \d
    ctNotDigit ## \D
    ctSpace ## \s
    ctNotSpace ## \S
    ctDot ## .
    ctHexDigit ## \h (Oniguruma extension)
    ctNotHexDigit ## \H
    ctAnyChar ## \O (true any char, incl. newline)
    ctNewlineSeq ## \R (any newline sequence)
    ctNotNewline ## \N (not a newline)
    ctGraphemeCluster ## \X (extended grapheme cluster)

  GraphemeMode* = enum
    gmNone ## default (no grapheme mode)
    gmGrapheme ## (?y{g}) - grapheme cluster mode
    gmWord ## (?y{w}) - word mode
    gmOff
      ## On a flag group, where ``gmNone`` leaves the mode alone: back to
      ## ``gmNone``.  Only [settleCallModes] writes it, around a call into a
      ## group written under no mode; the matcher's own mode is never this.

  AbsentKind* = enum
    abClear ## (?~|) - range clear: matches empty, widens the range back out
    abFunction ## (?~pattern) - longest match not containing pattern
    abExpression ## (?~|absent|expr) - match expr without absent
    abRange ## (?~|absent) - range marker (zero-width, sets constraint)

  LookaroundKind* = enum
    lkAhead ## (?=...)
    lkNegAhead ## (?!...)
    lkBehind ## (?<=...)
    lkNegBehind ## (?<!...)

  PosixClassName* = enum
    pcAlnum
    pcAlpha
    pcAscii
    pcBlank
    pcCntrl
    pcDigit
    pcGraph
    pcLower
    pcPrint
    pcPunct
    pcSpace
    pcUpper
    pcXdigit
    pcWord

  UniPropKind* = enum
    ## How a ``\p{...}`` property, resolved at compile time, is evaluated.
    upNever ## unknown name, which the parsers reject: matches nothing
    upAlways ## \p{Any}
    upCategory ## ``unicodeCategory(r)`` intersects ``catBits``
    upTypeMask ## ``unicodeTypes(r)`` shares *any* bit with ``typeBits``
    upPosix ## ``matchPosixClass(r, posixCls, false)``
    upWord ## bare ``\w`` / ``\p{Word}``: ``isWordChar(r, false)``
    upAscii ## code point <= U+007F
    upRanges
      ## code point inside ``PropertyRanges[rangeFirst ..< rangeLast]`` of
      ## ``unicode_props_data``: a block or a binary property
    upScript ## ``unicodeScript(r)`` equals ``scriptId``

  UniAsciiRestrict* = enum
    ## Which flag downgrades a property to its ASCII-only POSIX equivalent
    ## (``restrictCls``).  ``rfAsciiPosix`` implies all of them.
    uarNone
    uarWord ## (?W) or (?P)
    uarDigit ## (?D) or (?P)
    uarSpace ## (?S) or (?P)
    uarPosix ## (?P) only

  UniProp* = object
    ## A ``\p{...}`` property resolved to a flag-independent matcher plus an
    ## optional ASCII restriction.  ``catBits``, ``typeBits`` and ``scriptId``
    ## hold ``unicodedb`` values as plain integers to keep it out of this module.
    kind*: UniPropKind
    catBits*: int32
    typeBits*: int32 ## OR, not AND: matches a rune having *any* of these bits.
    posixCls*: PosixClassName
    rangeFirst*, rangeLast*: int32
    scriptId*: int32
    restrict*: UniAsciiRestrict
    restrictCls*: PosixClassName

  CcAtomKind* = enum
    ccLiteral ## single code point
    ccRange ## a-z
    ccPosix ## [:alpha:]
    ccNegPosix ## [:^alpha:]
    ccCharType ## \w, \d, \s inside class
    ccUnicodeProp ## \p{Print}
    ccNegUnicodeProp ## \P{Print}
    ccNestedClass ## [...] inside [...]
    ccIntersection ## && inside [...]

  CcAtom* = object
    case kind*: CcAtomKind
    of ccLiteral:
      rune*: Rune
      meta*: bool ## A ``\M`` read as M, as ``Node.escapedMeta``.
    of ccRange:
      rangeFrom*, rangeTo*: Rune
      fromMeta*, toMeta*: bool ## Either end a ``\M``, as ``meta``.
    of ccPosix, ccNegPosix:
      posixClass*: PosixClassName
    of ccCharType:
      charType*: CharTypeKind
    of ccUnicodeProp, ccNegUnicodeProp:
      prop*: UniProp ## ``\p{...}`` name resolved at compile time
    of ccNestedClass:
      nestedAtoms*: seq[CcAtom]
      nestedNegated*: bool
    of ccIntersection:
      interLeft*: seq[CcAtom]
      interLeftNeg*: bool
      interRight*: seq[CcAtom]
      interRightNeg*: bool

  LenBounds* = object
    ## How much subject one AST node can consume, in bytes.  Both answers come
    ## from one walk of [lengthBounds] so they cannot disagree about the same
    ## facts — a case fold spanning two pattern characters, above all.
    maxLen*: int ## Upper bound on the bytes consumed; -1 when unbounded or unknown.
    fixedLen*: int
      ## The single length every match consumes; -1 when it varies.  Also -1
      ## for ``(?~)`` and the other empty absent functions, which consume
      ## nothing: Oniguruma counts them as variable-length, and a look-behind
      ## body holding one runs under a window for that.  See ``nkAbsent`` in
      ## [lengthBounds].

  LookAlt* = object
    ## One branch of a look-behind body that is an alternation, as
    ## ``lookAlts`` holds it.
    bounds*: LenBounds
      ## [lengthBounds] of the branch, filled in by
      ## ``annotateLookaroundBounds``.
    unclipped*: bool
      ## As ``lookUnclipped``, for the branch the matcher runs on its own: a
      ## branch of a divided look-behind (``lookDivided``) or of a negative
      ## one.  Set by ``tuneLookBehinds``, which sizes ``lookAlts`` for it.
    chars*: int32 ## As ``lookChars``, for the branch: read only when ``unclipped``.
    tail*: string
      ## Look-behinds only: the bytes every match of the branch ends with,
      ## or empty.  A branch has to end where the look-behind stands, so
      ## where the subject does not end with these, no start can match it
      ## and the matcher passes it over.  Filled in by
      ## ``annotateLookaroundBounds`` ([lookBehindTail]); read only where
      ## ``lookBoundsFlags`` are the flags in force, as ``bounds`` is.

  NodeKind* = enum
    ## **Internal API.** Exposed only so this repository's tests can inspect
    ## parsed trees; node kinds may change at any time without notice.
    nkLiteral ## single rune, written plain or escaped as itself: a, \.
    nkEscapedLiteral ## a rune written as a code: \n, \t, \x{HHHH}, etc.
    nkConcat ## sequence of nodes
    nkAlternation ## a|b
    nkCapture ## (...) capturing group
    nkNamedCapture ## (?<name>...)
    nkGroup ## (?:...) non-capturing
    nkFlagGroup ## (?imx:...) or isolated (?imx)
    nkQuantifier ## *, +, ?, {n,m}
    nkCharClass ## [...]
    nkAnchor ## ^, $, \b, \A, \G, etc.
    nkCharType ## \w, \d, \s, .
    nkBackreference ## \1-\9
    nkNamedBackref ## \k<name>
    nkLookaround ## (?=), (?!), (?<=), (?<!)
    nkAtomicGroup ## (?>...)
    nkConditional ## (?(cond)yes|no)
    nkSubexpCall ## \g<name>, \g<n>, \g'name', \g'0'
    nkAbsent ## (?~...) absent operator
    nkCalloutMax ## (*MAX{n}) - limit branch repetitions
    nkCalloutCount ## (*COUNT[tag]{var}) - count branch executions
    nkCalloutCmp ## (*CMP{var1,op,var2}) - compare counters
    nkString ## optimized run of consecutive literals

  ConditionalKind* = enum
    ckBackref ## (?(n)...) - numeric backref condition
    ckNamedRef ## (?(<name>)...) or (?('name')...) - named ref condition
    ckAlwaysFalse ## (?(*FAIL)...)
    ckAlwaysTrue ## (?()...) empty condition, (?({...})...) code condition
    ckRegexCond
      ## (?(regex)...) - bare name that's not a capture group, a look-around,
      ## or a callout other than (*FAIL)

  NameRefs* = distinct int32
    ## **Internal API.** Offset into ``Regex``'s name-reference table of the
    ## capture groups one ``\k<name>``, ``\g<name>`` or ``(?(<name>)...)``
    ## resolves to, in declaration order.  A run and not an index, because a
    ## name may be declared twice.
    ##
    ## The slot at the offset holds the run's length and the indices follow,
    ## so a reference costs one ``int32`` on the node -- ``nkConditional`` has
    ## no room for two.  Read it with [nameRefsOf]; ``NoNameRefs`` is the
    ## reserved empty run.  Filled in by [resolveNameRefs].
    ##
    ## ``distinct``, and so is [NodeId]: the two index different tables at the
    ## same width, so a plain alias would let one be read as the other.

  NodeId* = distinct int32
    ## **Internal API.** Index of a node in ``Regex``'s node table, as handed
    ## out by [numberNodes].  What the matcher's frame and backtrack stacks
    ## hold instead of a ``Node``: a plain integer needs no cursor, no write
    ## barrier and no destructor, whatever the memory management.
    ## ``NoNodeId`` is the table's reserved slot, so a default-initialised
    ## field reads back as "no node".
    ##
    ## ``distinct`` for the reason [NameRefs] gives.

  SeqRunElem* = object
    ## **Internal API.** One element of a sequence-of-leaf-runs body; see
    ## ``Node.quantSeqOk`` and [seqRunShape].  ``elem`` is as written (the
    ## quantifier, or the leaf itself); ``leaf`` is the leaf under it.
    elem*: NodeId
    leaf*: NodeId
    emin*: int32
    emax*: int32 ## -1 = unbounded
    eposs*: bool ## possessive: take the run, never give a byte back

  Node* {.acyclic.} = ref object
    ## **Internal API.** Fields are exported only so `compiler` and `engine`
    ## can walk the tree. The shape may change without notice, and mutating
    ## a Node on a compiled `Regex` corrupts the matcher state.
    ##
    ## ``{.acyclic.}``: trees are built strictly top-down and never spliced
    ## into themselves; ``nkSubexpCall`` resolves by index/name at match time.
    id*: NodeId
      ## This node's slot in the ``Regex``'s node table, or ``NoNodeId`` until
      ## [numberNodes] runs.  Lives before the discriminant, in padding the
      ## variant spends anyway; the size check under the type holds it there.
    case kind*: NodeKind
    of nkLiteral:
      rune*: Rune
      literalBehind*: bool ## See ``runBehind``.
      literalCut*: bool
        ## Where Oniguruma starts a string node of its own: the first
        ## character [flattenLiteralGroups] splices out of a ``(?:...)``, and
        ## the one after such a group.  ``mergeLiterals`` reads it into
        ## ``runParted``.
    of nkEscapedLiteral:
      escapedRune*: Rune
      escapedBehind*: bool ## See ``runBehind``.
      escapedMeta*: bool
        ## The ``\M`` of Oniguruma's ``\M-x``, which reni reads as the
        ## letter M: no literal to ``rfSmartCase``.
    of nkConcat:
      children*: seq[Node]
      concatAnswer*: bool
        ## Raised by ``markConcatAnswer`` on a whole pattern the matcher
        ## answers item by item without the machine: anchors, leaf
        ## look-aheads, single-way leaves and greedy, possessive or lazy
        ## repeats of them, a leaf or repeat possibly inside groups and one
        ## capture (``concatWrapped``).  At most one repeat leaves a choice, greedy or
        ## lazy, and only single-way leaves, anchors (not ``\B`` or ``\<``),
        ## possessive repeats and a greedy repeat that ends the pattern
        ## (``.*=.*``) come after it; ``concatAnswer`` gives back or takes
        ## one more itself, never handing over to the machine.  Derived
        ## under ``Regex.flags``, which every attempt starts from.
      concatWrapped*: bool
        ## Raised with ``concatAnswer`` when an item sits inside groups or a
        ## capture (``leafgate.concatItem``): the matcher then runs the form
        ## that steps through them and writes spans; the other form reads no
        ## wrapper at all.
    of nkAlternation:
      alternatives*: seq[Node]
      altFirst*: seq[FirstCharInfo]
        ## Per-alternative first-byte hint, filled in by the compiler, so the
        ## matcher can pass over a branch whose first byte is not the one in
        ## front of it.  Computed as if ``(?i)`` were on: ``rfIgnoreCase`` is
        ## the only flag the analysis reads, and switching it on only ever
        ## widens a hint or gives up, so the entry stays a superset whatever
        ## flags are live at match time.  Empty means "no hints" and every
        ## alternative is tried.
      altMask*: AltMask
        ## Set beside ``altFirst`` when the alternation has
        ## [AltMaskMinBranches] branches or more and no ``altTrie``: the same
        ## hints, one bit per branch per byte, so the next admitted branch is
        ## a mask and a count of trailing zeros rather than a test of every
        ## hint between.  Dropped, with the hints, where neither its rows nor
        ## its second-byte rows tell a branch from another.
      altTrie*: AltTrie
        ## Set when every branch is a plain literal and the pattern never
        ## switches ``rfIgnoreCase`` on partway through: the matcher then
        ## walks the trie instead of trying the branches, and ``altFirst``
        ## goes unread. ``nil`` is the ordinary hinted path.
    of nkCapture:
      captureIndex*: int
      captureBody*: Node
      captureBodyKeepsFlags*: bool
        ## ``groupBodyKeepsFlags`` for a capturing group: the matcher skips
        ## only the ``chUndoFlags`` push, since the frame carries the span.
      captureCalled*: bool
        ## A call can run this group (Oniguruma's ``ND_ST_CALLED``), so where
        ## it is written it runs as a call too: one more nest level open while
        ## its body runs.  Set by ``markCalledGroups``.
      capturePos*: int32 ## See ``lookPos``.
    of nkNamedCapture:
      captureName*: string
      namedCaptureIndex*: int
      namedCaptureBody*: Node
      namedCaptureBodyKeepsFlags*: bool
        ## ``captureBodyKeepsFlags`` for the named spelling.
      namedCaptureCalled*: bool ## ``captureCalled`` for the named spelling.
      namedCapturePos*: int32 ## See ``lookPos``.
    of nkGroup:
      groupBody*: Node
      groupBodyKeepsFlags*: bool
        ## Raised by ``markGroupBodyKeepsFlags``: nothing in ``groupBody`` can
        ## write ``ctx.flags``, so the matcher steps straight into it instead
        ## of saving them, pushing a ``ckGroup`` frame and restoring them on
        ## the way out.  The default ``false`` is the safe value.
      groupFromCapture*: bool
        ## An unnamed capture ``demoteUnnamedCaptures`` turned into a group.
        ## Oniguruma's parser never splices it into the list around it, as it
        ## does a ``(?:...)`` holding a list ([walkList]).
    of nkFlagGroup:
      flagsOn*: RegexFlags
      flagsOff*: RegexFlags
      flagBody*: Node ## nil for isolated (?imx) form
      graphemeMode*: GraphemeMode ## (?y{g}) or (?y{w})
    of nkQuantifier:
      quantMin*: int
      quantMax*: int ## -1 = unbounded
      quantKind*: QuantKind
      quantCopies*: int8
        ## Set by ``markQuantBodyPure`` ([copiesOf]): the leading
        ## iterations Oniguruma compiles as copies of the body, with no
        ## empty check.  This is Oniguruma's count; the matcher reads
        ## ``Regex.repeatCopies`` instead, the copies whose empty match has
        ## to go on (``checkedCopies``), and stops the repeat on an empty
        ## iteration past them.  0, the default, checks every iteration.  In
        ## ``quantKind``'s padding.
      quantBody*: Node
      quantBodyPure*: bool
        ## Raised by ``markQuantBodyPure``: true when ``quantBody`` provably
        ## writes none of the state a rollback snapshot restores (captures,
        ## ``\K``, flags/grapheme mode, ``subjectEnd``), so a possessive
        ## quantifier needs no per-iteration capture snapshot.  The default
        ## ``false`` is the safe value, so a node the pass never visits
        ## degrades to "always snapshot", never to "never".
      quantSeqOk*: bool
        ## Raised by ``buildSeqRuns``: the body is a sequence of leaf runs
        ## that an ASCII byte set decides, so the matcher scans the whole
        ## repeat as one choice.  Derived under ``Regex.flags``; a reader
        ## checks those flags have not moved, as for a [LeafGate].
      quantFollowByte*: int16 = -1
        ## Set by ``annotateContinuations``: the ASCII byte the continuation
        ## must have where a give-back hands it the position; or, from
        ## ``FollowSetBase`` up, ``FollowSetBase`` plus the index of a
        ## [FollowSet] in ``Regex.followSets`` the byte there must be in; or
        ## -1 where neither is stated: the continuation's first characters
        ## are not known (folding, a literal past ASCII, ...), they take in
        ## 128 or more ASCII bytes, or the pattern names ``MaxFollowSets``
        ## sets already.  A greedy repeat over a
        ## one-way leaf then retreats straight to the positions that byte or
        ## set admits -- see ``retreatToFollowByte``.
        ##
        ## -1 is both the safe value and the declared default, so a node no
        ## pass visits keeps every give-back.  Build an ``nkQuantifier`` with
        ## an object constructor, which honours that default; ``new(Node)``
        ## would zero it into a node claiming byte 0.
      quantNextLeaf*: Node
        ## Lazy repeats only: leaf the continuation must match where the repeat
        ## stops, or nil. Set by ``annotateContinuations``; borrowed, not a
        ## child, so ``childNodes`` skips it.
    of nkCharClass:
      # The widest branch in the variant, so its layout alone decides
      # ``sizeof(Node[])`` -- see the check under the type.  Keep the bools
      # together at the end: split up by the seq and the set, each one takes a
      # padding slot of its own and the node grows past 64 bytes.
      atoms*: seq[CcAtom]
      asciiSet*: set[uint8]
        ## The ASCII bytes the class's atoms match, *before* negation — what
        ## ``classHasByte`` answers below 0x80, with ``negated`` left to the
        ## caller in the same way.  Nothing above 0x7F is ever set, so it says
        ## nothing about a range written across the ASCII boundary:
        ## ``[a-\u00FF]`` accepts a stray ``0xFF`` that is not in here.  Filled
        ## in by the compiler when ``asciiSetOk``; the matcher then answers
        ## ASCII input with one bit test instead of walking the atoms.  Every
        ## reader must ask [classBitmapAnswers] first, which is where the
        ## ``b < 0x80`` gate lives.
      negated*: bool
      bracketClass*: bool ## true when from [...] syntax (enables case-fold matching)
      solePropOk*: bool
        ## ``atoms`` is one ``\p{...}`` or ``\P{...}`` written outside ``[...]``,
        ## not negated: nothing to walk, nothing to fold, so the matcher asks
        ## [matchUnicodeProp] directly.  Filled in by the compiler; the default
        ## ``false`` is the general path.
      asciiSetOk*: bool
        ## ``asciiSet`` is exact.  Only true for classes whose atoms all read
        ## the same below U+0080 whatever the ASCII-restriction flags say --
        ## which [exactAsciiClassSet] establishes by asking the atoms, so a
        ## ``\p{...}``, a nested class and an intersection are all in reach;
        ## under (?i) the matcher still falls back to the atoms.
    of nkAnchor:
      anchor*: AnchorKind
      anchorPos*: int32 ## See ``lookPos``.
    of nkCharType:
      charType*: CharTypeKind
    of nkBackreference:
      backrefIndex*: int
      backrefLevel*: int ## recursion-level offset for \k<n+level> (0 = normal)
      backrefLeveled*: bool
        ## Written with a level, ``+0`` too: inside its open group it reads the
        ## span the group last closed (``BACKREF_WITH_LEVEL``), where a plain
        ## reference reads unset (``Regex.opensUnset``).  Oniguruma takes the
        ## span closed at the reference's own call depth, reni the last at any
        ## depth: ``(?<n>a|b\g<n>\k<n+0>)`` on "bbaa" matches 2..3 there and
        ## 1..4 here.
    of nkNamedBackref:
      backrefName*: string
      namedBackrefLevel*: int ## recursion-level offset for \k<name+level> (0 = normal)
      namedBackrefLeveled*: bool ## As ``backrefLeveled``.
      backrefRefs*: NameRefs ## groups ``backrefName`` resolves to
      backrefScope*: int32
        ## How many named groups the parser had opened when it read the
        ## reference; see [namedGroupsRead].
    of nkLookaround:
      lookKind*: LookaroundKind
      lookUnclipped*: bool
        ## Look-behind only, set by ``tuneLookBehinds``: the body runs once,
        ## from ``lookChars`` characters back and with no window, although
        ## [lengthBounds] gives it no fixed width.  Oniguruma decides the
        ## window on a length in characters, which a body holding a
        ## backreference or a call shows apart from the length in bytes
        ## (``charsBackStart`` in ``engine``), so only such a body is marked.
        ## A branch the matcher runs on its own is marked in ``lookAlts``
        ## instead.
      lookChars*: uint16
        ## The body's length in characters, when ``lookUnclipped``: at most
        ## Oniguruma's 65,535, past which ``tuneLookBehinds`` rejects a
        ## look-behind.  This and ``lookUnclipped`` sit in the padding before
        ## ``lookPos``.
      lookPos*: int32
        ## The byte offset in the pattern where this look-around starts, which
        ## the error ``validateLookbehinds`` raises gives as its position.
        ## ``anchorPos``, ``capturePos``, ``namedCapturePos``, ``callPos`` and
        ## ``absentPos`` hold the same on the other kinds that check rejects,
        ## and [patternPos] reads and writes whichever one a node has.
        ## ``parseAtom`` sets it (``parseConditional`` for a look-around
        ## condition).  ``demoteUnnamedCaptures``, the one pass before the check
        ## that builds these nodes anew, copies them; nothing reads them after
        ## it.  0 means not recorded, and the error then gives no position: a
        ## node the check rejects is inside a look-behind, so it never starts
        ## at 0.  An offset that does not fit is not recorded either.
      lookBody*: Node
      lookBounds*: LenBounds
        ## [lengthBounds] of ``lookBody`` (and of each alternative, in
        ## ``lookAlts``), so a lookbehind need not rewalk the body's tree
        ## at every position.  Filled in by ``annotateLookaroundBounds`` under
        ## the flags written around it, which are the ones it runs under,
        ## through a call too (``boundsUsable`` in ``engine``).
      lookAlts*: seq[LookAlt]
        ## [lengthBounds] of each alternative when ``lookBody`` is an
        ## alternation, empty otherwise. Cached because ``altWindow`` runs per
        ## attempt.
      lookBoundsFlags*: RegexFlags
      lookBoundsValid*: bool
      lookBodyPure*: bool
        ## ``quantBodyPure``'s rule applied to ``lookBody``.  An impure body
        ## has to leave a rollback behind for the captures a positive
        ## lookaround keeps -- see ``keepLookCaptures``.
      lookDivided*: bool
        ## Positive look-behind only, set by ``tuneLookBehinds``: Oniguruma
        ## reads its body's alternation as one look-behind per branch, so a
        ## matched branch is retried once the continuation fails.  Any other
        ## look-behind commits to its first match.
      lookFail*: bool
        ## Set by the parser on the ``(?!)`` it reads ``(*FAIL)`` as.  In
        ## Oniguruma ``(*FAIL)`` is a node of its own and not a look-ahead, so a
        ## look-behind may hold it where it may not hold a ``(?!)`` the pattern
        ## wrote (``validateLookbehinds``).  Nothing reads it after that check,
        ## so only ``demoteUnnamedCaptures``, the one pass before it that builds
        ## a look-around anew, copies it; ``mergeLiterals`` drops it.
    of nkAtomicGroup:
      atomicBody*: Node
    of nkConditional:
      condKind*: ConditionalKind
      condBodyPure*: bool
        ## Same rule, covering ``condBody`` alone -- see ``condHolds``.  Kept
        ## next to ``condKind`` so the two small fields share one padding slot;
        ## on its own the node grows past 64 bytes.
      condRefs*: NameRefs
        ## Groups ``condRefName`` resolves to; here, in the rest of that same
        ## padding slot, since this branch is the one on the 64-byte line.
      condRefIndex*: int32 ## capture index for ckBackref
      condScope*: int32
        ## ``backrefScope`` for ckNamedRef.  Both 32 bits wide, so the two
        ## share the word ``condRefIndex`` had alone.
      condRefName*: string
        ## Capture name for ckNamedRef.  On a ckRegexCond, the condition's
        ## text when it may still be a group's name (no ``)`` of its own),
        ## which ``resolveBareNameConditions`` reads; anything else, "".

      condYes*: Node ## yes branch
      condNo*: Node ## no branch (nil if absent)
      condBody*: Node ## regex body for ckRegexCond
    of nkSubexpCall:
      callIndex*: int ## capture group index to call (-1 for named)
      callName*: string ## capture group name (empty for numeric)
      callRefs*: NameRefs ## groups ``callName`` resolves to
      callPos*: int32 ## See ``lookPos``.
    of nkAbsent:
      absentKind*: AbsentKind
      absentEmpty*: bool
        ## [isEmptyAbsentFunc]'s answer, filled in by [markAbsents]
        ## on the compiled tree so the matcher need not walk the pattern each
        ## time it enters the function.  False on a node the pass never
        ## reached, which only costs the scan the flag lets the matcher skip.
      absentLoopsOnExpr*: bool
        ## ``(?~|X|E)`` whose E is a greedy repeat of one character
        ## (``oneCharRepeat``), which Oniguruma makes the loop around X
        ## (``make_absent_tree_for_simple_one_char_repeat``): E's bounds,
        ## ``absentLoopLo`` and ``absentLoopHi``, then bound how often X runs.
        ## Set by the parser, which reads E as Oniguruma's does, before
        ## unnamed groups are demoted.
      absentPos*: int32 ## See ``lookPos``.
      absentLoopLo*, absentLoopHi*: int32
        ## E's bounds when ``absentLoopsOnExpr``, ``absentLoopHi`` -1 for no
        ## upper bound.  Recorded with the flag, so no pass after the parser
        ## reads them off E, which demotion and literal merging reshape.
      absentBody*: Node ## absent pattern (nil for abClear)
      absentExpr*: Node ## expression to match (for abExpression only)
      absentLoopLeaf*: Node
        ## The character E repeats when ``absentLoopsOnExpr``, found on the
        ## compiled tree by [markAbsents], else nil.  Borrowed, not a child,
        ## so ``childNodes`` skips it.
    of nkCalloutMax:
      maxCount*: int ## max repetition count
      maxTag*: string ## tag name (empty for default)
    of nkCalloutCount:
      countTag*: string ## counter tag (e.g., "AB")
      countVar*: string ## variable name (e.g., "X")
    of nkCalloutCmp:
      cmpLeft*: string ## left variable tag
      cmpOp*: string ## comparison operator (<, >, ==, !=, <=, >=)
      cmpRight*: string ## right variable tag
    of nkString:
      runes*: seq[Rune] ## consecutive literal runes
      bytes*: string
        ## ``runes`` encoded as UTF-8, for the case-sensitive compare. Built
        ## only by ``newStringNode``, which keeps it in step with ``runes``.
      foldedBytes*: string
        ## ``bytes`` under ``asciiFoldByte``, for the ignore-case compare of an
        ## ASCII run. Built alongside ``bytes`` so the compare loop tests a
        ## folded subject byte against a constant.
      runBehind*: bool
        ## Inside a look-behind, where Oniguruma unravels a ``(?i)`` string
        ## one character for one (``unravel_cf_look_behind_add``) and no
        ## multi-character fold window applies (``fold_unravel``).  Set by
        ## ``markFoldedRuns`` on the final tree; a node built after it
        ## reads ``false``.  In the padding after ``foldedBytes``, so the
        ## node stays 64 bytes.
      runUneven*: bool
        ## Outside a look-behind and ``foldsUnevenly(runes)``: some window or
        ## fold source Oniguruma unravels into a choice of plain strings
        ## (``fold_unravel``).  Without one every character is a class of
        ## its case variants, the plain loop's reading.  Set with
        ## ``runBehind``; also in the padding.
      runParted*: bool
        ## Merged from characters Oniguruma keeps in more than one string node
        ## (``literalCut``, escaped characters): ``f(?:o)``, ``(?:f)o``,
        ## ``f\x6f``.  Its optimizer reads those as a list, not one string,
        ## when it picks and merges exact strings ([hasLiteralPrefix]).
        ## Also in the padding.
      runFromRepeat*: bool
        ## Written out from a repeat (``expandStringRepeat``): ``o{2}``.
        ## Oniguruma joins neighbouring string nodes before it writes repeats
        ## out, so this one never joins the strings beside it ([joins]).
      runCopyLen*: uint8
        ## Written out from a repeat of a ``runParted`` string, a list in
        ## Oniguruma, which writes out a repeat of one string node only
        ## (``(?:e\x20){2}``): the bytes of one copy, so that
        ## [hasLiteralPrefix] reads the repeat Oniguruma keeps while the
        ## matcher and the search hints read the whole string.  0 otherwise.
        ## In the padding after the flags above.

  AltMask* = ref object
    ## ``altFirst`` turned around: row ``b`` holds bit ``i`` when alternative
    ## ``i`` may start on byte ``b`` ([altBranchPossible]); row 256 is the
    ## subject's end, where only a branch with no byte hint may start.  Each
    ## row is ``words`` words, row-major in ``bits``.
    words*: int
    bits*: seq[uint64]
    second*: seq[uint64]
      ## Rows for the byte after the first, laid out as ``bits`` (256 rows,
      ## no end row): bit ``i`` when alternative ``i``'s matches whose first
      ## byte is ASCII may have this byte next.  Read only after an ASCII
      ## byte with a byte left after it.  Empty where it would pass over no
      ## branch.

  AltTrieEdge* = object
    ## One labelled step of an [AltTrie]. The edges leaving a state are
    ## contiguous and ascending in ``label``, so a walk gives up as soon as it
    ## passes the byte it is after.
    label*: uint8
    next*: int32 ## state the edge leads to

  AltTrieState* = object
    ## One [AltTrie] state: where its edges and its terminals live in the
    ## trie's flat arrays, and how many subject bytes reaching it consumed.
    edgeOff*, edgeLen*: int32
    termOff*, termLen*: int32
      ## Run in ``AltTrie.terms`` of the alternatives that end here, ascending.
      ## A run and not a single index because two branches may spell the same
      ## string, and the second is still a branch the matcher must offer.
    depth*: int32 ## bytes from the root, i.e. what a terminal here consumed
    rowOff*: int32
      ## Start of this state's 256-entry row in ``AltTrie.rows``, or -1 when
      ## it has none and the step reads ``edges``. Rows go to the widest and
      ## shallowest states, and only as many as the trie's size pays for (see
      ## ``AltTrieRowMinEdges``, ``AltTrieStatesPerRow``, ``AltTrieMaxRows``).

  AltTrie* = ref object
    ## Byte trie over an alternation whose every branch is a plain literal.
    ## One walk answers what a first-byte hint per branch answers one branch
    ## at a time, and more: a terminal names the branch *and* the offset past
    ## it, so the matcher never re-compares the bytes the walk read.
    ##
    ## Only sound while ``rfIgnoreCase`` is off -- the edges are the literal's
    ## own bytes, and a fold is neither a byte nor, for the multi-character
    ## ones, a fixed number of them. Every reader tests the flag first, and
    ## the compiler refuses to build one for a pattern that can switch the
    ## flag on partway through (see ``altTriesUsable``).
    states*: seq[AltTrieState] ## state 0 is the root
    edges*: seq[AltTrieEdge]
    terms*: seq[int32]
    firstBytes*: set[uint8]
      ## Bytes the root has an edge for. Most positions the alternation is
      ## reached from start no branch at all, so the common answer is one set
      ## test rather than an edge scan.
    rows*: seq[int32]
      ## Transition rows, 256 entries each: ``rows[st.rowOff + b]`` is the
      ## state byte ``b`` leads to from ``st``, or -1 when it leads nowhere.
      ## The state itself and not an edge index, so a step reads one array.

  FirstCharKind* = enum
    fcNone ## no optimization possible
    fcByte ## pattern must start with this exact byte (ASCII, case-sensitive)
    fcByteSet ## pattern must start with one of these bytes
    fcAnchorStart ## pattern is anchored with \A — only try pos 0
    fcLineStart ## pattern starts with ^ — only try line beginnings

  FirstCharInfo* = object
    case kind*: FirstCharKind
    of fcByte:
      byte*: uint8
    of fcByteSet:
      bytes*: set[uint8]
      pair*: array[2, uint8]
        ## The two members when ``pairOk``: a set that small is scanned with
        ## ``memchr`` ([findEither]).  The order matters to its cost: ``re``
        ## puts the likelier byte first (``compiler.orderPair``).
      pairOk*: bool ## Whether ``bytes`` has exactly two members.
      classLeads*: bool
        ## Whether ``bytes`` holds a class's lead bytes past ASCII, which
        ## [classLeadBytes] narrows to its members' leads.  The compiler
        ## weighs such a set as one with every lead byte ([weighedLeads]).
    of fcNone, fcAnchorStart, fcLineStart:
      discard

when sizeof(pointer) == 8 and not defined(nimdoc):
  # One AST node, one cache line.  The matcher walks these, so the size is not
  # free -- and it is easy to grow by accident, since a variant is as wide as
  # its widest branch and a field landing between a seq and a set can cost a
  # padding slot rather than its own size.  Pinning it means growing the node
  # has to be a decision someone makes, not a side effect they never see.
  #
  # The number is the 64-bit layout; other word sizes are not pinned rather
  # than pinned wrongly.  If a new field genuinely needs the room, measure the
  # cost and move this line -- do not delete it.
  #
  # ``nimdoc`` is excluded because doc generation never reaches the backend,
  # and Nim 2.0.x's compile-time layout for this variant disagrees with the
  # one it emits (56 vs 64); the check belongs to the build that lays the
  # node out for real.
  #
  # The number is also the memory management's: a traced-GC ``seq`` and
  # ``string`` are one pointer each where ``arc``/``orc`` spend a pointer and
  # a length, so the node lays out one word narrower under ``--mm:refc``.
  # Both are pinned, so neither build can grow it unnoticed.
  #
  # ``id`` is free either way -- it fits in the padding the discriminant's
  # alignment already leaves -- which is what these unchanged numbers record.
  const expectedNodeSize = when defined(gcDestructors): 64 else: 56
  static:
    doAssert sizeof(typeof(default(Node)[])) == expectedNodeSize,
      "Node grew to " & $sizeof(typeof(default(Node)[])) & " bytes, expected " &
        $expectedNodeSize & "; see the note here"

# ``reni.nim`` re-exports ``==`` and ``$`` from this module by name, and a
# name carries all of its overloads. An operator declared here for an internal
# type therefore lands in the package's public symbol set; it stays unusable
# from outside only for as long as ``reni.nim`` does not re-export the type it
# takes -- [NameRefs] and [NodeId] are exported here, as their accessors need,
# but not from there. Declare one for a re-exported type only when it is meant
# to be part of that API.

proc `==`*(a, b: NameRefs): bool {.borrow.}
  ## **Internal API.** Two offsets naming the same run.  Only equality is
  ## borrowed: the arithmetic that walks a run belongs to [nameRefsOf].

proc `==`*(a, b: NodeId): bool {.borrow.}
  ## **Internal API.** Two ids naming the same node.  Only equality is
  ## borrowed, so an id cannot be added to or ordered against anything by
  ## accident; indexing the table is [nodes]'s job.

const NoNameRefs* = NameRefs(0)
  ## **Internal API.** The name-reference table's reserved empty run, so a
  ## [NameRefs] field nobody wrote names no group rather than the first one's.

const EveryNamedGroup* = high(int32)
  ## **Internal API.** A scope ([namedGroupsRead]) that every named group is
  ## inside: for ``\g<name>``, and for a bare ``(?(name)...)``.  Oniguruma
  ## reads the bare spelling as a condition on the pattern ``name``; reni
  ## reads it as PCRE2 does, as a test of every group so named.

const FollowSetBase* = 256
  ## **Internal API.** The least ``Node.quantFollowByte`` that names a
  ## [FollowSet] rather than a byte: past every byte, so a test for "some
  ## follow" stays ``>= 0``.

const NoNodeId* = NodeId(0)
  ## **Internal API.** The node table's reserved slot 0, which holds ``nil``.
  ## Real nodes are numbered from 1, so an unwritten [NodeId] reads as "no
  ## node" rather than as the root, and an optional node needs no flag.

proc patternPos*(node: Node): int32 =
  ## **Internal API.** Where ``node`` starts in the pattern, on the kinds
  ## ``validateLookbehinds`` can reject (see ``lookPos``).  0 when the offset
  ## was not recorded, and on every other kind.
  case node.kind
  of nkAnchor: node.anchorPos
  of nkLookaround: node.lookPos
  of nkCapture: node.capturePos
  of nkNamedCapture: node.namedCapturePos
  of nkSubexpCall: node.callPos
  of nkAbsent: node.absentPos
  else: 0

proc `patternPos=`*(node: Node, pos: int32) =
  ## **Internal API.** Record where ``node`` starts in the pattern, on the
  ## kinds [patternPos] reads; on every other kind, do nothing.
  case node.kind
  of nkAnchor:
    node.anchorPos = pos
  of nkLookaround:
    node.lookPos = pos
  of nkCapture:
    node.capturePos = pos
  of nkNamedCapture:
    node.namedCapturePos = pos
  of nkSubexpCall:
    node.callPos = pos
  of nkAbsent:
    node.absentPos = pos
  else:
    discard

const
  acWord* = 0x0001'u16
  acDigit* = 0x0002'u16
  acSpace* = 0x0004'u16
  acAlpha* = 0x0008'u16
  acLower* = 0x0010'u16
  acUpper* = 0x0020'u16
  acPunct* = 0x0040'u16
  acCntrl* = 0x0080'u16
  acXdigit* = 0x0100'u16
  acBlank* = 0x0200'u16
  acGraph* = 0x0400'u16
  acPrint* = 0x0800'u16
  acAlnum* = 0x1000'u16

proc buildAsciiClassTable(): array[128, uint16] =
  ## Membership bits per ASCII code point: below U+0080 the Unicode and
  ## ASCII-only readings of every class agree, so one table answers both.
  for c in 0 .. 127:
    var f = 0'u16
    if c >= ord('a') and c <= ord('z'):
      f = f or acLower or acAlpha
    if c >= ord('A') and c <= ord('Z'):
      f = f or acUpper or acAlpha
    if c >= ord('0') and c <= ord('9'):
      f = f or acDigit
    if (c >= ord('0') and c <= ord('9')) or (c >= ord('a') and c <= ord('f')) or
        (c >= ord('A') and c <= ord('F')):
      f = f or acXdigit
    if (f and (acAlpha or acDigit)) != 0:
      f = f or acAlnum
    if (f and acAlnum) != 0 or c == ord('_'):
      f = f or acWord
    if c == 0x20 or (c >= 0x09 and c <= 0x0D):
      f = f or acSpace
    if c == 0x20 or c == 0x09:
      f = f or acBlank
    if c < 0x20 or c == 0x7F:
      f = f or acCntrl
    if c > 0x20 and c < 0x7F:
      f = f or acGraph
    if c >= 0x20 and c < 0x7F:
      f = f or acPrint
    if (f and acGraph) != 0 and (f and acAlnum) == 0:
      f = f or acPunct
    result[c] = f

const AsciiClassTable* = buildAsciiClassTable()

proc asciiBytes(bits: uint16, present: bool): set[uint8] =
  ## The ASCII bytes whose class bits do (or do not) intersect ``bits``.
  for c in 0 .. 127:
    if ((AsciiClassTable[c] and bits) != 0) == present:
      result.incl(uint8(c))

const
  AllAsciiBytes* = {0'u8 .. 127'u8}
  NonAsciiBytes* = {0x80'u8 .. 0xFF'u8}
    ## Every byte a character above U+007F can start with.  A byte that
    ## begins no well-formed sequence still stands for a character of its
    ## own (``encLen`` gives it length 1), so none of these may be skipped.
  WordAsciiBytes* = asciiBytes(acWord, true)
  NotWordAsciiBytes* = asciiBytes(acWord, false)
  DigitAsciiBytes* = asciiBytes(acDigit, true)
  NotDigitAsciiBytes* = asciiBytes(acDigit, false)
  SpaceAsciiBytes* = asciiBytes(acSpace, true)
  NotSpaceAsciiBytes* = asciiBytes(acSpace, false)
  ClassLeadBytes* = {0xC2'u8 .. 0xF4'u8}
    ## Lead bytes of a character that can match a *positive* class member.
    ## Such a member is either below U+0080, and then only a one-byte
    ## character reaches it, or above, and then only a multi-byte one does
    ## (``codeIsClassifiable``).  ``0xC0``/``0xC1`` are excluded because the
    ## most they can decode to is U+007F, and ``0xF5`` and up are one-byte
    ## characters above U+007F, which reach neither container.
  XdigitAsciiBytes* = asciiBytes(acXdigit, true)
  NotXdigitAsciiBytes* = asciiBytes(acXdigit, false)

func narrowedLeads*(bs: set[uint8]): bool {.inline.} =
  ## Whether ``bs``, a class's or a type's set, holds lead bytes narrowed to
  ## the class's members' (``classLeads``).  Every other set of a class or a
  ## type holds all of them or none.  [classFirstChar] marks its hint by it
  ## and the compiler its required sets, and the two are weighed against
  ## each other, so both must read the one rule.
  bs * ClassLeadBytes != {} and not (ClassLeadBytes <= bs)

proc buildAsciiCharTypeSets(): array[CharTypeKind, set[uint8]] =
  ## The ASCII bytes each character type matches.  No flag changes the answer
  ## below U+0080: ``isWordChar`` and its neighbours read [AsciiClassTable]
  ## before they look at their ASCII-only argument.
  ##
  ## ``ctDot`` is entered in its single-line reading, the only one that
  ## excludes anything.  ``ctNewlineSeq`` (``"\r\n"`` is two bytes for one
  ## match) and ``ctGraphemeCluster`` keep an empty set; both are handled
  ## before the fast path.
  for ct in CharTypeKind:
    result[ct] =
      case ct
      of ctWord:
        WordAsciiBytes
      of ctNotWord:
        NotWordAsciiBytes
      of ctDigit:
        DigitAsciiBytes
      of ctNotDigit:
        NotDigitAsciiBytes
      of ctSpace:
        SpaceAsciiBytes
      of ctNotSpace:
        NotSpaceAsciiBytes
      of ctDot:
        AllAsciiBytes - {0x0A'u8}
      of ctHexDigit:
        XdigitAsciiBytes
      of ctNotHexDigit:
        NotXdigitAsciiBytes
      of ctAnyChar:
        AllAsciiBytes
      of ctNotNewline:
        AllAsciiBytes - {0x0A'u8}
      of ctNewlineSeq, ctGraphemeCluster:
        {}

const AsciiCharTypeSets* = buildAsciiCharTypeSets()

## Character decoding, following Oniguruma's UTF-8 encoding module.
##
## Oniguruma reads the length of a character straight out of a table indexed
## by the lead byte and never checks that the bytes after it are continuation
## bytes.  A subject is therefore never rejected as malformed; it is simply
## cut into characters at the offsets that table dictates, and the code point
## is the naive OR of the low bits.  Everything downstream — the matcher, the
## scan loops, the first-byte hints — is defined in terms of these two procs
## so the definitions cannot drift apart.

const EncLenTable: array[256, uint8] = block:
  var t: array[256, uint8]
  for b in 0 .. 255:
    t[b] =
      if b < 0xC0:
        1'u8 # ASCII, and every byte that leads nothing
      elif b < 0xE0:
        2'u8
      elif b < 0xF0:
        3'u8
      elif b < 0xF5:
        4'u8
      else:
        1'u8 # 0xF5..0xFF lead nothing
  # 0xF4 still leads four bytes, and the naive OR below carries a continuation
  # byte of 0x90 or more past U+10FFFF; every table lookup is guarded for it.
  t

const MaxCharByteLen* = 4 ## The longest character ``encLen`` yields.

proc encLen*(b: uint8): int {.inline.} =
  ## Bytes the character starting with lead byte ``b`` occupies.  A byte that
  ## begins no well-formed sequence — a stray continuation byte, ``0xF5`` and
  ## up — is a one-byte character of its own.
  int(EncLenTable[b])

proc decodeAt*(
    s: openArray[char], p: int, code: var int32, next: var int
): bool {.inline.} =
  ## Decode the character at ``p``.  Returns false — and leaves ``code`` and
  ## ``next`` untouched — when the length the lead byte declares runs past the
  ## end of ``s``: a truncated sequence is not a character at all, and every
  ## operation that consumes one fails there.
  let n = encLen(s[p].uint8)
  if p + n > s.len:
    return false
  next = p + n
  case n
  of 1:
    code = int32(s[p].uint8)
  of 2:
    code = (int32(s[p].uint8 and 0x1F'u8) shl 6) or int32(s[p + 1].uint8 and 0x3F'u8)
  of 3:
    code =
      (int32(s[p].uint8 and 0x0F'u8) shl 12) or (
        int32(s[p + 1].uint8 and 0x3F'u8) shl 6
      ) or int32(s[p + 2].uint8 and 0x3F'u8)
  else:
    code =
      (int32(s[p].uint8 and 0x07'u8) shl 18) or
      (int32(s[p + 1].uint8 and 0x3F'u8) shl 12) or
      (int32(s[p + 2].uint8 and 0x3F'u8) shl 6) or int32(s[p + 3].uint8 and 0x3F'u8)
  true

proc utf8Encode*(code: int32, buf: var array[4, char]): int {.inline.} =
  ## Encode a pattern code point into ``buf``, returning its length.  Used to
  ## compare a literal against the subject byte for byte, the way Oniguruma
  ## does: a literal carries the bytes it was written with, so an overlong
  ## encoding of the same code point is a different string and does not match.
  if code < 0x80:
    buf[0] = char(code)
    1
  elif code < 0x800:
    buf[0] = char(0xC0 or (code shr 6))
    buf[1] = char(0x80 or (code and 0x3F))
    2
  elif code < 0x10000:
    buf[0] = char(0xE0 or (code shr 12))
    buf[1] = char(0x80 or ((code shr 6) and 0x3F))
    buf[2] = char(0x80 or (code and 0x3F))
    3
  else:
    buf[0] = char(0xF0 or (code shr 18))
    buf[1] = char(0x80 or ((code shr 12) and 0x3F))
    buf[2] = char(0x80 or ((code shr 6) and 0x3F))
    buf[3] = char(0x80 or (code and 0x3F))
    4

proc prevCharStart*(s: openArray[char], pos: int): int {.inline.} =
  ## The start of the character ending just before ``pos``.  ``pos`` must be
  ## in ``1 .. s.len``.
  ##
  ## The place the engine steps back over a character: word boundaries,
  ## lookbehind start candidates and the absent operator all go through it,
  ## so they answer the same question the same way.  It walks back over
  ## continuation bytes and then checks that the character found there
  ## really does end at ``pos``; when it does not, the byte before ``pos``
  ## is covered by nothing and stands for itself.
  ##
  ## This is Oniguruma's ``left_adjust_char_head``, and like it the result
  ## is *not* guaranteed to lie on the forward ``encLen`` chain from offset
  ## 0.  Only the one candidate the continuation-byte walk lands on is
  ## checked, so on malformed input a byte that the forward walk would have
  ## swallowed as part of an earlier character can be validated instead: in
  ## ``"\xC0\xC3\xA9"`` the forward chain runs 0 -> 2 -> 3, yet
  ## ``prevCharStart(s, 3)`` answers 1, because ``1 + encLen(0xC3) == 3``.
  ## Callers get Oniguruma's answer, not the chain predecessor; nothing here
  ## may be relied on to agree with a forward scan over invalid bytes.
  var q = pos - 1
  let lo = max(0, pos - MaxCharByteLen)
  while q > lo and (s[q].uint8 and 0xC0'u8) == 0x80'u8:
    dec q
  if q + encLen(s[q].uint8) == pos:
    q
  else:
    pos - 1

proc prevCharAt*(s: openArray[char], pos: int, start: var int): int32 {.inline.} =
  ## The code point of the character ending just before ``pos``, with its
  ## start offset left in ``start``.  ``pos`` must be in ``1 .. s.len``.
  ##
  ## The read-back companion to `prevCharStart`, and the place a backward
  ## step turns bytes into a character: the segmentation algorithms and the
  ## absent operator go through it.  Word boundaries do not: they read the
  ## character before as Oniguruma does ([onigPrevCode]).  The
  ## decoded character is accepted only when it ends exactly at ``pos``; a
  ## lead byte whose sequence would run past ``pos`` is one of the bytes
  ## `prevCharStart` reports as covered by nothing, and stands for itself.
  start = prevCharStart(s, pos)
  var code: int32
  var next: int
  if decodeAt(s, start, code, next) and next == pos:
    return code
  int32(s[start].uint8)

proc onigCodeAt*(s: openArray[char], p: int): int32 =
  ## The code point Oniguruma reads at ``p`` (utf8.c ``mbc_to_code``): the
  ## bytes the lead declares, as many as ``s`` holds, with no check on the
  ## ones after it.  So a sequence the end truncates is still a character,
  ## and ``"\xE3\x81f"`` reads as U+3066.  ``p`` must be in ``0 ..< s.len``.
  let lead = s[p].uint8
  let n = min(encLen(lead), s.len - p)
  if n <= 1:
    return int32(lead)
  result = int32(lead) and ((1'i32 shl (7 - n)) - 1)
  for i in 1 ..< n:
    result = (result shl 6) or (int32(s[p + i].uint8) and 0x3F'i32)

type PrevHead* = object
  ## A memo for [onigPrevCode]: ``at`` is a head (offset 0 or a byte that
  ## is no continuation byte) and every byte strictly between ``at`` and
  ## ``stop`` is a continuation byte, so a walk that reaches that span
  ## lands on ``at``.  Empty while ``stop <= at + 1``; whoever points the
  ## matcher at another subject empties it (``stop = 0``).  Without it a
  ## word-boundary test inside a long run of continuation bytes walks the
  ## whole run back, and a search over one is quadratic.
  at*: int
  stop*: int

const PrevHeadNearWalk = 4
  ## Steps [onigPrevCode] takes before it consults the memo: what a
  ## well-formed character needs, so valid input never touches it.

proc farPrevHead(s: openArray[char], pos: int, memo: var PrevHead): int {.noinline.} =
  ## The head [onigPrevCode] walks back to from ``pos - 1``, past the first
  ## ``PrevHeadNearWalk`` bytes, which are continuation ones.  Through the
  ## memo when the walk reaches its span; the span then grows to ``pos``.
  var h = pos - 1 - PrevHeadNearWalk
  while true:
    if h > memo.at and h < memo.stop:
      h = memo.at
      break
    if h == 0 or (s[h].uint8 and 0xC0'u8) != 0x80'u8:
      break
    dec h
  if h == memo.at:
    memo.stop = max(memo.stop, pos)
  else:
    memo = PrevHead(at: h, stop: pos)
  h

proc onigPrevCode*(s: openArray[char], pos: int, memo: var PrevHead): int32 =
  ## The code point of the character Oniguruma reads before ``pos`` for
  ## ``\b``, ``\B``, ``\<`` and ``\>``: from the first byte at or before
  ## ``pos - 1`` that is no continuation byte, however far back
  ## (``onigenc_get_prev_char_head``), read as [onigCodeAt] reads it, past
  ## ``pos`` if the lead declares more.  On well-formed input, the character
  ## ending at ``pos``.  ``pos`` must be in ``1 .. s.len``.  A walk longer
  ## than a character goes through ``memo``, which must describe ``s``.
  var h = pos - 1
  var n = 0
  while h > 0 and (s[h].uint8 and 0xC0'u8) == 0x80'u8:
    if n == PrevHeadNearWalk:
      h = farPrevHead(s, pos, memo)
      break
    dec h
    inc n
  onigCodeAt(s, h)

proc codeIsClassifiable*(code: int32, byteLen: int): bool {.inline.} =
  ## Whether a character reaches the container a class would look it up in.
  ##
  ## A compiled class keeps its members below U+0080 in a byte set and the
  ## rest in a code-point range list, and picks the container by the
  ## character's *encoded length*, not by its value.  A one-byte character is
  ## looked up in the byte set, where nothing above 0x7F is ever recorded; a
  ## longer one is looked up in the range list, which holds nothing below
  ## U+0080.  So a stray ``0x80`` byte and an overlong ``"\xC0\xB1"`` both
  ## land in a container that cannot hold them and match no class member —
  ## before negation, which still applies.
  (byteLen == 1) == (code < 0x80)

proc asciiHas*(c: int32, bits: uint16): bool {.inline.} =
  ## Range-checked table lookup.  The guard lives here rather than at the call
  ## sites so a caller that forgets it cannot read out of bounds under
  ## ``-d:danger``; hot callers already branch on ``c < 128``, so the compiler
  ## folds the duplicate test away.
  c >= 0 and c < 128 and (AsciiClassTable[c] and bits) != 0

type
  RequiredByteInfo* = object
    valid*: bool
    byte*: uint8
    regionOk*: bool
      ## Whether ``prefix`` may bound the scan by an occurrence of ``byte``.
      ## Off where the compiler cannot state ``prefix``, and where ``re``
      ## gates it: the walk read a leaf under a fold flag, the scan reads a
      ## prefix (``leadScan`` has runs), and that prefix is rarer than
      ## ``byte``; or the scan walks characters by a ``Regex.leadLit`` that
      ## holds ``byte``.  Where ``Regex.regionFold`` is set, by an occurrence of
      ## that instead (with ``valid`` too, where the match may consume
      ## ``byte`` before it: ``prefix`` is then the bytes consumable before
      ## either, since ``dist_scan`` and a candidate scan still start from
      ## ``byte``), or under its ``rlSet`` by a hit of
      ## ``Regex.regionScan``, ``prefix`` then the bytes consumable before
      ## that hit: the leading repeats', or those before the required set's
      ## leaf.
    prefix*: set[uint8]
      ## Bytes consumable before ``byte``; a superset moves the bound left,
      ## a missing byte is unsound.

  RequiredLiteralKind* = enum
    rlNone
    rlString ## ``str`` occurs.
    rlSet ## One of the bytes in ``set`` occurs.
    rlFoldString
      ## ``str`` occurs with each byte ORed with ``mask``'s: an ASCII letter
      ## under ``(?i)`` whose only one-character fold is its other case, and
      ## where no multi-character fold that holds it can be spelled around it
      ## (``fixme``'s ``f`` and ``i`` are left out, for ``ﬁ``), or a class of
      ## a letter's two cases (``[tT]``), stands for both its cases (``mask``
      ## 0x20, ``str`` its lower case).
    rlRun
      ## ``Regex.requiredRun`` holds somewhere: bytes of its sets one after
      ## another (or of one bucket's, under ``shuffle``).  Only as
      ## ``Regex.requiredLit``, never as ``lineLit``; every other field is
      ## empty.

  DistExact* = object
    ## The exact string Oniguruma's optimizer picks where it sits a bounded,
    ## nonzero distance past the match start ([onigDistExact]): every match
    ## holds ``bytes`` ``dmin`` .. ``dmax`` bytes past its start.
    bytes*: string ## The string, where not ``isMap``.
    isMap*: bool
    handoff*: bool
      ## The search may hand its rest to the engine's scan from a later
      ## place (``dist_scan.takeOver``): the pattern holds no ``\G``, which
      ## that scan would read at the place it starts from.
    map*: set[uint8] ## Where ``isMap``: one of these bytes instead.
    dmin*, dmax*: int
    at*, at2*: int
      ## Where ``bytes`` holds two or more: its least likely bytes, as
      ## ``findNeedle`` takes them (``compiler.rareBytes``).

  RequiredLiteral* = object
    ## What every match holds at or after the position its search starts
    ## from, beyond [RequiredByteInfo]'s one byte: a byte string, or failing
    ## that a set of bytes one of which occurs.  Oniguruma's ``exact`` and
    ## ``map`` with an unbounded ``dist_max``: the search tests that it occurs
    ## before it tries a position.
    kind*: RequiredLiteralKind
    str*: string ## Under ``rlString`` and ``rlFoldString``.
    mask*: string ## Under ``rlFoldString``: 0x20 or 0 for each byte of ``str``.
    at*: int
      ## Under ``rlString`` and ``rlFoldString``: where in ``str`` its least likely byte stands,
      ## which the search looks for first, with ``at2``'s under [findPair].
    at2*: int
      ## Under ``rlString`` and ``rlFoldString`` of two bytes or more (an
      ## ``rlFoldString`` always has two): where its next least likely
      ## byte stands, never at ``at``.  The block scan compares the two
      ## together.  Under a one-byte ``str`` it means nothing and may equal
      ## ``at``: never hand it to [findPair] there.
    set*: set[uint8] ## Two or more bytes, under ``rlSet``.

  LeadBehindInfo* = object
    ## Leading ``(?<=lit)`` over a case-sensitive ASCII literal: every match
    ## starts ``offset`` bytes past ``byte``, the literal's first byte.
    valid*: bool
    byte*: uint8
    offset*: int ## Byte length of the literal; positive whenever ``valid``.

  LeafGate* = object
    ## What a repeat entry needs to know about its body: whether it matches at
    ## most one way -- which lets a greedy repeat scan forward, one int a
    ## repetition -- and which ASCII bytes a run of it consumes.  Neither asks
    ## about the position, so both are derived once per pattern; a reader whose
    ## flags have left ``Regex.flags`` answers the long way instead.  It also
    ## carries the leaf's [WideMemo], which matching fills lazily: unlike the
    ## rest, the gate is written after the pattern compiled.
    accept*: set[uint8] ## Bytes a run consumes, meaningful while ``runnable``.
    singleWay*: bool
    runnable*: bool
    wide*: WideMemo
      ## The leaf's answers on characters past ASCII, or ``nil`` until
      ## ``wideAsked`` reaches ``WideMemoAfter``; see [WideMemo].  Written
      ## while matching; a copy of the ``Regex`` shares the memo only if it
      ## was made before the copy, since the gates are a value ``seq``.
    wideAsked*: int32
      ## Runs and lead tests that met a character past ASCII before ``wide``
      ## was made.
    pad: array[12, byte]
      ## Up to 64 bytes, so a gate's address is a shift of its index: at 48
      ## (34 before ``wide``) gcc multiplies, one more instruction in every
      ## gate read in ``runMachine`` and ``soleRunAnswer`` (+0.07..+0.24%
      ## ``Ir`` on bench items that never meet a character past ASCII).

  WideRow* = object
    ## Sixty-four code points of a [WideMemo], bit ``c and 63`` for ``c``.
    known*: uint64 ## Set once the leaf has answered on the code point.
    held*: uint64 ## Set when that answer took the character.

  WideMemo* = ref WideMemoObj

  WideMemoObj* = object
    ## What a single-way class or type answered on a character of two or
    ## three bytes, by its code point (U+0080..U+FFFF), filled in as a run
    ## meets them.  The answer on such a character depends on its code point
    ## and the flags alone -- not its length, not the position -- so it is
    ## read back under the flags the [LeafGate] was derived for, which is
    ## when the gate is read at all.  A page, 4096 code points, is allocated
    ## the first time a run meets one of them: a search over a short subject
    ## pays for the pages it touches, not the whole range, and none is made
    ## before ``WideMemoAfter`` asks: a fresh pattern searching one short line
    ## would spend more on the pages than it saves.  Matching fills it in,
    ## which a [Regex] used by the thread that built it alone permits.
    pages*: array[16, seq[WideRow]]

  ClassFold* = object
    ## What a class answers under ``(?i)`` without reading the subject,
    ## derived once under ``flags``.  Without it the matcher walks the atoms,
    ## folding each, for both answers at every test: the plain bitmap
    ## (``asciiSet``) is exact only with folding off.
    ascii*: set[uint8]
      ## The ASCII bytes the atoms accept under ``flags``, before negation:
      ## what ``classHasByte`` answers below 0x80.
    folds*: uint32
      ## Bit ``i`` set when ``MultiCharFolds[i]``'s source is a member, which
      ## ``classWays`` asks before it leaves a fold variant open, and
      ## multi-character folds apply to the class at all
      ## (``leafgate.classFoldsApply``).  0 rules every fold variant out.
    flags*: RegexFlags
      ## The flags in force at the class, as the pattern reads; a reader
      ## under any others answers the long way.
    derived*: bool ## False in a slot no class under ``(?i)`` fills.

  Regex* = object
    ## A compiled pattern, built by ``re``.  It belongs to the thread that
    ## built it: no other thread may use it, not even only to search with it
    ## and not even after that thread is done with it.  Matching touches the
    ## reference counts of its tree, fills the leaves' [WideMemo]s, and under
    ## ``--mm:refc`` the tree lives on the building thread's heap.  A copy
    ## (``var b = a``) is not independent: it shares the tree and the memos
    ## made before the copy, so it stays on the same thread too.  A thread that searches compiles
    ## its own.
    pattern: string
    ast: Node
    nodes: seq[Node]
      ## Every node reachable from ``ast``, indexed by its [NodeId]; slot 0 is
      ## ``nil``.  The matcher's stacks name a node by its index here rather
      ## than holding it, which is what keeps those entries plain data.  Built
      ## by ``initRegex``, so a ``Regex`` cannot exist with the two out of step.
    leafGates: seq[LeafGate]
      ## One entry per ``NodeId``, derived under ``flags`` when the pattern
      ## compiled, apart from the [WideMemo] each one gains while matching;
      ## see [LeafGate].  Empty on a ``Regex`` assembled without it,
      ## which only costs the matcher the derivation it does anyway.
    emptyStatus: seq[uint32]
      ## By the [NodeId] of a repeat's *body*, which its continuation frame
      ## holds: the groups whose change makes an iteration that consumed
      ## nothing count as progress, bit ``n`` for group ``n`` (Oniguruma's
      ## ``empty_status_mem``).  A group is in it when this is the innermost
      ## repeat around it that may match empty, and a reference or a
      ## ``(?(n)...)`` reads it from outside the repeat.  Groups from 32 up
      ## have no bit, as under Oniguruma's ``MEM_STATUS_LIMIT_ON``.
      ##
      ## Filled by ``markGroupReads``.  No rewrite leaves a body under two
      ## repeats, so the key names one (``test_engine_internals`` pins it).
      ## Empty when no repeat in the pattern has a set.
    opensUnset: seq[bool]
      ## By capture index (1-based): whether entering the group clears it, as
      ## Oniguruma's ``MEM_START_PUSH`` does for every group a reference or a
      ## conditional reads.  Until the group closes again, a plain reference
      ## or a ``(?(n)...)`` reads it as unset, on a later iteration too:
      ## ``(b|a\1)+`` stops after the "b" of "bab", where PCRE2 and Perl read
      ## that "b" in the second iteration.  A reference with a level still
      ## reads the span the group last closed with (see ``backrefLeveled``):
      ## the cleared slot encodes it.  Empty when no group is read.
    openedFirst: int32
    openedLast: int32
      ## Once a ``\k<name+0>`` reads a name several groups declare, the
      ## groups ``openedFirst .. openedLast`` keep when their span opened, in
      ## slots past the groups: Oniguruma reads the closed span opened last,
      ## which neither the starts nor the declaration order tells.  The run
      ## spans every group something reads (``opensUnset``), so each group
      ## that takes a stamp has a slot, found by subtraction; a group inside
      ## it that nothing reads takes one nothing writes.  ``openedFirst`` is 0
      ## when no reference asks.  Set by ``markGroupReads``.
    flags: RegexFlags
      ## The flags the pattern was compiled under.  Read through the `flags`
      ## accessor, which carries the reason this is not a public field.
    captureCount: int
    namedCaptures: seq[(string, int)]
    nameRefs: seq[int32]
      ## Every name reference's run of capture-group indices, concatenated,
      ## each run preceded by its length; slot 0 is a zero length.  A node
      ## holds its own run's offset (see [NameRefs]), so resolving
      ## ``\k<name>`` is a load, not a walk of ``namedCaptures``.
    groupBodies: seq[Node]
    groupFlags: seq[RegexFlags] ## flags active when each group was defined
    firstCharInfo: FirstCharInfo
    literalScan: bool
    requiredByte: RequiredByteInfo
    semiEndAnchored: bool
      ## Every match ends at ``\Z``, or under ``semiEndBuf`` at ``\z``, so
      ## the scan may jump straight to it.
    semiEndBuf: bool
      ## The anchor ``semiEndAnchored`` names is ``\z``: the jump is from
      ## the end, never from a newline before it.  In the padding after
      ## ``semiEndAnchored``, so no field moves.
    semiEndDMax: int
      ## Upper bound on the bytes a match consumes, as Oniguruma counts them,
      ## or -1 when unbounded.  Oniguruma's ``anchor_dmax``: how far left of
      ## the anchor a match may still start.  See [anchorDMax].
    levelBackrefs: bool
      ## The pattern uses a recursion-level backreference, so the matcher has
      ## to maintain the per-group capture history.
    wholeCalled: bool
      ## A ``\g<0>`` can run, so the whole pattern runs as a call: a match
      ## starts one nest level deep, as Oniguruma's ``make_call_zero_body``
      ## wraps it in a called group.
    leadRun: Node
      ## Leading greedy or possessive unbounded repeat over a leaf whose run
      ## ends in one place from every start inside it (``runEndShared``; not
      ## always single-way: ``(?i)[a-zß]++``), or nil; leading position
      ## anchors and flag groups are looked through
      ## (``^\s*the``, ``(?i)\s+todo``).  It may also stand in one branch of a
      ## leading alternation whose other branches cannot begin with a run
      ## character (``(?:[a-z]+|\.)\(``), after leaves that take a subset of
      ## its body or one leaf of any character (``1[a-z]*=``), or inside a
      ## positive look-ahead that is the whole pattern (``(?=[a-z]+\()``), so
      ## the run need not begin at the attempt's start.  A failed run rules
      ## out starts inside it, so the scan jumps to its end.  See
      ## ``leadSimpleRepeat``.
    leadLeaf: Node
      ## Leaf every match starts with, or nil. Tested before entering the
      ## matcher, so a refusal costs one character test, not a full attempt.
    leadAnchors: set[AnchorKind]
      ## Zero-width assertions every match starts with, as a conjunction.
      ## Tested beside ``leadLeaf`` before entering the matcher; never
      ## contains ``akKeep``.
    leadRepeat: Node
      ## Leaf every match starts with twice running (``(leaf)\1``), or nil.
      ## Replaces ``leadLeaf`` where set.
    leadBehind: LeadBehindInfo ## Leading look-behind literal, or invalid.
    requiredLit: RequiredLiteral
      ## Tested after ``requiredByte``; at the end so the fields the scan
      ## reads keep their offsets.
    classFolds: seq[ClassFold]
      ## One entry per ``NodeId``, filled for each class the pattern reads
      ## under ``(?i)``; see [ClassFold].  Empty when there is none.  Last,
      ## for the reason ``requiredLit`` gives.
    lineLit: RequiredLiteral
      ## Under ``rfLineMode``: what every match holds in its line, which
      ## ``line_mode`` looks for over the whole subject to find the lines worth
      ## searching.  ``rlNone`` without the flag.  Last, for the reason
      ## ``requiredLit`` gives.
    leadScan: ByteSetScan
      ## ``firstCharInfo.bytes`` laid out for the block scan, under
      ## ``fcByteSet`` when the set is rare enough that its members lie apart
      ## (``runs`` 0 otherwise, and the scan reads a byte at a time).  Under
      ## ``prefixScan`` its first set instead, which may lack bytes of
      ## ``firstCharInfo.bytes`` that begin no match; but ``runs`` 0 under a
      ## rare pair, which keeps its ``memchr`` scan (``leadSetScan``).
      ## Under a bucket scan (``prefixScan.shuffle``) it only sends the scan to
      ## the prefix: never ``runs`` 0, even under a rare pair, and where its
      ## first set has too many runs, one from its least byte to its greatest,
      ## which may hold bytes outside ``firstCharInfo.bytes``.  So only
      ## without ``prefixScan`` is it ``firstCharInfo.bytes`` laid out.
      ## Last, for the reason ``requiredLit`` gives.
    requiredScan: ByteSetScan
      ## ``requiredLit.set`` laid out for the block scan, under ``rlSet``.
      ## Here rather than in ``RequiredLiteral``, whose two copies then moved
      ## ``classFolds`` and ``lineLit`` by 258 bytes each: the bench's matcher
      ## read 0.15% more instructions over every item.
    lineScan: ByteSetScan ## ``lineLit.set`` laid out, as ``requiredScan``.
    prefixScan: PrefixScan
      ## The sets of the first bytes every match consumes, where testing them
      ## together finds far fewer starts than ``firstCharInfo``; nil
      ## otherwise.  The scan looks for starts by it unless ``leadScan.runs``
      ## is 0, as under a rare pair without ``shuffle``; line mode may still
      ## pick lines by it.
    prefixLines: bool
      ## Under ``rfLineMode``: ``prefixScan`` is expected to turn away more
      ## lines than ``lineLit`` (a set, or a string of one byte) does, and is
      ## looked for first.
    lineTail: set[uint8]
      ## Under ``rfLineMode``: where not ``{}``, every match ends at its
      ## line's end and has consumed the line's last byte, one of these.  A
      ## line that ends otherwise is not searched, and of a line that holds
      ## malformed bytes only the last stretch is.  ``matchAt`` does not read
      ## it, so it may run into the step limit where a search does not.  Last,
      ## for the reason ``requiredLit`` gives.
    lineRun: PrefixScan
      ## Under ``rfLineMode``: where not nil, every match holds the bytes of
      ## its sets one after another in its line, and a forward search passes
      ## over a line that lacks them or ``lineLit``.  Last, for the reason
      ## ``requiredLit`` gives.
    leadLit: RequiredLiteral
      ## ``rlString`` where every match begins with this string of two bytes
      ## or more (``fcByte`` of its first byte): the scan looks for starts by
      ## the whole string ([findNeedle]) rather than its first byte, under
      ## ``rfLineMode`` inside each line it searches.  Under ``literalScan``
      ## every hit is a start; otherwise (``altScan``) a hit inside a
      ## character is none, and the scan steps to the first start at or
      ## past it.  ``rlNone`` otherwise.  Last, for the reason
      ## ``requiredLit`` gives.
    regionChain: RegionChain
      ## Under ``requiredByte.regionOk``, where the byte is not in its
      ## ``prefix``: what every match consumes right before the byte, which
      ## the scan reads leftwards from each occurrence to pass over one no
      ## match can end its prefix at ([chainStart]).  nil otherwise.  Last,
      ## for the reason ``requiredLit`` gives.
    repeatCopies: seq[int8]
      ## By the [NodeId] of a repeat's body, as ``emptyStatus``: the
      ## leading iterations of the repeat's ``quantCopies`` whose empty match
      ## goes on (``checkedCopies``), read where an iteration matched empty.
      ## Empty when no repeat has copies.  After ``regionChain``, so no field the
      ## matcher reads moves.
    regionFold: RequiredLiteral
      ## ``rlFoldString`` where the region starts from a caseless string
      ## rather than a byte: ``requiredByte`` is not ``valid``, its
      ## ``regionOk`` holds and its ``prefix`` is what every match consumes
      ## before the string, which every match holds after its start ([re]).
      ## Or from one, case-sensitive (``mask`` empty) or not, that begins with
      ## ``requiredByte``, then ``valid``, where the match may consume that
      ## byte before it (``\w+nn``, ``\w+nn[eE]rr``).  ``requiredByte``'s own
      ## region then holds too, over the same ``prefix``, for the searches
      ## that do not read this field (a candidate scan, ``rfCrlf``,
      ## ``dist_scan``).
      ## The scan looks for it as for ``requiredLit``'s ([findFoldNeedle], or
      ## [findNeedle] without a ``mask``) and walks back from where it begins.
      ## ``rlSet`` where it starts from ``regionScan``: a marker, its ``set``
      ## empty, so never read it as a required set.  ``rlNone`` otherwise.
    regionScan: PrefixScan
      ## Under ``regionFold.kind == rlSet``: the prefix scan of what the
      ## pattern's leading repeats are followed by, or of the first leaf a
      ## match consumes a byte of the required set from (with the byte
      ## before it where that is not rare enough alone, ``compiler``'s
      ## ``setRegionScan``); ``requiredByte.prefix`` the bytes consumable
      ## before it.  The scan looks for it ([findRegionFold]) and walks back
      ## from each hit as from the string's.  ``len`` may be 1, which
      ## [findPrefix] does not take: only [findRegionFold] reads it.  Line
      ## mode may share it as ``lineRun`` (``len`` 2 only).  nil otherwise.
      ## Last, for the reason ``repeatCopies`` gives.
    leadIsLine: bool
      ## Under ``rfLineMode``: ``leadLit`` is ``rlString`` and line mode picks
      ## its candidates by the same string (``lineLit``, neither ``lineRun``
      ## nor ``prefixLines``), so a candidate is where the scan inside its
      ## line finds it first.  Decided here rather than compared per search,
      ## +0.75% of ``todo:``'s instructions.  Last, for the reason
      ## ``repeatCopies`` gives.
    distExact: DistExact
      ## Where set, the search runs Oniguruma's loop for a string past the
      ## match start ([onigDistExact], ``dist_scan``), under ``altScan``.
      ## Last, for the reason ``repeatCopies`` gives.
    altScan: bool
      ## The search runs the scan's second form (``fold_scan``,
      ## ``line_mode``'s ``fold``): where ``regionFold`` is set, and where
      ## ``leadLit`` is a string the scan walks characters for
      ## (``literalScan`` false), stepping past a hit inside a character.  A
      ## form of its own so that the first is the code it was.  Last, for the
      ## reason ``repeatCopies`` gives.
    lineEnd: LineEndFloor
      ## Under ``rfLineMode``: how far left of its line's end a match may
      ## start, every match ending there ([lineEndFloor]).  Last, for the
      ## reason ``repeatCopies`` gives.
    leadChain: LeadChain
      ## What every match consumes first, as runs of byte sets
      ## ([leadChainOf]), or nil.  The scan reads it before entering the
      ## matcher at a start ([leadChainAt]), beside ``leadLeaf``.  Last, for
      ## the reason ``repeatCopies`` gives.
    lineTailScan: ref ByteSetScan
      ## Under ``rfLineMode``, where not nil: ``lineTail`` laid out for
      ## [findLineTail], and a forward search finds the lines worth trying by
      ## their last byte first, then tests each for what ``lineCandidate``
      ## looks for ([lineTailLed]).  Behind a ref, as ``LineEndFloor.stopScan``.
      ## Last, for the reason ``repeatCopies`` gives.
    soleScan: SoleScan
      ## Where not nil, the whole pattern is a greedy repeat of a leaf whose
      ## ASCII bytes one set decides, at least once: a scan reads its
      ## matches itself ([scanNextSole]), characters past ASCII through the
      ## leaf's [WideMemo].  Behind a ref, as
      ## ``lineTailScan``.  Last, for the reason ``repeatCopies`` gives.
    requiredRun: PrefixScan
      ## Under ``requiredLit.kind == rlRun``: two to four bytes every match
      ## holds one after another somewhere ([requiredRun] in the compiler),
      ## which a search looks for once before it tries a start, as it looks
      ## for a required string.  nil otherwise.  Last, for the reason
      ## ``repeatCopies`` gives.
    leadPrev: LeadPrev
      ## Where not nil, what the byte a match starts on and the one before it
      ## must be, which a leading look-behind states ([leadPrevOf]).  A
      ## candidate scan (``nextCandidateIntoCtx``) reads it before the lead
      ## prefilter; a search does not.  Last, for the reason ``repeatCopies``
      ## gives.
    followSets: seq[FollowSet]
      ## The [FollowSet]s a ``Node.quantFollowByte`` of ``FollowSetBase``
      ## and up names, by that value less ``FollowSetBase``.  Empty where no
      ## repeat names one.  Last, for the reason ``repeatCopies`` gives.
    lineByte: int16
      ## Under ``rfLineMode``, where not negative: ``lineLit`` is the string
      ## an alternation's branches share, which every match begins with, and
      ## every match holds this byte past it, so a line needs both.  Last,
      ## for the reason ``repeatCopies`` gives.

  FollowSet* = object
    ## The bytes a greedy repeat's continuation can begin with, where that is
    ## not one ASCII byte alone (bytes past ASCII among them, or several ASCII
    ## bytes) and fewer than 128 ASCII bytes can: a give-back to a position
    ## holding none of them fails at the continuation's first leaf, so the
    ## matcher retreats past it.  Every byte from 0x80 up is in ``bytes``,
    ## whatever the continuation accepts past ASCII: a lenient decode reads
    ## an overlong form as the ASCII character, so a lead byte past ASCII
    ## proves nothing.
    bytes*: set[uint8]
    scan*: ByteSetScan ## ``bytes`` laid out for [rfindAnyByte]

  LeadPrevTerm* = object
    ## One way a start can pass: its byte in ``cur`` and the byte before it
    ## in ``prev``.
    cur*: set[uint8]
    prev*: set[uint8]

  LeadPrev* = ref object
    ## A start passes if one term holds ([leadPrevHolds]).  A necessary
    ## condition, so a refused start cannot match.  Read only by a candidate
    ## scan over a whole string, never in line mode, and not at the end,
    ## where no byte starts.
    free*: set[uint8]
      ## The ``cur`` of the terms that read no byte before: a start on one
      ## passes whatever precedes it, at a string's first position too.
    terms*: seq[LeadPrevTerm] ## The terms that do read it.
    halt*: set[uint8]
      ## Every ``prev`` of ``terms``, ``free``, and every byte past ASCII.  A
      ## byte outside refuses a start on it that no such byte precedes, and
      ## the next start is the next byte: what a walk passes on one test.
    starts*: set[uint8]
      ## Every byte a start may stand on: ``free`` and each ``cur``, less what
      ## an ``fcByteSet`` ``firstCharInfo`` leaves out.

  SoleScan* = ref object
    ## A pattern that is one greedy repeat of a single-way leaf with a
    ## runnable [LeafGate], read by ``api``'s scan without the search.
    accept*: set[uint8] ## The ASCII bytes a repetition takes, the gate's.
    qmin*: int ## ``quantMin``, at least one.
    qmax*: int ## ``quantMax``; -1 is unbounded.
    leaf*: int
      ## The leaf's node id: its [LeafGate]'s [WideMemo] answers characters
      ## past ASCII the search has met.
    gapSet*: set[uint8]
      ## ``accept`` and every byte past ASCII: where the read of a gap
      ## between runs stops.
    gap*: ByteSetScan
      ## ``gapSet`` laid out for the block scan where the search reads its
      ## lead set in blocks (``leadScan``), else ``runs`` 0: a byte at a time.
    minRun*: MinRun
      ## Where the scan looks for ``qmin`` characters at once
      ## ([minRunStart]), or nil.  A copy of the lead chain's whose ``n`` is
      ## ``qmin``: the chain's own is capped, as a search reads it again at
      ## every start.

  LineEndFloor* = object
    ## Line mode: where in a line's view a pattern that ends at ``$``, ``\Z``
    ## or ``\z`` ([endsAtLineEnd]) may start a match, all three holding at
    ## the view's end alone.  The lowest start is ``e - dx``, ``e`` the
    ## view's end, or under ``run`` the head of the run of the repeated
    ## character the pattern ends with.  Starts from there to the view's
    ## end are all still tried: the floor only drops those left of it.
    ## ``\s+$`` starts at the run's head, where its first try holds;
    ## ``' $'`` starts at the last byte.  ``matchAt`` and the backward
    ## search do not read it.
    valid*: bool
      ## Whether there is a floor.  Off in a zero-initialized ``Regex``, where
      ## ``dx`` 0 would read as "only at the end".
    dx*: int ## How many bytes a match consumes before ``e`` at most.
    run*: bool
      ## The pattern ends with an unbounded repeat of one character, and
      ## ``dx`` bounds what comes before it.  ``e`` is the head of the run
      ## of such characters that ends the line.
    runAscii*: bool
      ## Under ``run``: the character is ASCII only, so a byte past ASCII ends
      ## the run.  Otherwise such a byte leaves the run unknown, and the line
      ## gets no floor.
    stopSet*: set[uint8]
      ## Under ``run``: the bytes the walk back stops at, the ASCII bytes
      ## the character is not and every byte past ASCII.
    stopScan*: ref ByteSetScan
      ## Under ``run``: ``stopSet`` laid out for [rfindAnyByte].  Behind a
      ## ref: held in place it made every ``Regex`` 258 bytes longer, and
      ## every compile 0.37% more Ir in clearing and copying them.

  Span* = object
    ## Half-open byte range [a, b). `a` is the start (inclusive), `b` is
    ## the end (exclusive).  A negative `a` means the span is unset.
    a*: int
    b*: int

  Match* = object
    found*: bool
    boundaries*: seq[Span]
    startChar*: int
      ## Subject offset the successful attempt started at; -1 when the engine
      ## reports no match.  ``boundaries[0]`` is what the match *reports*, and
      ## ``\K`` moves that start either way -- inside a lookbehind even behind
      ## the scan position -- so it cannot also serve as scan progress.  This is
      ## what the attempt consumed from, and a scanning loop steps on it
      ## instead: over a forward scan it never moves backwards (a backward
      ## search writes its own decreasing start here, and is not a scan a loop
      ## steps through).  PCRE2 splits the two the same way, as ``ovector[0]``
      ## and ``pcre2_get_startchar``.

const DefaultStepLimit* = 10_000_000
  ## Steps one attempt -- the match tried at one start position -- may take
  ## before it raises ``RegexLimitError``; see ``SearchStepsPerByte`` for the
  ## search as a whole.  The number is Oniguruma's default retry limit
  ## (``onig_get_retry_limit_in_match``), but not the unit: Oniguruma counts
  ## backtracks, and a backtrack costs 1.6 to 10 steps on the three TextMate
  ## grammar patterns that come near the limit.  Over the 6,030 patterns of
  ## 131 grammars, searched on 383 lines of source code, this limit gives up
  ## exactly where Oniguruma does; anything from 6.4 to 22 million would, and
  ## 1,000,000 stopped on lines Oniguruma answers.  Other patterns can still
  ## differ.
  ##
  ## A start refused without an attempt costs no steps, except where the search
  ## reads more than 1,024 bytes of leading bounded repeats to refuse it
  ## (``[ab]{2}[a-c]{1,20000}\d+``): it charges one step per 64 bytes past those.
  ## From about 7,400 bytes a start that is more than ``SearchStepsPerByte``
  ## earns, so a long run of such starts can raise with no attempt made.
  ##
  ## A search that finds the subject lacks what every match holds -- the
  ## ``b`` of ``(a+)+b`` -- answers "no match" without trying a position, so
  ## it does not raise there.  Oniguruma does the same only when that literal
  ## is the one its optimizer picked to search for: over a run of ``a``, it
  ## answers ``(\w+)+z`` at once and gives up on ``(a+)+b``, whose search
  ## hint is the leading ``a``.  Both have no match to give up on here.
const SearchStepsPerByte* = 100
  ## Steps a search earns, on top of the step limit, for every byte its start
  ## position moves, which keeps a search's work linear in the subject.  The
  ## densest pattern measured on the benchmark's code corpus,
  ## ``(\w+)\s+\1\b``, takes about 6.4 steps a byte.
  ##
  ## The bytes are earned in whole blocks, each worth a sixteenth of the step
  ## limit rounded down to whole bytes, and at least one byte: 6,250 bytes at
  ## ``DefaultStepLimit``, one byte below a limit of 3,200.  A search whose
  ## start stays in its first block has the step limit and no more, so no
  ## attempt there is run twice to pay out what it earned.
const DefaultMaxRecursionDepth* = 20
  ## Subroutine calls (``\g<name>``, ``(?1)``) that may be open at once.  A
  ## call that would open one more fails, as Oniguruma's
  ## ``DEFAULT_SUBEXP_CALL_MAX_NEST_LEVEL`` makes it; a call that returned
  ## counts no more, so ``\g<n>*`` repeats any number of times.  Below one,
  ## every call fails, and so does what opens one: a group a call can run,
  ## where it is written, and every match under ``\g<0>``, which makes the
  ## match a call.  Oniguruma reads a negative level as no limit.

const UnsetSpan* = Span(a: -1, b: -1)
  ## Sentinel span returned by API accessors when a span is unset or out of
  ## range (e.g. a non-participating capture group, or `matchSpan` on a
  ## `Match` where `found` is false).

proc pattern*(r: Regex): lent string {.inline.} =
  r.pattern

proc flags*(r: Regex): RegexFlags {.inline.} =
  ## The flags the pattern was compiled under: those given to ``re``, with
  ## a flag group that spans the whole pattern (``(?i)abc``, ``(?-i:abc)``,
  ## ``(?:(?m)a.b)``, ``(?L:a|ab)``) applied, as it is compiled the same way.
  ## Flag groups inside a grapheme-mode group (``(?y{g})``) are not applied,
  ## nor any but ``(?L)`` in a pattern holding a call; ``(?x)`` never is, so
  ## ``re(r.pattern, r.flags)`` reads the pattern as ``r`` did.  So these
  ## are not the options the caller passed: ``re("(?-i)a", {rfIgnoreCase})``
  ## has no ``rfIgnoreCase`` and ``re("(?i)a")`` has it.  Do not hand them
  ## to ``re`` with another pattern, which they would fold or unfold whole.
  ## Readable but not writable:
  ## ``firstCharInfo``, ``literalScan``, ``requiredByte``, ``semiEndDMax`` and
  ## the lookaround annotations are all derived from these at compile time, so
  ## a ``Regex`` whose flags were changed afterwards would report one thing and
  ## match under another.  Compile a second ``Regex`` instead.
  r.flags

when sizeof(pointer) == 8:
  # ``LeafGate.pad``'s reason: a gate a shift of its index from the table.
  static:
    doAssert sizeof(LeafGate) == 64,
      "LeafGate is " & $sizeof(LeafGate) & " bytes, expected 64; see its pad"

proc nodes*(r: Regex): lent seq[Node] {.inline.} =
  ## **Internal API.** The node table [NodeId]s index; see ``Regex.nodes``.
  r.nodes

proc leafGates*(r: Regex): lent seq[LeafGate] {.inline.} =
  ## **Internal API.** Per-node repeat-entry answers; see ``Regex.leafGates``.
  r.leafGates

proc askWideMemo*(gate: ptr LeafGate, after: int32): bool {.inline.} =
  ## **Internal API.** Whether ``gate`` has its [WideMemo], counting the ask
  ## while it has none and making it once ``after`` asks were counted.  The
  ## one rule the matcher and ``api``'s scan of a [SoleScan] both follow, so
  ## the scan's sole/hand-over choice keeps the matcher's.
  if gate.wide == nil:
    if gate.wideAsked < after:
      inc gate.wideAsked
      return false
    gate.wide = WideMemo()
  true

proc allocWidePage*(page: var seq[WideRow]) {.noinline.} =
  ## **Internal API.** A [WideMemo] page, its 64 rows unanswered.  Out of
  ## line: a run meets a page's first character once.
  page = newSeq[WideRow](64)

template widePage*(memo: ptr WideMemoObj, code: int): ptr seq[WideRow] =
  ## **Internal API.** The page of ``memo`` holding code point ``code``
  ## (U+0080..U+FFFF); empty until [allocWidePage] made it.
  addr memo.pages[code shr 12]

template wideRow*(page: ptr seq[WideRow], code: int): ptr WideRow =
  ## **Internal API.** The row of a made ``page`` holding ``code``; its bit
  ## is [wideBit].
  addr page[][(code shr 6) and 63]

template wideBit*(code: int): uint64 =
  ## **Internal API.** ``code``'s bit in its [wideRow].
  1'u64 shl (code and 63)

proc soleMemoAsk*(r: Regex, leaf: int, after: int32): bool {.noinline.} =
  ## **Internal API.** For ``api``'s scan of a [SoleScan] that met a
  ## character past ASCII while leaf ``leaf`` has no [WideMemo]:
  ## [askWideMemo] on its gate.  Written through the pattern as the matcher
  ## writes its gates (a [LeafGate] is written after the pattern compiled):
  ## ``r`` is the caller's, never a copy, being an object this large.
  askWideMemo(cast[ptr LeafGate](unsafeAddr r.leafGates[leaf]), after)

proc setFollowSets*(r: var Regex, sets: sink seq[FollowSet]) {.inline.} =
  ## **Internal API.** Fill in the [FollowSet]s ``annotateContinuations``
  ## named.
  r.followSets = sets

proc followSetAt*(r: ptr Regex, follow: int16): ptr FollowSet {.inline.} =
  ## **Internal API.** The [FollowSet] a ``Node.quantFollowByte`` of
  ## ``FollowSetBase`` and up names, or nil where ``r`` holds no such entry,
  ## which the caller reads as "every byte".
  let i = int(follow) - FollowSetBase
  if i >= 0 and i < r[].followSets.len:
    result = addr r[].followSets[i]

proc setLeafGates*(r: var Regex, gates: sink seq[LeafGate]) {.inline.} =
  ## **Internal API.** Fill in [LeafGate]s.  Not ``initRegex``'s business: it
  ## needs the node table that constructor builds, and fold tables it must not
  ## depend on.
  r.leafGates = gates

proc classFoldAt*(
    r: ptr Regex, id: NodeId, flags: RegexFlags
): ptr ClassFold {.inline.} =
  ## **Internal API.** The [ClassFold] of the class ``id`` names when it was
  ## derived under ``flags``, else nil.
  if id.int < r[].classFolds.len:
    result = addr r[].classFolds[id.int]
    if not result.derived or result.flags != flags:
      result = nil

proc requiredRun*(r: Regex): lent PrefixScan {.inline.} =
  ## **Internal API.** See ``Regex.requiredRun``.
  r.requiredRun

proc soleScan*(r: Regex): lent SoleScan {.inline.} =
  ## **Internal API.** See ``Regex.soleScan``.
  r.soleScan

proc hasSoleScan*(r: Regex): bool {.inline.} =
  ## **Internal API.** Whether ``r`` has a ``soleScan``, read without the
  ## copy of the ``ref`` (an increment and a destroy) a test of
  ## [soleScan]'s answer costs on every ``scanNext``.
  r.soleScan != nil

proc setSoleScan*(r: var Regex, s: SoleScan) {.inline.} =
  ## **Internal API.** Fill in ``Regex.soleScan``, after the gates.
  r.soleScan = s

proc dropByteRegion*(r: var Regex) {.inline.} =
  ## **Internal API.** Turn the required byte's region off
  ## ([RequiredByteInfo.regionOk]); the byte still rules out a subject.
  r.requiredByte.regionOk = false
  r.requiredByte.prefix = {}
  r.regionChain = nil

proc leadPrev*(r: Regex): lent LeadPrev {.inline.} =
  ## **Internal API.** See ``Regex.leadPrev``.
  r.leadPrev

proc setLeadPrev*(r: var Regex, l: LeadPrev) {.inline.} =
  ## **Internal API.** Fill in ``Regex.leadPrev``.
  r.leadPrev = l

proc leadPrevHolds*(l: LeadPrev, prev, cur: uint8): bool {.inline.} =
  ## **Internal API.** Whether a start on ``cur``, after ``prev``, passes.
  if cur in l.free:
    return true
  for t in l.terms:
    if cur in t.cur and prev in t.prev:
      return true
  false

proc setClassFolds*(r: var Regex, folds: sink seq[ClassFold]) {.inline.} =
  ## **Internal API.** Fill in [ClassFold]s, as [setLeafGates] does gates.
  r.classFolds = folds

proc emptyStatus*(r: Regex, body: NodeId): uint32 {.inline.} =
  ## **Internal API.** The empty-check set of the repeat over ``body``; see
  ## ``Regex.emptyStatus``.
  if body.int < r.emptyStatus.len:
    r.emptyStatus[body.int]
  else:
    0

proc setEmptyStatus*(r: var Regex, status: sink seq[uint32]) =
  ## **Internal API.** Fill in ``Regex.emptyStatus``: by body [NodeId], or
  ## empty when no repeat has a set.
  r.emptyStatus = status

proc repeatCopies*(r: Regex, body: NodeId): int {.inline.} =
  ## **Internal API.** The leading iterations of the repeat over ``body``
  ## whose empty match goes on to the next iteration (``checkedCopies`` of
  ## ``Node.quantCopies``); an empty iteration past them stops the repeat.
  if body.int < r.repeatCopies.len:
    r.repeatCopies[body.int].int
  else:
    0

proc setRepeatCopies*(r: var Regex, copies: sink seq[int8]) =
  ## **Internal API.** Fill in ``Regex.repeatCopies``.
  r.repeatCopies = copies

proc opensUnset*(r: Regex, capIdx: int): bool {.inline.} =
  ## **Internal API.** Whether entering group ``capIdx`` (1-based) clears it;
  ## see ``Regex.opensUnset``.
  capIdx < r.opensUnset.len and r.opensUnset[capIdx]

proc setOpensUnset*(r: var Regex, groups: sink seq[bool]) =
  ## **Internal API.** Fill in ``Regex.opensUnset``: by capture index
  ## (1-based), or empty when no group needs it.
  r.opensUnset = groups

proc openOrder*(r: Regex): bool {.inline.} =
  ## **Internal API.** Whether any group keeps when its span opened; see
  ## ``Regex.openedLast``.
  r.openedFirst > 0

proc openedGroups*(r: Regex): Slice[int] {.inline.} =
  ## **Internal API.** The groups that keep when their span opened, under
  ## [openOrder]; see ``Regex.openedLast``.
  int(r.openedFirst) .. int(r.openedLast)

proc setOpenedGroups*(r: var Regex, groups: Slice[int]) =
  ## **Internal API.** Fill in ``Regex.openedLast``: a non-empty range.
  r.openedFirst = int32(groups.a)
  r.openedLast = int32(groups.b)

proc nameRefCount*(r: Regex, refs: NameRefs): int32 {.inline.} =
  ## **Internal API.** How many capture groups ``refs`` names.
  r.nameRefs[refs.int]

proc nameRefFirst*(r: Regex, refs: NameRefs): int32 {.inline.} =
  ## **Internal API.** The first capture group ``refs`` names, or -1 for none.
  ## What a ``\g<name>`` call wants: it enters one body, so a name declared
  ## twice calls the first.
  if r.nameRefs[refs.int] > 0:
    r.nameRefs[refs.int + 1]
  else:
    -1

iterator nameRefsOf*(r: Regex, refs: NameRefs): int32 =
  ## **Internal API.** The capture groups ``refs`` names, 0-based, in
  ## declaration order.  A ``\k<name>`` without a level tries them through
  ## [nameRefsBackward] instead.
  for k in 1 .. r.nameRefs[refs.int].int:
    yield r.nameRefs[refs.int + k]

iterator nameRefsBackward*(r: Regex, refs: NameRefs): int32 =
  ## **Internal API.** The capture groups ``refs`` names, 0-based, last
  ## declared first -- the order a ``\k<name>`` without a level tries them
  ## in, taking the first that is set and matches.  Oniguruma's
  ## ``compile_tree`` writes a reference's groups reversed, and
  ## ``BACKREF_MULTI`` (``_IC`` under ``(?i)``) walks them in that order:
  ## ``(?<n>a)(?<n>)\k<n>`` on "aa" matches 0..1, the empty group first.
  ## The run itself stays in declaration order, as a ``\g<name>`` reading
  ## the same run calls its first group ([nameRefFirst]).
  for k in countdown(r.nameRefs[refs.int].int, 1):
    yield r.nameRefs[refs.int + k]

proc ast*(r: Regex): lent Node {.inline.} =
  ## **Internal API.** The compiled AST root, for the compiler, the matcher
  ## and this repository's tests. Not reachable through ``import reni``, and
  ## the shape of the tree changes without notice.
  r.ast

proc captureCount*(r: Regex): int {.inline.} =
  r.captureCount

proc namedCaptures*(r: Regex): lent seq[(string, int)] {.inline.} =
  r.namedCaptures

proc groupBodies*(r: Regex): lent seq[Node] {.inline.} =
  r.groupBodies

proc groupFlags*(r: Regex): lent seq[RegexFlags] {.inline.} =
  ## **Internal API.** The flags each capture group was defined under. A
  ## call into a group (``\g<n>``, recursion) restores them, so the body
  ## matches under the modifiers it was written with rather than the caller's.
  ## Read-only: emptying the seq left the matcher's bounds check to skip the
  ## restore, silently matching the body under the caller's flags.
  r.groupFlags

proc firstCharInfo*(r: Regex): FirstCharInfo {.inline.} =
  r.firstCharInfo

proc requiredByte*(r: Regex): lent RequiredByteInfo {.inline.} =
  ## Borrowed; the set is wide.
  r.requiredByte

proc requiredLit*(r: Regex): lent RequiredLiteral {.inline.} =
  ## Borrowed, like [requiredByte].
  r.requiredLit

proc lineLit*(r: Regex): lent RequiredLiteral {.inline.} =
  ## Borrowed, like [requiredByte].
  r.lineLit

proc leadScan*(r: Regex): lent ByteSetScan {.inline.} =
  ## Borrowed, like [requiredByte].
  r.leadScan

proc requiredScan*(r: Regex): lent ByteSetScan {.inline.} =
  ## Borrowed, like [requiredByte].
  r.requiredScan

proc prefixScan*(r: Regex): lent PrefixScan {.inline.} =
  ## **Internal API.** The first bytes tested together, or nil; the scan looks
  ## for starts by them where ``leadScan.runs`` is not 0.
  r.prefixScan

proc prefixLines*(r: Regex): bool {.inline.} =
  ## **Internal API.** Whether ``prefixScan`` picks line mode's lines.
  r.prefixLines

proc lineRun*(r: Regex): lent PrefixScan {.inline.} =
  ## Borrowed, like [prefixScan].
  r.lineRun

proc lineTail*(r: Regex): lent set[uint8] {.inline.} =
  ## Borrowed, like [requiredByte].
  r.lineTail

proc lineScan*(r: Regex): lent ByteSetScan {.inline.} =
  ## Borrowed, like [requiredByte].
  r.lineScan

proc leadLit*(r: Regex): lent RequiredLiteral {.inline.} =
  ## Borrowed, like [requiredByte].
  r.leadLit

proc lineByte*(r: Regex): int16 {.inline.} =
  r.lineByte

proc leadIsLine*(r: Regex): bool {.inline.} =
  r.leadIsLine

proc lineTailScan*(r: Regex): lent (ref ByteSetScan) {.inline.} =
  ## Borrowed, like [requiredByte].
  r.lineTailScan

proc lineEnd*(r: Regex): lent LineEndFloor {.inline.} =
  ## Borrowed, like [requiredByte].
  r.lineEnd

proc regionChain*(r: Regex): lent RegionChain {.inline.} =
  ## Borrowed, like [prefixScan].
  r.regionChain

proc regionFold*(r: Regex): lent RequiredLiteral {.inline.} =
  ## Borrowed, like [requiredByte].
  r.regionFold

proc altScan*(r: Regex): bool {.inline.} =
  r.altScan

proc distExact*(r: Regex): lent DistExact {.inline.} =
  r.distExact

proc leadChain*(r: Regex): lent LeadChain {.inline.} =
  ## **Internal API.**
  r.leadChain

proc active*(d: DistExact): bool {.inline.} =
  ## Whether the search runs ``dist_scan``'s loop for ``d``.
  d.isMap or d.bytes.len > 0

proc candidateScan*(r: Regex): bool {.inline.} =
  ## **Internal API.** Whether the scan's first form, the one a candidate scan
  ## has (``nextCandidateIntoCtx``), may skip for ``r``: not under
  ## ``altScan``, but for a ``leadLit``, which a candidate scan steps
  ## characters for as the second form does, and for a ``regionFold`` beside
  ## a valid ``requiredByte``, which the first starts its region from.
  not r.altScan or (
    not r.distExact.active and (
      r.regionFold.kind == rlNone or
      r.regionFold.kind == rlFoldString and r.requiredByte.valid
    )
  )

proc findRegionFold*(
    data: ptr UncheckedArray[char], start, size: int, r: Regex
): int {.noinline, raises: [].} =
  ## Where ``r.regionFold`` first begins in ``data[start ..< size]``, or -1
  ## ([findFoldNeedle], or [findNeedle] where it has no ``mask``); under
  ## ``r.regionScan`` where it first holds
  ## ([findPrefix], or [findFirstSet] for one position),
  ## ``r.regionFold`` then an empty ``rlSet`` marker.  Out of line, for the
  ## scan's region step: the call
  ## written out there with the literal's fields moved gcc's inlining of
  ## ``pushChoice`` into ``runMachine``.
  if r.regionScan != nil:
    let ps {.cursor.} = r.regionScan
    return
      if start >= size:
        -1
      elif ps.len == 1:
        # One set, a required one's (``compiler``'s ``setRegionScan``).
        findFirstSet(data, start, size, ps)
      else:
        findPrefix(data, start, size, ps)
  let lit = r.regionFold.addr
  if start + lit.str.len > size:
    return -1
  if lit.mask.len == 0:
    return findNeedle(data, start, size, lit.str, lit.at, lit.at2)
  findFoldNeedle(data, start, size, lit.str, lit.mask, lit.at, lit.at2)

proc literalScan*(r: Regex): bool {.inline.} =
  r.literalScan

proc semiEndAnchored*(r: Regex): bool {.inline.} =
  r.semiEndAnchored

proc semiEndBuf*(r: Regex): bool {.inline.} =
  r.semiEndBuf

proc semiEndDMax*(r: Regex): int {.inline.} =
  r.semiEndDMax

proc levelBackrefs*(r: Regex): bool {.inline.} =
  ## Whether the pattern uses a recursion-level backreference
  ## (``\k<name+1>``).  Only then does the matcher maintain the per-group
  ## capture history, which costs a write on every capture.
  r.levelBackrefs

proc wholeCalled*(r: Regex): bool {.inline.} =
  ## Whether a ``\g<0>`` can run, so that a match starts one call deep.
  r.wholeCalled

proc leadRun*(r: Regex): lent Node {.inline.} =
  ## Leading repeat whose run a failed attempt may skip, or nil.
  r.leadRun

proc leadLeaf*(r: Regex): lent Node {.inline.} =
  ## Leaf the first character of every match must match, or nil.
  r.leadLeaf

proc leadAnchors*(r: Regex): set[AnchorKind] {.inline.} =
  ## Zero-width assertions every match starts with; empty when there are none.
  r.leadAnchors

proc leadRepeat*(r: Regex): lent Node {.inline.} =
  ## Leaf every match starts with twice running, or nil.
  r.leadRepeat

proc leadBehind*(r: Regex): lent LeadBehindInfo {.inline.} =
  ## Leading look-behind literal, or invalid.
  r.leadBehind

proc span*(a, b: int): Span {.inline.} =
  Span(a: a, b: b)

proc `==`*(s: Span, sl: Slice[int]): bool {.inline.} =
  ## Convenience: allow ``check m.boundaries[0] == 0 .. 3``.
  s.a == sl.a and s.b == sl.b

proc `==`*(sl: Slice[int], s: Span): bool {.inline.} =
  s == sl

proc `$`*(s: Span): string =
  $s.a & " .. " & $s.b

template view*(nodes: seq[Node]): untyped =
  ## ``nodes`` as an ``openArray``, for ``for child in node.children.view``.
  ## A plain ``for`` over a seq field of a ``Node`` copies the whole seq under
  ## ORC first -- cursor inference does not borrow it -- and every AST pass
  ## walks children, so that copy was a large share of compiling a pattern.
  ## ``items`` and ``pairs`` read an ``openArray`` in place.  The loop body
  ## must not replace the seq it walks; no pass does.
  toOpenArray(nodes, 0, nodes.high)

iterator childNodes*(node: Node): Node =
  ## Yield all direct child nodes (skips nil).
  case node.kind
  of nkConcat:
    for c in node.children.view:
      yield c
  of nkAlternation:
    for a in node.alternatives.view:
      yield a
  of nkCapture:
    yield node.captureBody
  of nkNamedCapture:
    yield node.namedCaptureBody
  of nkGroup:
    yield node.groupBody
  of nkFlagGroup:
    if node.flagBody != nil:
      yield node.flagBody
  of nkQuantifier:
    yield node.quantBody
  of nkLookaround:
    yield node.lookBody
  of nkAtomicGroup:
    yield node.atomicBody
  of nkConditional:
    if node.condBody != nil:
      yield node.condBody
    if node.condYes != nil:
      yield node.condYes
    if node.condNo != nil:
      yield node.condNo
  of nkAbsent:
    if node.absentBody != nil:
      yield node.absentBody
    if node.absentExpr != nil:
      yield node.absentExpr
  else:
    discard

proc collectGroupBodies*(
    node: Node,
    bodies: var seq[Node],
    flags: var seq[RegexFlags],
    currentFlags: RegexFlags = {},
) =
  ## Walk AST to collect capture group bodies and their definition-time flags.
  if node == nil:
    return
  var activeFlags = currentFlags
  case node.kind
  of nkCapture:
    if node.captureIndex >= bodies.len:
      bodies.setLen(node.captureIndex + 1)
      flags.setLen(node.captureIndex + 1)
    bodies[node.captureIndex] = node.captureBody
    flags[node.captureIndex] = activeFlags
  of nkNamedCapture:
    if node.namedCaptureIndex >= bodies.len:
      bodies.setLen(node.namedCaptureIndex + 1)
      flags.setLen(node.namedCaptureIndex + 1)
    bodies[node.namedCaptureIndex] = node.namedCaptureBody
    flags[node.namedCaptureIndex] = activeFlags
  of nkFlagGroup:
    activeFlags = activeFlags + node.flagsOn - node.flagsOff
  else:
    discard
  for child in node.childNodes:
    collectGroupBodies(child, bodies, flags, activeFlags)

proc numberNodes*(ast: Node): seq[Node] =
  ## Give every node reachable from ``ast`` its slot in the returned table and
  ## record that slot on the node, so both directions of the mapping are built
  ## together and cannot disagree.
  ##
  ## Slot 0 is reserved and holds ``nil`` (see ``NoNodeId``).  A node reached
  ## twice is numbered once: a rewrite may leave one subtree under two
  ## parents, so the tree is a DAG as far as this is concerned.
  ##
  ## Runs on the final tree: a later rewrite would hand the matcher an index
  ## for a node no longer in it.  Numbering twice is that mistake in visible
  ## form and is refused, as is a subtree borrowed from another numbered tree,
  ## whose id names a slot in *that* table.
  result = @[Node(nil)]
  if ast == nil:
    return
  doAssert ast.id == NoNodeId,
    "numberNodes: this tree is already numbered; number the final tree once"
  var pending = @[ast]
  while pending.len > 0:
    let node = pending.pop()
    if node.id != NoNodeId:
      # Numbered already.  On this walk, if the id names this very node in the
      # table being built -- the DAG case, and nothing more to do.  Anything
      # else is a node borrowed from another numbered tree: its id would index
      # this table at an offset naming a different node, or past its end.
      doAssert node.id.int < result.len and result[node.id.int] == node,
        "numberNodes: this tree shares a subtree with another numbered tree"
      continue
    node.id = NodeId(result.len)
    result.add(node)
    for child in childNodes(node):
      if child != nil:
        pending.add(child)

iterator namedGroupsRead*(
    namedCaptures: openArray[(string, int)], name: string, scope: int32
): int =
  ## **Internal API.** The groups called ``name`` a reference to it reads,
  ## 0-based, in declaration order, where ``scope`` is how many named groups
  ## had opened where the reference is written.  Oniguruma looks the name up
  ## right there, as it parses the reference, so a group of that name declared
  ## later is not one it reads, while the group the reference sits in is:
  ## ``(?<n>a)\k<n>(?<n>b)`` reads the first ``n`` alone.  Where no group so
  ## named has opened yet, Oniguruma rejects the pattern
  ## (``ONIGERR_UNDEFINED_NAME_REFERENCE``) and reni reads every one.
  var upto = min(int(scope), namedCaptures.len)
  var before = false
  for i in 0 ..< upto:
    if namedCaptures[i][0] == name:
      before = true
      break
  if not before:
    upto = namedCaptures.len
  for i in 0 ..< upto:
    if namedCaptures[i][0] == name:
      yield namedCaptures[i][1]

proc resolveNameRefs*(nodes: seq[Node], namedCaptures: seq[(string, int)]): seq[int32] =
  ## Resolve every name reference in ``nodes`` to the capture groups it names,
  ## recording the run's offset on the node and returning the table the
  ## offsets index.
  ##
  ## Runs over the node table rather than the tree, so it reaches exactly what
  ## [numberNodes] numbered.  Slot 0 is a zero length, so a node this never
  ## visits -- a numeric ``\g<1>``, say -- names no group.
  ##
  ## A name declared twice yields a run of the groups [namedGroupsRead] gives,
  ## which is why one index would not do: ``\k<name>`` picks one of them as it
  ## matches, and ``(?(<name>)...)`` holds if any of them captured.
  result = @[0'i32]
  if namedCaptures.len == 0:
    return
  # One run per distinct answer, not per reference: a pattern naming one group
  # from a hundred places stores one copy of it, not a hundred.  An answer is
  # the first so many groups of one name, so the name and the count key it.
  var runs: Table[(string, int32), int32]
  for node in nodes:
    if node == nil:
      continue
    template resolve(name: string, scope: int32, field: untyped) =
      if name.len > 0:
        var found = 0'i32
        for _ in namedCaptures.namedGroupsRead(name, scope):
          inc found
        var off = int32(NoNameRefs)
        if found > 0:
          off = runs.getOrDefault((name, found), -1'i32)
          if off < 0:
            off = int32(result.len)
            result.add(found)
            for index in namedCaptures.namedGroupsRead(name, scope):
              result.add(int32(index))
            runs[(name, found)] = off
        field = NameRefs(off)

    case node.kind
    of nkNamedBackref:
      resolve(node.backrefName, node.backrefScope, node.backrefRefs)
    of nkConditional:
      if node.condKind == ckNamedRef:
        resolve(node.condRefName, node.condScope, node.condRefs)
    of nkSubexpCall:
      resolve(node.callName, EveryNamedGroup, node.callRefs)
    else:
      discard

proc initRegex*(
    pattern: string,
    ast: Node,
    flags: RegexFlags,
    captureCount: int,
    namedCaptures: seq[(string, int)],
    groupBodies: seq[Node],
    groupFlags: seq[RegexFlags],
    firstCharInfo: FirstCharInfo,
    literalScan: bool = false,
    requiredByte: RequiredByteInfo = RequiredByteInfo(valid: false),
    requiredLit: RequiredLiteral = RequiredLiteral(),
    lineLit: RequiredLiteral = RequiredLiteral(),
    semiEndAnchored: bool = false,
    semiEndBuf: bool = false,
    semiEndDMax: int = -1,
    levelBackrefs: bool = true,
    wholeCalled: bool = false,
    leadRun: Node = nil,
    leadLeaf: Node = nil,
    leadAnchors: set[AnchorKind] = {},
    leadRepeat: Node = nil,
    leadBehind: LeadBehindInfo = LeadBehindInfo(valid: false),
    leadScan: ByteSetScan = ByteSetScan(),
    prefixScan: PrefixScan = nil,
    prefixLines: bool = false,
    lineTail: set[uint8] = {},
    lineRun: PrefixScan = nil,
    leadLit: RequiredLiteral = RequiredLiteral(),
    regionChain: RegionChain = nil,
    regionFold: RequiredLiteral = RequiredLiteral(),
    regionScan: PrefixScan = nil,
    leadIsLine: bool = false,
    altScan: bool = false,
    distExact: DistExact = DistExact(),
    lineEnd: LineEndFloor = LineEndFloor(),
    leadChain: LeadChain = nil,
    lineTailScan: ref ByteSetScan = nil,
    requiredRun: PrefixScan = nil,
    lineByte: int16 = -1,
): Regex =
  ## Assemble a compiled ``Regex``.  Numbering the tree and resolving its name
  ## references happen here rather than in the caller: the matcher reaches a
  ## node through one of the tables this fills in and a name through the
  ## other, so a ``Regex`` built without them would match nothing at all.
  let nodeTable = numberNodes(ast)
  # Resolved before the constructor so `nodes: nodeTable` below is the table's
  # last use and moves; reading it inside the constructor would `=dup` it.
  let refs = resolveNameRefs(nodeTable, namedCaptures)
  # Every set, however common its bytes, unlike the scan's lead set
  # (``LeadScanWeight``): each search or line looks for these once, not once a
  # candidate, and a heavy one read a byte at a time cost more, not less:
  # ``\w+[a-z]`` under ``rfLineMode`` +1.46% instructions over the GREP corpus
  # (notes/GREP_WORKLOAD.md §3.8).
  let requiredScan =
    if requiredLit.kind == rlSet:
      initByteSetScan(requiredLit.set)
    else:
      ByteSetScan()
  let lineScan =
    if lineLit.kind == rlSet:
      initByteSetScan(lineLit.set)
    else:
      ByteSetScan()
  Regex(
    pattern: pattern,
    ast: ast,
    nodes: nodeTable,
    nameRefs: refs,
    flags: flags,
    captureCount: captureCount,
    namedCaptures: namedCaptures,
    groupBodies: groupBodies,
    groupFlags: groupFlags,
    firstCharInfo: firstCharInfo,
    literalScan: literalScan,
    requiredByte: requiredByte,
    requiredLit: requiredLit,
    lineLit: lineLit,
    semiEndAnchored: semiEndAnchored,
    semiEndBuf: semiEndBuf,
    semiEndDMax: semiEndDMax,
    levelBackrefs: levelBackrefs,
    wholeCalled: wholeCalled,
    leadRun: leadRun,
    leadLeaf: leadLeaf,
    leadAnchors: leadAnchors,
    leadRepeat: leadRepeat,
    leadBehind: leadBehind,
    leadScan: leadScan,
    requiredScan: requiredScan,
    lineScan: lineScan,
    prefixScan: prefixScan,
    prefixLines: prefixLines,
    lineTail: lineTail,
    lineRun: lineRun,
    leadLit: leadLit,
    regionChain: regionChain,
    regionFold: regionFold,
    regionScan: regionScan,
    leadIsLine: leadIsLine,
    altScan: altScan,
    distExact: distExact,
    lineEnd: lineEnd,
    leadChain: leadChain,
    lineTailScan: lineTailScan,
    requiredRun: requiredRun,
    lineByte: lineByte,
  )

func asciiFoldByte*(b: uint8): uint8 {.inline.} =
  ## ASCII letters folded to lower case, every other byte unchanged.
  if b >= uint8('A') and b <= uint8('Z'):
    b + 32
  else:
    b

proc asciiFoldBytes(b: uint8): set[uint8] =
  ## Return {lower, upper} for ASCII letters, {b} otherwise.
  if b >= uint8('a') and b <= uint8('z'):
    {b, b - 32}
  elif b >= uint8('A') and b <= uint8('Z'):
    {b, b + 32}
  else:
    {b}

proc byteSetHint(bs: set[uint8]): FirstCharInfo =
  ## A multi-byte lead hint, with ``pair`` filled where ``bs`` holds two
  ## bytes, so the search reads ``pair`` rather than walking the set per call.
  ## Every ``fcByteSet`` is built through this but in [firstCharFromRune],
  ## which fills a letter's case pair itself, in the same ascending order
  ## (``re`` reorders the pair it searches by: ``compiler.orderPair``), and
  ## keeps a fold class below U+0800, which leads with three bytes or
  ## more, in [extractFirstChar]'s string arm, whose sets hold three bytes or
  ## more, and in ``re``'s common lead byte, a set of one.  A set of one is
  ## also kept from a class's narrowed lead bytes (``[😀]`` leads with
  ## {F0}), by [classFirstChar], [mergeFirstChar] and [meetFirstChar], and
  ## by [extractFirstChar]'s alternation arm and its concat arm's join of
  ## optional leads (``[😀]?😀``), which build their sets the same way.
  result = FirstCharInfo(kind: fcByteSet, bytes: bs)
  if bs.card == 2:
    var i = 0
    for v in bs:
      result.pair[i] = v
      inc i
    result.pairOk = true

proc toByteSet(info: FirstCharInfo): set[uint8] =
  ## Convert a FirstCharInfo to a byte set (for merging).
  case info.kind
  of fcByte:
    {info.byte}
  of fcByteSet:
    info.bytes
  else:
    {}

func hasClassLeads(info: FirstCharInfo): bool {.inline.} =
  info.kind == fcByteSet and info.classLeads

proc mergeFirstChar(a, b: FirstCharInfo): FirstCharInfo =
  ## Merge two FirstCharInfo for alternation (union of acceptable bytes).
  if a.kind == fcNone or b.kind == fcNone:
    return FirstCharInfo(kind: fcNone)
  if a.kind in {fcAnchorStart, fcLineStart} or b.kind in {fcAnchorStart, fcLineStart}:
    return
      if a.kind == b.kind:
        FirstCharInfo(kind: a.kind)
      else:
        FirstCharInfo(kind: fcNone)
  # Both are fcByte or fcByteSet
  let merged = a.toByteSet + b.toByteSet
  let leads = a.hasClassLeads or b.hasClassLeads
  if merged.card == 1 and not leads:
    for v in merged:
      return FirstCharInfo(kind: fcByte, byte: v)
  result = byteSetHint(merged)
  result.classLeads = leads

proc utf8LeadByte(cp: int32): uint8 =
  ## Return the UTF-8 lead byte for a code point.
  if cp < 0x80:
    uint8(cp)
  elif cp < 0x800:
    uint8(0xC0 or (cp shr 6))
  elif cp < 0x10000:
    uint8(0xE0 or (cp shr 12))
  else:
    uint8(0xF0 or (cp shr 18))

proc hasNonAsciiFoldEquiv(cp: int32): bool =
  ## Check if an ASCII code point has non-ASCII characters that fold to it.
  ## Only 's' and 'k' have this property in Unicode case folding.
  let lower =
    if cp >= ord('A') and cp <= ord('Z'):
      cp + 32
    else:
      cp
  lower == ord('s') or lower == ord('k') # ſ (U+017F) ↔ s, K (U+212A) ↔ k

proc foldsCase*(flags: RegexFlags): bool {.inline.} =
  ## Whether ``flags`` fold case at all.  ``rfIgnoreCaseAscii`` (``(?I)``)
  ## only narrows ``rfIgnoreCase`` to ASCII, as Oniguruma's
  ## ``ONIG_OPTION_IGNORECASE_IS_ASCII`` does: alone it folds nothing, so a
  ## gate that stands down under folding must not stand down for it.
  rfIgnoreCase in flags

proc foldsAboveAscii*(flags: RegexFlags): bool {.inline.} =
  ## Whether ``flags`` fold characters above U+007F: ``(?i)``, but not
  ## ``(?I)``, which folds ASCII letters among themselves alone and leaves
  ## every other character matching itself only ([caseInsensitiveMatch]).
  ## Every multi-character fold needs it, since every fold source is above
  ## U+007F ([AllMultiCharFoldSources]), and so does a non-ASCII fold equivalent
  ## of an ASCII letter ([hasNonAsciiFoldEquiv]).  [foldsMultiChar] narrows
  ## it to the former.
  rfIgnoreCase in flags and rfIgnoreCaseAscii notin flags

proc foldsMultiChar*(flags: RegexFlags): bool {.inline.} =
  ## Whether ``flags`` fold a character with a multi-character fold with its
  ## expansion (``ß`` with ``ss``): [foldsAboveAscii] without
  ## ``rfSimpleCaseFold``.  The matcher asks it before each such fold: a
  ## literal's second way, a class's fold ways, a string's fold windows.  So
  ## do the length bounds ([runeMaxByteLen], [lengthBounds]): one wider than
  ## the matcher's lets a ``\Z`` scan start on a stray lead byte that
  ## swallows the match (``fi\Z`` on ``x\xF0fi`` under this flag).
  foldsAboveAscii(flags) and rfSimpleCaseFold notin flags

const MultiCharFolds*:
  array[21, tuple[source: int32, expansion: array[3, int32], len: int]] = [
  ## The characters whose multi-character case fold the matcher expands, and
  ## what each folds to: 21 of the [AllMultiCharFoldSources].  Single source
  ## of truth: the fold lookups and the length analysis below are all derived
  ## from it, so none of them can drift.
  (0x00DF'i32, [0x0073'i32, 0x0073'i32, 0'i32], 2), # ß → ss
  (0x0130'i32, [0x0069'i32, 0x0307'i32, 0'i32], 2), # İ → i + combining dot above
  (0x0149'i32, [0x02BC'i32, 0x006E'i32, 0'i32], 2), # ŉ → ʼn
  (0x01F0'i32, [0x006A'i32, 0x030C'i32, 0'i32], 2), # ǰ → j + combining caron
  (0x0390'i32, [0x03B9'i32, 0x0308'i32, 0x0301'i32], 3), # ΐ → ι + ̈ + ́
  (0x03B0'i32, [0x03C5'i32, 0x0308'i32, 0x0301'i32], 3), # ΰ → υ + ̈ + ́
  (0x0587'i32, [0x0565'i32, 0x0582'i32, 0'i32], 2), # և → եւ
  (0x1E96'i32, [0x0068'i32, 0x0331'i32, 0'i32], 2), # ẖ → h + macron below
  (0x1E97'i32, [0x0074'i32, 0x0308'i32, 0'i32], 2), # ẗ → t + diaeresis
  (0x1E98'i32, [0x0077'i32, 0x030A'i32, 0'i32], 2), # ẘ → w + ring above
  (0x1E99'i32, [0x0079'i32, 0x030A'i32, 0'i32], 2), # ẙ → y + ring above
  (0x1E9A'i32, [0x0061'i32, 0x02BE'i32, 0'i32], 2), # ẚ → a + right half ring
  (0x1E9E'i32, [0x0073'i32, 0x0073'i32, 0'i32], 2), # ẞ → ss
  (0x1F50'i32, [0x03C5'i32, 0x0313'i32, 0'i32], 2), # ὐ → υ + comma above
  (0xFB00'i32, [0x0066'i32, 0x0066'i32, 0'i32], 2), # ﬀ → ff
  (0xFB01'i32, [0x0066'i32, 0x0069'i32, 0'i32], 2), # ﬁ → fi
  (0xFB02'i32, [0x0066'i32, 0x006C'i32, 0'i32], 2), # ﬂ → fl
  (0xFB03'i32, [0x0066'i32, 0x0066'i32, 0x0069'i32], 3), # ﬃ → ffi
  (0xFB04'i32, [0x0066'i32, 0x0066'i32, 0x006C'i32], 3), # ﬄ → ffl
  (0xFB05'i32, [0x0073'i32, 0x0074'i32, 0'i32], 2), # ﬅ → st
  (0xFB06'i32, [0x0073'i32, 0x0074'i32, 0'i32], 2), # ﬆ → st
]

const AllMultiCharFoldSources*: array[29, (int32, int32)] = [
  ## Every character whose full case fold is more than one character
  ## (CaseFolding.txt status F), as ranges: the 104 Oniguruma's parser splits
  ## a ``(?i)`` class on, ``[ᾀ]`` into ``[ᾀ]|ἀι``.  [MultiCharFolds] holds
  ## the ones the matcher expands.  tests/test_unicode_data.nim holds this
  ## list to ``unicodedb``, and [MultiCharFolds]' sources inside it.
  (0x00DF'i32, 0x00DF'i32), # ß
  (0x0130'i32, 0x0130'i32), # İ
  (0x0149'i32, 0x0149'i32), # ŉ
  (0x01F0'i32, 0x01F0'i32), # ǰ
  (0x0390'i32, 0x0390'i32), # ΐ
  (0x03B0'i32, 0x03B0'i32), # ΰ
  (0x0587'i32, 0x0587'i32), # և
  (0x1E96'i32, 0x1E9A'i32), # ẖ..ẚ
  (0x1E9E'i32, 0x1E9E'i32), # ẞ
  (0x1F50'i32, 0x1F50'i32), # ὐ
  (0x1F52'i32, 0x1F52'i32), # ὒ
  (0x1F54'i32, 0x1F54'i32), # ὔ
  (0x1F56'i32, 0x1F56'i32), # ὖ
  (0x1F80'i32, 0x1FAF'i32), # ᾀ..ᾯ
  (0x1FB2'i32, 0x1FB4'i32), # ᾲ..ᾴ
  (0x1FB6'i32, 0x1FB7'i32), # ᾶ ᾷ
  (0x1FBC'i32, 0x1FBC'i32), # ᾼ
  (0x1FC2'i32, 0x1FC4'i32), # ῂ..ῄ
  (0x1FC6'i32, 0x1FC7'i32), # ῆ ῇ
  (0x1FCC'i32, 0x1FCC'i32), # ῌ
  (0x1FD2'i32, 0x1FD3'i32), # ῒ ΐ
  (0x1FD6'i32, 0x1FD7'i32), # ῖ ῗ
  (0x1FE2'i32, 0x1FE4'i32), # ῢ..ῤ
  (0x1FE6'i32, 0x1FE7'i32), # ῦ ῧ
  (0x1FF2'i32, 0x1FF4'i32), # ῲ..ῴ
  (0x1FF6'i32, 0x1FF7'i32), # ῶ ῷ
  (0x1FFC'i32, 0x1FFC'i32), # ῼ
  (0xFB00'i32, 0xFB06'i32), # ﬀ..ﬆ
  (0xFB13'i32, 0xFB17'i32), # ﬓ..ﬗ
]

const FoldSourcesAlone* = block:
  ## The [AllMultiCharFoldSources] no other character shares a fold with
  ## (``ﬁ``, ``ŉ``, ``ﬓ``, ``ὒ``; not ``ß``, which ``ẞ`` shares).  Read from
  ## the simple folds: for a fold source those are shared by exactly the
  ## characters sharing its full fold (tests/test_unicode_data.nim).
  var cps: set[uint16]
  for (first, last) in AllMultiCharFoldSources:
    for cp in first .. last:
      doAssert cp <= 0xFFFF, "a fold source above the BMP"
      var n = 0
      for _ in resolveCaseFold(Rune(cp)):
        inc n
      if n == 1:
        cps.incl uint16(cp)
  cps

proc foldSourceAlone*(r: Rune): bool {.inline.} =
  ## Whether ``r`` folds to several characters and no other character folds
  ## as it does.  Oniguruma unravels a ``(?i)`` ``r`` inside a look-behind
  ## into ``r``'s own bytes, and any other fold source into a class of the
  ## characters sharing its fold (``unravel_cf_look_behind_add``).
  let cp = int32(r)
  cp >= 0 and cp <= 0xFFFF and uint16(cp) in FoldSourcesAlone

const FoldSources* = block:
  ## [AllMultiCharFoldSources] as one set, for a one-test [foldSource].
  var cps: set[uint16]
  for (first, last) in AllMultiCharFoldSources:
    for cp in first .. last:
      doAssert cp <= 0xFFFF, "a fold source above the BMP"
      cps.incl uint16(cp)
  cps

proc foldSource*(r: Rune): bool {.inline.} =
  ## Whether ``r`` folds to several characters (CaseFolding.txt status F).
  let cp = int32(r)
  cp >= 0 and cp <= 0xFFFF and uint16(cp) in FoldSources

proc foldsOneForOne(flags: RegexFlags): bool {.inline.} =
  ## Whether ``flags`` fold above U+007F one character for one
  ## (``rfSimpleCaseFold``): every [foldSource] matches itself alone there.
  foldsAboveAscii(flags) and rfSimpleCaseFold in flags

proc spelledAlone*(r: Rune, flags: RegexFlags): bool {.inline.} =
  ## Whether a ``(?i)`` pattern character ``r`` matches its own bytes and
  ## nothing else under ``flags``: any [foldSource] folded one for one
  ## (``rfSimpleCaseFold``).  Oniguruma without
  ## ``INTERNAL_ONIGENC_CASE_FOLD_MULTI_CHAR`` drops the S mappings of
  ## CaseFolding.txt with the F ones, and those pair fold sources only
  ## (``ß`` and ``ẞ``, ``ᾳ`` and ``ᾼ``), so every fold source stays a plain
  ## string there (``unravel_case_fold_string``).  The matcher reads it so
  ## (``fold_unravel.behindSpelled``, ``caseInsensitiveMatch``); the search
  ## hints and the length bounds take it as unfolded.
  foldsOneForOne(flags) and foldSource(r)

const MultiCharFoldStarts* = block:
  ## The code points a fold expansion can begin with.  Hot-path lookups reject
  ## through this first: one set test instead of a walk of the table.
  ## ``unicode_utils.MultiCharFoldLeadMasks`` answers per subject byte, folds
  ## included.
  var cps: set[uint16]
  for f in MultiCharFolds:
    cps.incl(uint16(f.expansion[0]))
  cps

const MultiCharFoldSources* = block:
  ## The characters that have a multi-character fold at all.  Same purpose as
  ## [MultiCharFoldStarts], for the forward direction.
  var cps: set[uint16]
  for f in MultiCharFolds:
    cps.incl(uint16(f.source))
  cps

proc hasMultiCharFold*(r: Rune): bool {.inline.} =
  ## Whether ``r`` folds to more than one character.
  let cp = int32(r)
  cp >= 0 and cp <= 0xFFFF and uint16(cp) in MultiCharFoldSources

proc leafBehind*(node: Node): bool {.inline.} =
  ## Whether literal ``node`` sits in a look-behind body; see ``runBehind``.
  if node.kind == nkLiteral: node.literalBehind else: node.escapedBehind

proc canStartFoldExpansion*(r: Rune): bool {.inline.} =
  ## Whether a multi-character fold expansion can begin with ``r``.
  let cp = int32(r)
  cp >= 0 and cp <= 0xFFFF and uint16(cp) in MultiCharFoldStarts

func asciiLowerCp(cp: int32): int32 {.inline.} =
  if cp >= ord('A') and cp <= ord('Z'):
    cp + 32
  else:
    cp

proc isMultiCharFoldPairStart*(r1, r2: Rune): bool =
  ## Whether ``r1`` and ``r2``, in that order, start some multi-character fold
  ## expansion — so one subject character can match them both (``ss`` ← ß).
  let c1 = asciiLowerCp(int32(r1))
  let c2 = asciiLowerCp(int32(r2))
  # Reject the common character with one set test instead of a table walk.
  if not canStartFoldExpansion(Rune(c1)):
    return false
  for f in MultiCharFolds:
    if f.expansion[0] == c1 and f.expansion[1] == c2:
      return true
  false

proc readLeadBytes*(cp: int32): set[uint8] =
  ## For a non-ASCII ``cp``: every byte that leads a sequence the matcher
  ## reads as it.  Its own lead byte, and those of its overlong forms, which
  ## [decodeAt] does not refuse (``\xE0\x85\xBF`` is ``ſ``).  ``leafgate``
  ## holds it to [decodeAt]'s reading.
  result.incl utf8LeadByte(cp)
  if cp < 0x800:
    result.incl 0xE0'u8
  if cp < 0x10000:
    result.incl 0xF0'u8

const FoldExpansionKin = block:
  ## Every character sharing a simple case fold with a character of some
  ## [MultiCharFolds] expansion: ``ι``, ``Ι`` and the combining marks for
  ## ``ΐ``.  A ``(?i)`` pattern character among them may be matched together
  ## with the one before or after it by one subject character.
  var cps: set[uint16]
  for f in MultiCharFolds:
    for j in 0 ..< f.len:
      for v in resolveCaseFold(Rune(f.expansion[j])):
        doAssert int32(v) <= 0xFFFF, "a fold expansion above the BMP"
        cps.incl uint16(v)
  cps

proc foldsPlainly*(r: Rune): bool =
  ## Whether a ``(?i)`` pattern character ``r`` past ASCII matches exactly
  ## the characters sharing its simple case fold, under flags that fold past
  ## ASCII: none of them is ASCII (``K`` and ``k``), folds to several
  ## characters (``ẞ``, which shares ``ß``'s fold), or shares a fold with a
  ## character of an expansion ([FoldExpansionKin]), each of which the
  ## matcher also reads a run of characters against.  The subject spells
  ## each of them in any way [decodeAt] reads as it ([foldClassLeads]).
  if int32(r) < 0x80:
    return false
  for v in resolveCaseFold(r):
    let cp = int32(v)
    if cp < 0x80 or foldSource(v) or cp <= 0xFFFF and uint16(cp) in FoldExpansionKin:
      return false
  true

proc foldClassLeads*(r: Rune): set[uint8] =
  ## For a [foldsPlainly] ``r``: every byte that leads a subject character
  ## it matches under ``(?i)`` ([readLeadBytes]).
  for v in resolveCaseFold(r):
    result.incl readLeadBytes(int32(v))

const
  LongSLeads = readLeadBytes(0x017F) ## ``ſ``, which folds with ``s``.
  KelvinSignLeads = readLeadBytes(0x212A) ## ``K``, which folds with ``k``.

proc foldPairSourceLeads*(r1, r2: Rune): set[uint8] =
  ## For an ASCII ``r1``: the bytes leading the characters whose
  ## multi-character fold may start with ``r1`` and ``r2`` ([readLeadBytes]:
  ## 0xEF and 0xF0 for ``fi``, from ``ﬁ``), one of which matches both at
  ## once.  An ASCII ``r2`` is compared by its case alone.  A non-ASCII
  ## one may fold with an ASCII second character (``ſ`` with ``s``, as in
  ## ``sſ`` against ``ß``), so every fold ``r1`` starts counts for it.  Empty
  ## where none does, and for a non-ASCII ``r1``.  ``leafgate`` holds this to
  ## every pair spelling the matcher compares equal to an expansion.
  let c1 = asciiLowerCp(int32(r1))
  if c1 >= 0x80 or not canStartFoldExpansion(Rune(c1)):
    return
  let anySecond = int32(r2) >= 0x80
  let c2 = asciiLowerCp(int32(r2))
  for f in MultiCharFolds:
    if f.expansion[0] == c1 and (anySecond or f.expansion[1] == c2):
      result.incl readLeadBytes(f.source)

const WidestUsefulHint = 255
  ## Above this many bytes a hint skips too little to pay for its per-position
  ## test. Only the full set is excluded: one load and bit test per byte is
  ## still cheaper than the walk it saves on rejected bytes.

proc byteSetInfo(bs: set[uint8]): FirstCharInfo =
  if bs.card == 0:
    FirstCharInfo(kind: fcNone)
  elif bs.card > WidestUsefulHint:
    FirstCharInfo(kind: fcNone)
  elif bs.card == 1:
    var b: uint8
    for v in bs:
      b = v
    FirstCharInfo(kind: fcByte, byte: b)
  else:
    byteSetHint(bs)

proc firstCharFromRune(cp: int32, flags: RegexFlags): FirstCharInfo =
  ## Build a FirstCharInfo from a code point, handling both ASCII and non-ASCII.
  if cp < 128:
    let b = uint8(cp)
    if rfIgnoreCase in flags:
      # Built here rather than through [byteSetInfo]: its ``card`` is a
      # libgcc call, and a ``(?i)`` keyword list asks it once a branch.
      let lower = b or 0x20'u8
      if lower < uint8('a') or lower > uint8('z'):
        return FirstCharInfo(kind: fcByte, byte: b)
      let upper = lower - 32
      if hasNonAsciiFoldEquiv(cp) and foldsAboveAscii(flags):
        # ``ſ`` (U+017F) folds with ``s``, ``K`` (U+212A) with ``k``; the
        # fold classes ``leafgate`` holds to these two.
        let other = if lower == uint8('s'): LongSLeads else: KelvinSignLeads
        return FirstCharInfo(kind: fcByteSet, bytes: {upper, lower} + other)
      FirstCharInfo(
        kind: fcByteSet, bytes: {upper, lower}, pair: [upper, lower], pairOk: true
      )
    else:
      # [byteSetInfo] would ask ``card``, a libgcc call without ``-mpopcnt``,
      # what one byte already answers.
      FirstCharInfo(kind: fcByte, byte: b)
  elif rfIgnoreCase in flags and not spelledAlone(Rune(cp), flags):
    # Case-insensitive non-ASCII: the lead bytes of its fold class where it
    # matches that class alone (``(?i)ш``: ``[\xD0\xD1\xE0\xF0]``, the
    # overlong forms too).  Else no hint: a character past ASCII may stand for
    # an ASCII one (``K``), or a fold may span characters (``ß``).
    if foldsAboveAscii(flags) and foldsPlainly(Rune(cp)):
      # Three bytes or more below U+0800 (its own lead, ``\xE0`` and
      # ``\xF0``), where [byteSetInfo] would only ask ``card``, a libgcc
      # call.  Above, a class of one lead byte has two (``(?i)ạ``:
      # ``[\xE1\xF0]``), which [byteSetHint] reads as a pair.
      if cp < 0x800:
        FirstCharInfo(kind: fcByteSet, bytes: foldClassLeads(Rune(cp)))
      else:
        byteSetInfo(foldClassLeads(Rune(cp)))
    else:
      FirstCharInfo(kind: fcNone)
  else:
    # Non-ASCII case-sensitive: use the UTF-8 lead byte for fast skip
    FirstCharInfo(kind: fcByte, byte: utf8LeadByte(cp))

proc charTypeBytes(ct: CharTypeKind): set[uint8] =
  ## Bytes a character type can start with, or ``{}`` when it can start
  ## with anything.  Always the widest (Unicode) reading: the ASCII-only
  ## flags can be switched on at match time and only ever shrink the set, so
  ## a superset stays sound.  [leafLeadBytes] reads it away from the match
  ## start too.
  case ct
  of ctWord:
    # ``\w`` and ``\W`` test the decoded code point directly instead of
    # going through a class's containers, so a one-byte character above
    # U+007F reaches them: U+00FE is a letter, and the byte 0xFE is it.
    WordAsciiBytes + NonAsciiBytes
  of ctNotWord:
    NotWordAsciiBytes + NonAsciiBytes
  of ctDigit:
    DigitAsciiBytes + ClassLeadBytes
  of ctNotDigit:
    NotDigitAsciiBytes + NonAsciiBytes
  of ctSpace:
    SpaceAsciiBytes + ClassLeadBytes
  of ctNotSpace:
    NotSpaceAsciiBytes + NonAsciiBytes
  of ctHexDigit:
    # Every hex digit is below U+0080, and only a one-byte character is
    # looked up against those, so no lead byte can start one.
    XdigitAsciiBytes
  of ctNotHexDigit:
    NotXdigitAsciiBytes + NonAsciiBytes
  of ctNotNewline:
    (AllAsciiBytes - {0x0A'u8}) + NonAsciiBytes
  of ctNewlineSeq:
    # U+0085 and U+2028/U+2029 are also line separators, and a malformed byte
    # can decode straight to one of them.
    {0x0A'u8, 0x0B'u8, 0x0C'u8, 0x0D'u8} + NonAsciiBytes
  of ctDot, ctAnyChar, ctGraphemeCluster:
    {} # `.` follows (?m) at match time, the other two match anything

proc posixBytes(cls: PosixClassName): set[uint8] =
  ## ASCII members of a POSIX class.  ``matchPosixClass`` agrees with the
  ## table below U+0080 whatever the ASCII-restriction flags say.
  case cls
  of pcAlnum:
    asciiBytes(acAlnum, true)
  of pcAlpha:
    asciiBytes(acAlpha, true)
  of pcAscii:
    AllAsciiBytes
  of pcBlank:
    asciiBytes(acBlank, true)
  of pcCntrl:
    asciiBytes(acCntrl, true)
  of pcDigit:
    DigitAsciiBytes
  of pcGraph:
    asciiBytes(acGraph, true)
  of pcLower:
    asciiBytes(acLower, true)
  of pcPrint:
    asciiBytes(acPrint, true)
  of pcPunct:
    asciiBytes(acPunct, true)
  of pcSpace:
    SpaceAsciiBytes
  of pcUpper:
    asciiBytes(acUpper, true)
  of pcXdigit:
    XdigitAsciiBytes
  of pcWord:
    WordAsciiBytes

const SKFoldBytes = {uint8('s'), uint8('S'), uint8('k'), uint8('K')}
  ## The only ASCII letters a non-ASCII rune folds to: ſ (U+017F) → s and
  ## K (U+212A) → k.

proc posixAsciiOnly(cls: PosixClassName): bool {.inline.} =
  ## Whether the POSIX class has no member above U+007F whatever the flags
  ## say: ``[:xdigit:]`` is ASCII in Oniguruma's Unicode tables too.
  cls in {pcAscii, pcXdigit}

proc propAsciiOnly(p: UniProp): bool =
  ## Whether the property ``p`` has no member above U+007F whatever the flags
  ## say -- ``\p{ASCII}``, ``\p{XDigit}``, ``\p{AHex}`` -- the ones Oniguruma
  ## builds as a class of one-byte members.  An ASCII restriction only ever
  ## narrows a property, so it changes nothing here.
  case p.kind
  of upAscii:
    true
  of upPosix:
    posixAsciiOnly(p.posixCls)
  of upRanges:
    # Sorted ranges: the last one ends highest.
    p.rangeLast > p.rangeFirst and PropertyRanges[p.rangeLast - 1][1] < 0x80
  else:
    false

proc classAsciiMatches*(
    node: Node, ascii: var set[uint8], nonAscii, predicate: var bool
): bool =
  ## Compute the ASCII bytes the class's atoms match *without* case folding,
  ## whether it can reach beyond ASCII, and whether it uses a predicate atom
  ## (``\w`` / POSIX).  Below U+0080 the atoms read the same whatever the
  ## ASCII-restriction flags say, so the byte set is exact — which is what
  ## lets a negated class complement it and the matcher use it directly.
  ## Returns false when an atom is out of reach (``\p{...}``, nesting,
  ## intersection).
  ascii = {}
  nonAscii = false
  predicate = false
  for atom in node.atoms:
    case atom.kind
    of ccLiteral:
      let cp = int32(atom.rune)
      if cp < 128:
        ascii.incl(uint8(cp))
      else:
        nonAscii = true
    of ccRange:
      let lo = int32(atom.rangeFrom)
      let hi = int32(atom.rangeTo)
      if hi >= 128:
        nonAscii = true
      # A range written across the ASCII boundary fills the byte container up
      # to 0xFF, not to 0x7F, so ``[a-ÿ]`` accepts a stray ``0xFF`` byte.
      let top =
        if lo < 128:
          min(hi, 255)
        else:
          min(hi, 127)
      for c in max(lo, 0) .. top:
        ascii.incl(uint8(c))
    of ccCharType:
      predicate = true
      case atom.charType
      of ctDot, ctAnyChar, ctGraphemeCluster:
        # These accept anything, so no byte set describes them.  Returning
        # false is the only safe answer: ``ascii`` is an *under*-approximation
        # that the negated branch complements, and widening it here would make
        # ``[^.]`` claim it cannot start with an ASCII byte.
        return false
      else:
        let bs = charTypeBytes(atom.charType)
        ascii = ascii + (bs * AllAsciiBytes)
        if (bs - AllAsciiBytes).card > 0:
          nonAscii = true
    of ccPosix:
      ascii = ascii + posixBytes(atom.posixClass)
      # The POSIX classes are Unicode-aware outside ASCII, but for two.
      if not posixAsciiOnly(atom.posixClass):
        nonAscii = true
      predicate = true
    of ccNegPosix:
      ascii = ascii + (AllAsciiBytes - posixBytes(atom.posixClass))
      nonAscii = true
      predicate = true
    else:
      return false
  true

proc classCrossesAsciiBoundary*(node: Node): bool =
  ## Whether an atom of ``node`` is a range written from below U+0080 to at or
  ## above it -- the one shape that lets a stray byte above 0x7F match the
  ## class as a one-byte character, read the way [classHasByte] reads it.
  for atom in node.atoms:
    if atom.kind == ccRange and int32(atom.rangeFrom) < 0x80 and
        int32(atom.rangeTo) >= 0x80:
      return true
  false

proc atomsReachNonAscii*(atoms: seq[CcAtom], negCover = false): bool {.gcsafe.}

proc atomsCoverNonAscii(atoms: seq[CcAtom]): bool =
  ## Whether ``atoms`` provably hold every character at or above U+0080, so
  ## that a negation of them holds ASCII members alone: ``\p{^ASCII}``,
  ## ``[:^ascii:]``, ``\x80-\x{10FFFF}``.  False where unsure.
  for atom in atoms:
    case atom.kind
    of ccRange:
      if int32(atom.rangeFrom) <= 0x80 and int32(atom.rangeTo) >= 0x10FFFF:
        return true
    of ccNegPosix:
      if posixAsciiOnly(atom.posixClass):
        return true
    of ccNegUnicodeProp:
      if propAsciiOnly(atom.prop):
        return true
    of ccNestedClass:
      if atom.nestedNegated and not atomsReachNonAscii(
        atom.nestedAtoms, negCover = true
      ):
        return true
    else:
      discard
  false

proc atomsReachNonAscii*(atoms: seq[CcAtom], negCover = false): bool {.gcsafe.} =
  ## Whether a member of ``atoms`` can be a character at or above U+0080.
  ## Only answers false when every atom is provably ASCII-only, so
  ## [classFirstChar] dropping the lead bytes on that answer stays a superset.
  ##
  ## A negated nested class or intersection side reaches past ASCII unless
  ## ``negCover`` and its atoms hold every character there
  ## ([atomsCoverNonAscii]): ``[^\p{^ASCII}]`` has ASCII members only, but
  ## it still takes a stray byte above 0x7F, as in Oniguruma, so only a
  ## width may read it as ASCII, not a byte map.
  template negReaches(neg: bool, inner: seq[CcAtom]): bool =
    if neg:
      not negCover or not atomsCoverNonAscii(inner)
    else:
      atomsReachNonAscii(inner, negCover)

  for atom in atoms:
    case atom.kind
    of ccLiteral:
      if int32(atom.rune) >= 0x80:
        return true
    of ccRange:
      if int32(atom.rangeTo) >= 0x80:
        return true
    of ccCharType:
      case atom.charType
      of ctDot, ctAnyChar, ctGraphemeCluster:
        return true
      else:
        # As [charTypeBytes] reads it: high bytes in the set mean the type
        # accepts characters above U+007F.
        if (charTypeBytes(atom.charType) - AllAsciiBytes).card > 0:
          return true
    of ccNestedClass:
      # A negated class accepts everything it does not list, high characters
      # included.
      if negReaches(atom.nestedNegated, atom.nestedAtoms):
        return true
    of ccIntersection:
      # The intersection is a subset of both sides, so it can only reach above
      # U+007F when both sides do.
      let left = negReaches(atom.interLeftNeg, atom.interLeft)
      let right = negReaches(atom.interRightNeg, atom.interRight)
      if left and right:
        return true
    of ccPosix:
      if not posixAsciiOnly(atom.posixClass):
        return true
    of ccUnicodeProp:
      if not propAsciiOnly(atom.prop):
        return true
    of ccNegPosix, ccNegUnicodeProp:
      # The complement of a class holds characters above U+007F, and the
      # Unicode-aware classes do too.
      return true
  false

proc highLeadBytes(atoms: seq[CcAtom]): set[uint8] =
  ## The bytes a character above U+007F that a member of ``atoms`` matches
  ## can begin with, case folding aside: a literal's or a range's own lead
  ## bytes and those of their overlong forms ([readLeadBytes]), and
  ## [ClassLeadBytes] for any other atom that reaches past ASCII.  A lead
  ## byte fixes the high bits of what [decodeAt] reads (it checks no
  ## continuation byte), so the lead bytes of a range's ends bound every
  ## lead between them.  Read only for a class that is not negated: a stray
  ## byte above 0x7F reaches no member ([codeIsClassifiable]), and a range
  ## written across the ASCII boundary takes such bytes in the ASCII set.
  ## Over the GREP corpus ``[α-ω]+`` took 157 ms by ``\xC2``..``\xF4`` where
  ## ``(?:α|β|γ)`` took 25 (notes/GREP_WORKLOAD.md §2.4).
  for atom in atoms:
    case atom.kind
    of ccLiteral:
      let cp = int32(atom.rune)
      if cp >= 0x80:
        result.incl readLeadBytes(cp)
    of ccRange:
      let hi = int32(atom.rangeTo)
      if hi >= 0x80:
        let lo = max(int32(atom.rangeFrom), 0x80'i32)
        result = result + {utf8LeadByte(lo) .. utf8LeadByte(hi)} + readLeadBytes(lo)
    of ccNestedClass:
      if atom.nestedNegated:
        return ClassLeadBytes
      result = result + highLeadBytes(atom.nestedAtoms)
    of ccIntersection:
      # A member of both sides, so of either side's leads.
      let left =
        if atom.interLeftNeg:
          ClassLeadBytes
        else:
          highLeadBytes(atom.interLeft)
      let right =
        if atom.interRightNeg:
          ClassLeadBytes
        else:
          highLeadBytes(atom.interRight)
      result = result + left * right
    of ccCharType:
      # As [atomsReachNonAscii] reads a type.
      case atom.charType
      of ctDot, ctAnyChar, ctGraphemeCluster:
        return ClassLeadBytes
      else:
        if charTypeBytes(atom.charType) - AllAsciiBytes != {}:
          return ClassLeadBytes
    of ccPosix:
      if not posixAsciiOnly(atom.posixClass):
        return ClassLeadBytes
    of ccUnicodeProp:
      if not propAsciiOnly(atom.prop):
        return ClassLeadBytes
    of ccNegPosix, ccNegUnicodeProp:
      return ClassLeadBytes

proc classLeadBytes(node: Node, flags: RegexFlags): set[uint8] =
  ## Lead bytes a character class can start with — always a superset of the
  ## truth, so the scan never skips a position the class could match.  ``{}``
  ## where it gives up.  [leafLeadBytes] reads it away from the match start
  ## too.
  var matched: set[uint8]
  var nonAscii, predicate: bool
  if not classAsciiMatches(node, matched, nonAscii, predicate):
    # What the shape reader gives up on -- a ``\p{...}``, a nested class, an
    # intersection -- ``asciiSet`` still answers below U+0080, exact and
    # before negation; above U+007F it says nothing, so the high bytes come
    # from the atoms.  ``rfIgnoreCase`` is out for [classBitmapAnswers]'s
    # reason: the set is built without folding.
    if not node.asciiSetOk or rfIgnoreCase in flags:
      return {}
    if node.negated:
      return (AllAsciiBytes - node.asciiSet) + NonAsciiBytes
    # A range across the ASCII boundary accepts stray bytes up to its end
    # ([classHasByte]), so take every high byte: the lead bytes alone would
    # drop 0x80..0xC1 and 0xF5..0xFF and the scan would skip a position the
    # class matches.  When no atom reaches U+0080 at all -- ``[[a-c][x-z]]``,
    # ``[a-z&&[^aeiou]]`` -- the ASCII set is the whole truth, and adding the
    # lead bytes would leave a hint that refuses nothing on a UTF-8 subject.
    let high =
      if classCrossesAsciiBoundary(node):
        NonAsciiBytes
      else:
        highLeadBytes(node.atoms)
    return node.asciiSet + high
  if node.negated:
    # ``matched`` is exact below U+0080 and case folding only ever adds to
    # it, so its complement is a superset of what the negated class accepts.
    # Every byte above 0x7F stays in: a one-byte character above U+007F
    # reaches no container, so it misses every member and the negation lets
    # it through.
    return (AllAsciiBytes - matched) + NonAsciiBytes
  var ascii = matched
  if rfIgnoreCase in flags:
    if predicate or nonAscii:
      # A fold variant of an ASCII byte can satisfy a predicate the byte
      # itself does not ((?iW:[[:^word:]]) matching "s" through ſ), and a
      # non-ASCII member can expand to arbitrary ASCII.  Give up.
      return {}
    for b in matched:
      ascii = ascii + asciiFoldBytes(b)
    ascii = ascii + SKFoldBytes
    # ſ and K are the only characters above U+007F that fold onto an ASCII
    # member, and both are multi-byte.  No member expands to several
    # characters: every fold source is above U+007F and shares its simple
    # fold with nothing below (``leafgate``'s static check).
    return ascii + ClassLeadBytes
  if nonAscii:
    ascii = ascii + highLeadBytes(node.atoms)
  # Every member is ASCII, and only a one-byte character is looked up against
  # them (``codeIsClassifiable``), so the ASCII set is the whole hint.
  ascii

proc classFirstChar(node: Node, flags: RegexFlags): FirstCharInfo =
  ## [classLeadBytes] as the first-byte scan reads it, marked ``classLeads``
  ## where its lead bytes are narrowed to its members', and then a set even
  ## of one.
  let bs = classLeadBytes(node, flags)
  result = byteSetInfo(bs)
  if narrowedLeads(bs):
    if result.kind == fcByte:
      result = byteSetHint(bs)
    result.classLeads = true

proc leafLeadBytes*(node: Node, flags: RegexFlags): set[uint8] =
  ## The bytes a character the class or type ``node`` matches can begin with,
  ## wherever it stands, or ``{}`` where nothing is known.  The required
  ## literal reads it at every position, not only where a match starts, so
  ## [classLeadBytes] and [charTypeBytes] must not narrow it to what is true
  ## at the start alone.
  case node.kind
  of nkCharClass:
    classLeadBytes(node, flags)
  of nkCharType:
    charTypeBytes(node.charType)
  else:
    {}

type FirstCharCache* = TableRef[(uint, RegexFlags), FirstCharInfo]
  ## Memo for ``extractFirstChar``, keyed by node identity and the flags it
  ## was asked under.  The analysis is a pure function of those two, and one
  ## caller -- the compiler annotating every alternative of every alternation
  ## -- asks about overlapping subtrees: without the memo a chain of nested
  ## alternations re-walks everything below it once per level.

proc isInvertedRange*(quantMin, quantMax: int): bool {.inline.} =
  ## Whether ``{quantMin,quantMax}`` is inverted (bounded ``m < n``).
  ## ``normaliseInvertedRanges`` swaps these at compile time, so only the
  ## passes that run before it need [effectiveQuantBounds]; everything
  ## downstream -- the analyses and the matcher -- may assume ``min <= max``.
  quantMax >= 0 and quantMin > quantMax

proc effectiveQuantBounds*(quantMin, quantMax: int): tuple[lo, hi: int] {.inline.} =
  ## Bounds after the inverted-range swap (``{2,0}`` like ``{0,2}``).
  if isInvertedRange(quantMin, quantMax):
    (quantMax, quantMin)
  else:
    (quantMin, quantMax)

type ReduceAction* = enum
  ## Oniguruma's ``ReduceType``: what a repeat of a repeat becomes, by
  ## [ReduceTable].
  raAsIs ## leave the pair as it stands
  raDel ## the outer repeat becomes the inner one
  raStar ## the pair becomes ``*``
  raPlus ## the pair becomes ``+``
  raLazyStar ## the pair becomes ``*?``
  raLazyOpt ## the pair becomes ``??``
  raPlusLazyOpt ## the pair becomes ``(?:X+)??``

proc isOneRepeat*(node: Node): bool {.inline.} =
  ## Whether ``node`` is ``X{1}``, lazy ``X{1,1}?`` too: a repeat
  ## Oniguruma's parser drops (``x{1,1} ==> x``).
  node.kind == nkQuantifier and node.quantMin == 1 and node.quantMax == 1

proc quantTypeNum*(lo, hi: int, greedy: bool): int {.inline.} =
  ## Oniguruma's ``quantifier_type_num``: which of the six popular spellings
  ## a repeat of ``{lo,hi}`` is -- ``?`` 0, ``*`` 1, ``+`` 2, ``??`` 3,
  ## ``*?`` 4, ``+?`` 5 -- or -1 for a counted one, which [ReduceTable] has
  ## no row for.  ``hi`` is negative for no upper bound.
  let base = if greedy: 0 else: 3
  if lo == 0 and hi == 1:
    base
  elif lo == 0 and hi < 0:
    base + 1
  elif lo == 1 and hi < 0:
    base + 2
  else:
    -1

const ReduceTable*: array[6, array[6, ReduceAction]] = [
  # Oniguruma's ``ReduceTypeTable``, transcribed. Indexed ``[inner][outer]``,
  # both by [quantTypeNum].  The parser reads it to see a repeat as
  # Oniguruma's parser leaves it, the compiler to rewrite one.
  [raDel, raStar, raStar, raLazyOpt, raLazyStar, raAsIs], # inner ``?``
  [raDel, raDel, raDel, raPlusLazyOpt, raPlusLazyOpt, raDel], # inner ``*``
  [raStar, raStar, raDel, raAsIs, raPlusLazyOpt, raDel], # inner ``+``
  [raDel, raLazyStar, raLazyStar, raDel, raLazyStar, raLazyStar], # inner ``??``
  [raDel, raDel, raDel, raDel, raDel, raDel], # inner ``*?``
  [raAsIs, raStar, raPlus, raLazyStar, raLazyStar, raDel], # inner ``+?``
]

proc extractFirstCharUncached(
  node: Node, flags: RegexFlags, cache: FirstCharCache, ahead: bool
): FirstCharInfo {.gcsafe.}

proc extractFirstChar*(
    node: Node, flags: RegexFlags, cache: FirstCharCache = nil
): FirstCharInfo =
  ## Extract optimization hint about the first character/anchor of a pattern.
  ## ``cache``, when given, is consulted and filled as the walk descends.
  ## Runs after ``normaliseInvertedRanges``, so ``quantMin`` reads as written.
  if node == nil:
    return FirstCharInfo(kind: fcNone)
  if cache.isNil:
    return extractFirstCharUncached(node, flags, nil, false)
  # ``hasKey`` then ``[]`` rather than ``getOrDefault``: the latter compares
  # the hit against the default, and ``FirstCharInfo`` is a case object, for
  # which Nim generates no ``==``.
  let key = (cast[uint](node), flags)
  if cache.hasKey(key):
    return cache[key]
  result = extractFirstCharUncached(node, flags, cache, false)
  cache[key] = result

proc extractSearchFirstChar*(node: Node, flags: RegexFlags): FirstCharInfo =
  ## [extractFirstChar], also reading the first byte a positive look-ahead's
  ## body needs, which is a byte of the position the look-ahead is tried at.
  ## Only for the search's start positions: a look-ahead reads past a
  ## look-behind's clip, where ``altFirst`` sees no byte
  ## ([altBranchPossible]), so a branch hint taken from one would pass over a
  ## branch that holds.  Hence no cache, whose hints are ``altFirst``'s.
  if node == nil:
    return FirstCharInfo(kind: fcNone)
  extractFirstCharUncached(node, flags, nil, true)

proc consumesNothing*(node: Node): bool =
  ## Whether ``node`` never consumes a byte, wherever it matches: anchors,
  ## look-arounds (``(*FAIL)`` too), callouts, and groups, repeats and
  ## alternations built of nothing else, or repeated zero times (``a{0}``).
  ## Oniguruma's optimizer reads such a node as length 0 and carries the
  ## exact string after it (``(\b)?f``, ``()f``, ``(?i:)f``), so the scans
  ## look past it to the first byte, as they do past a bare anchor.  False
  ## where unsure (backreferences, calls, conditionals, absent functions);
  ## returns at the first consuming leaf, so it walks little.
  if node == nil:
    return true
  case node.kind
  of nkAnchor, nkLookaround, nkCalloutMax, nkCalloutCount, nkCalloutCmp:
    true
  of nkString:
    node.runes.len == 0
  of nkConcat:
    for child in node.children.view:
      if not consumesNothing(child):
        return false
    true
  of nkAlternation:
    for alt in node.alternatives.view:
      if not consumesNothing(alt):
        return false
    true
  of nkCapture:
    consumesNothing(node.captureBody)
  of nkNamedCapture:
    consumesNothing(node.namedCaptureBody)
  of nkGroup:
    consumesNothing(node.groupBody)
  of nkAtomicGroup:
    consumesNothing(node.atomicBody)
  of nkFlagGroup:
    consumesNothing(node.flagBody)
  of nkQuantifier:
    node.quantMax == 0 or consumesNothing(node.quantBody)
  else:
    false

proc meetFirstChar(seen, info: FirstCharInfo): FirstCharInfo =
  ## ``info`` narrowed by ``seen``, a byte hint a look-ahead states for the
  ## same position: a start needs a byte both allow.  Bytes none could start
  ## with (nothing matches) narrow nothing, and keep ``info``.  So a byte
  ## hint only ever narrows to another byte hint, which ``re`` rests on when
  ## it reads ``firstConsumed`` off the hint without the look-aheads.
  if seen.kind notin {fcByte, fcByteSet} or info.kind notin {fcByte, fcByteSet}:
    return info
  let all = info.toByteSet
  let both = seen.toByteSet * all
  if both == {} or both == all:
    return info
  if (seen.hasClassLeads or info.hasClassLeads) and both * ClassLeadBytes != {}:
    result = byteSetHint(both)
    result.classLeads = true
  else:
    result = byteSetInfo(both)

template joinBranchHints(joined: var FirstCharInfo, count: int, i, hint: untyped) =
  ## Sets ``joined`` to an alternation's hint, from its ``count`` branches'
  ## hints: ``hint``, read with ``i`` set to the branch.  Reads a branch only
  ## while the hint can still be a byte's or an anchor's.
  joined = FirstCharInfo(kind: fcNone)
  block joinBranches:
    if count == 0:
      break joinBranches
    let first = block:
      let i = 0
      hint
    if first.kind notin {fcByte, fcByteSet}:
      joined = first
      for i in 1 ..< count:
        if joined.kind == fcNone:
          break
        joined = mergeFirstChar(joined, hint)
      break joinBranches
    # Bytes from every branch, joined once: [mergeFirstChar] asks ``card``,
    # a libgcc call, twice a branch, and a keyword list has hundreds.
    var bytes = first.toByteSet
    var single = first.kind == fcByte
    var leads = first.hasClassLeads
    for i in 1 ..< count:
      let h = hint
      case h.kind
      of fcByte:
        single = single and h.byte == first.byte
        bytes.incl h.byte
      of fcByteSet:
        single = false
        bytes = bytes + h.bytes
        leads = leads or h.classLeads
      else:
        break joinBranches
    if single:
      joined = first
    else:
      joined = byteSetHint(bytes)
      joined.classLeads = leads

proc emptyBranchFirst(
    node: Node,
    flags: RegexFlags,
    cache: FirstCharCache,
    ahead: bool,
    whole: var FirstCharInfo,
    walked: var bool,
): FirstCharInfo =
  ## For an alternation, bare or in groups, with a branch that consumes
  ## nothing (``(a|(?<=b))``): the bytes its other branches begin with,
  ## or ``fcNone``.  Such a child begins the match with one of them or
  ## matches empty, as an optional child does, and the concat joins it
  ## the same way.  Where it reads the branches but finds no such bytes,
  ## ``walked`` is set and ``whole`` holds the node's own hint, so the
  ## concat reads no branch twice: once a level, a nest of such groups
  ## would take time doubling with its depth.
  walked = false
  var n {.cursor.} = node
  while true:
    case n.kind
    of nkCapture:
      n = n.captureBody
    of nkNamedCapture:
      n = n.namedCaptureBody
    of nkGroup:
      n = n.groupBody
    else:
      break
    if n == nil:
      return FirstCharInfo(kind: fcNone)
  if n.kind != nkAlternation:
    return FirstCharInfo(kind: fcNone)
  # Before any branch's hint: [consumesNothing] stops at the first byte a
  # branch consumes, where a hint reads the whole branch.
  var empty = false
  for alt in n.alternatives.view:
    if consumesNothing(alt):
      empty = true
      break
  if not empty:
    return FirstCharInfo(kind: fcNone)
  var hints = newSeq[FirstCharInfo](n.alternatives.len)
  var bytes: set[uint8]
  var leads = false
  var allBytes = true
  for i, alt in n.alternatives.view:
    hints[i] =
      if ahead:
        extractSearchFirstChar(alt, flags)
      else:
        extractFirstChar(alt, flags, cache)
    if not allBytes or consumesNothing(alt):
      continue
    case hints[i].kind
    of fcByte:
      bytes.incl hints[i].byte
    of fcByteSet:
      bytes = bytes + hints[i].bytes
      leads = leads or hints[i].classLeads
    else:
      allBytes = false
  if not allBytes or bytes == {}:
    walked = true
    joinBranchHints(whole, hints.len, i, hints[i])
    return FirstCharInfo(kind: fcNone)
  result = byteSetHint(bytes)
  if result.kind == fcByteSet:
    result.classLeads = leads

proc extractFirstCharUncached(
    node: Node, flags: RegexFlags, cache: FirstCharCache, ahead: bool
): FirstCharInfo =
  template sub(n: Node, f: RegexFlags): FirstCharInfo =
    # The walk that reads look-aheads never reaches the cache.
    if ahead:
      extractSearchFirstChar(n, f)
    else:
      extractFirstChar(n, f, cache)

  case node.kind
  of nkAnchor:
    case node.anchor
    of akStringBegin:
      FirstCharInfo(kind: fcAnchorStart)
    of akLineBegin:
      FirstCharInfo(kind: fcLineStart)
    else:
      FirstCharInfo(kind: fcNone)
  of nkLiteral:
    firstCharFromRune(int32(node.rune), flags)
  of nkEscapedLiteral:
    firstCharFromRune(int32(node.escapedRune), flags)
  of nkString:
    if node.runes.len > 0:
      let info = firstCharFromRune(int32(node.runes[0]), flags)
      # A character can match the first two at once (``ﬁ`` for ``fi``), where
      # multi-character folds apply: under ``(?i)``, but not ``(?I)`` or
      # ``rfSimpleCaseFold``.
      if foldsMultiChar(flags) and info.kind == fcByteSet and node.runes.len >= 2:
        let leads = foldPairSourceLeads(node.runes[0], node.runes[1])
        if leads != {}:
          # A letter's case pair and a non-ASCII lead at least: three bytes or
          # more, so no ``pair``, and no [byteSetInfo] (``card``, a libgcc
          # call, once a branch of a ``(?i)`` keyword list).
          return FirstCharInfo(kind: fcByteSet, bytes: info.bytes + leads)
      info
    else:
      FirstCharInfo(kind: fcNone)
  of nkConcat:
    var currentFlags = flags
    var lineStart = false
    # What the look-aheads before the first consuming child ask of the byte
    # the match starts on (``ahead`` only).  It waits for that child's own
    # hint to narrow, and answers alone where the child states none.
    var seen = FirstCharInfo(kind: fcNone)
    # The bytes the optional children before the first required one begin
    # with (``-?\d``): the match begins with one of them or with the required
    # child's.  Joined as the alternation arm joins its branches.
    var optional = false
    var optBytes: set[uint8]
    var optSingle = true
    var optLeads = false
    # What the look-aheads past the optional children ask of the byte they
    # stand on (``ahead`` only).  Where every optional child matched empty,
    # that is the byte the match starts on, so it joins ``optBytes`` the way
    # a required child's hint does: ``\s*(?=[(<])`` starts on a space, ``(``
    # or ``<``.  It narrows the next consuming child's hint first, so the
    # result stays within the hint read without the look-aheads.
    var optAhead = FirstCharInfo(kind: fcNone)
    template addOptional(h: FirstCharInfo) =
      case h.kind
      of fcByte:
        optSingle = optSingle and (not optional or h.byte in optBytes)
        optBytes.incl h.byte
      else:
        optSingle = false
        optBytes = optBytes + h.bytes
        optLeads = optLeads or h.classLeads
      optional = true

    # A child's own hint, where [emptyBranchFirst] already read it.
    var whole = FirstCharInfo(kind: fcNone)
    var walked = false
    template childHint(): FirstCharInfo =
      if walked:
        whole
      else:
        sub(child, currentFlags)

    for child in node.children.view:
      walked = false
      # Accumulate flags from bare flag groups (e.g., (?i) sets case-insensitive)
      if child.kind == nkFlagGroup and child.flagBody == nil:
        currentFlags = currentFlags + child.flagsOn - child.flagsOff
        continue
      if child.kind == nkQuantifier and child.quantMin == 0:
        # ``X?``, ``X*``: the match begins with ``X`` or with what follows.
        if consumesNothing(child):
          continue
        if lineStart:
          break
        let body = sub(child.quantBody, currentFlags)
        if body.kind notin {fcByte, fcByteSet}:
          break
        addOptional(body)
        continue
      if child.kind in {nkCapture, nkNamedCapture, nkGroup, nkAlternation}:
        let eb = emptyBranchFirst(child, currentFlags, cache, ahead, whole, walked)
        if eb.kind in {fcByte, fcByteSet}:
          if lineStart:
            break
          addOptional(eb)
          continue
      if optional:
        # Past an optional child, a zero-width child may stand where the
        # match does not begin, so it narrows nothing, nor is an anchor the
        # hint: passed over before its hint is read.  The next child that
        # must consume ends the walk.
        if ahead and child.kind == nkLookaround and child.lookKind == lkAhead:
          let la = sub(child, currentFlags)
          if la.kind in {fcByte, fcByteSet}:
            optAhead = meetFirstChar(la, if optAhead.kind == fcNone: la else: optAhead)
          continue
        if child.kind in
            {nkAnchor, nkLookaround, nkCalloutMax, nkCalloutCount, nkCalloutCmp} or
            consumesNothing(child):
          continue
        var info = childHint()
        if info.kind notin {fcByte, fcByteSet}:
          break
        if optAhead.kind != fcNone:
          info = meetFirstChar(optAhead, info)
        optAhead = FirstCharInfo(kind: fcNone)
        addOptional(info)
        if optSingle:
          return meetFirstChar(seen, info)
        var joined = byteSetHint(optBytes)
        joined.classLeads = optLeads
        return meetFirstChar(seen, joined)
      let info = childHint()
      if child.kind == nkLookaround:
        # Zero-width; a byte hint at most (the arm below).
        if info.kind != fcNone:
          seen = meetFirstChar(seen, info)
        continue
      if info.kind in {fcByte, fcByteSet} and consumesNothing(child):
        # A byte hint from a group of nothing but a look-ahead
        # (``((?=[a-z]))f``) is a look-ahead's too: it narrows the byte the
        # next child consumes, as the arm above does.
        seen = meetFirstChar(seen, info)
        continue
      if info.kind == fcLineStart:
        # ``^`` is zero-width: remember it, but keep looking for a byte hint,
        # which skips over more of the subject than jumping line to line.
        # Only what consumes nothing is safe to look past: a bare anchor, or
        # a subtree such as ``(^)`` ([consumesNothing]).  ``(^a*)`` also
        # reports ``fcLineStart`` yet can consume input, so the next child's
        # byte is not the pattern's first byte and using it as a scan hint
        # would skip valid start positions.
        lineStart = true
        if child.kind == nkAnchor or consumesNothing(child):
          continue
        break
      if info.kind != fcNone:
        return meetFirstChar(seen, info)
      # Zero-width nodes: skip and try the next child.  Groups and repeats
      # of nothing but such nodes too (``(\b)?f``, ``()f``): Oniguruma's
      # exact string reaches past them ([consumesNothing]).
      if child.kind in {nkAnchor, nkCalloutMax, nkCalloutCount, nkCalloutCmp} or
          consumesNothing(child):
        continue
      break # Non-zero-width node that returned fcNone: give up
    # ``^`` before a look-ahead's byte: ``^(?= )`` tries a line once, where a
    # scan for the space would try every space in it.
    if lineStart:
      FirstCharInfo(kind: fcLineStart)
    elif optional and optAhead.kind != fcNone:
      # No consuming child read a hint past the look-ahead: the match starts
      # on an optional child's byte or on one the look-ahead allows.
      addOptional(optAhead)
      var joined = byteSetHint(optBytes)
      joined.classLeads = optLeads
      meetFirstChar(seen, joined)
    elif seen.kind != fcNone:
      seen
    else:
      FirstCharInfo(kind: fcNone)
  of nkCapture:
    sub(node.captureBody, flags)
  of nkNamedCapture:
    sub(node.namedCaptureBody, flags)
  of nkGroup:
    sub(node.groupBody, flags)
  of nkFlagGroup:
    if node.flagBody != nil:
      sub(node.flagBody, flags + node.flagsOn - node.flagsOff)
    else:
      FirstCharInfo(kind: fcNone)
  of nkQuantifier:
    if node.quantMin >= 1:
      sub(node.quantBody, flags)
    else:
      FirstCharInfo(kind: fcNone)
  of nkAlternation:
    var joined: FirstCharInfo
    joinBranchHints(joined, node.alternatives.len, i, sub(node.alternatives[i], flags))
    joined
  of nkAtomicGroup:
    sub(node.atomicBody, flags)
  of nkCharType:
    byteSetInfo(charTypeBytes(node.charType))
  of nkCharClass:
    classFirstChar(node, flags)
  of nkLookaround:
    # A positive look-ahead is tried where it stands, so the first byte its
    # body needs is the byte there.  A byte hint only: an anchor its body
    # tests (``(?=^)``) is no anchor of the pattern's own the scan may jump
    # by.
    if ahead and node.lookKind == lkAhead:
      let info = sub(node.lookBody, flags)
      if info.kind in {fcByte, fcByteSet}:
        info
      else:
        FirstCharInfo(kind: fcNone)
    else:
      FirstCharInfo(kind: fcNone)
  else:
    FirstCharInfo(kind: fcNone)

const CaselessAscii =
  {0'u8 .. 0x7F'u8} - {uint8('A') .. uint8('Z')} - {uint8('a') .. uint8('z')}
  ## The ASCII characters no other character folds to, nor any
  ## multi-character fold holds: under ``(?i)`` such a literal is still
  ## compared byte for byte, its overlong forms matching it no more than
  ## without the flag.  ``test_byte_scan`` holds it to the fold tables.

proc requiredRune(cp: int32, flags: RegexFlags): bool {.inline.} =
  ## Whether a literal ``cp`` under ``flags`` stands for its own byte only.
  cp < 128 and (rfIgnoreCase notin flags or uint8(cp) in CaselessAscii)

proc stringRequiredAt*(node: Node, flags: RegexFlags): int =
  ## Where in the string ``node`` the byte [extractRequiredByte] takes stands,
  ## or -1.  Its first character, unless folding makes that a letter; then
  ## the first one [requiredRune] takes, where every character before it is
  ## ASCII ([regionWalk] and [chainPath] read those as its prefix).
  for i, r in node.runes:
    let cp = int32(r)
    if requiredRune(cp, flags):
      return i
    if rfIgnoreCase notin flags or cp >= 128:
      return -1
  -1

proc extractRequiredByte*(node: Node, flags: RegexFlags): RequiredByteInfo =
  ## Extract a byte that must appear somewhere in any successful match.
  ## Used to quickly reject subjects that cannot possibly match.  Under
  ## ``(?i)`` only a literal no other character folds to ([CaselessAscii]).
  ## Runs after ``normaliseInvertedRanges``, so ``quantMin`` reads as written.
  if node == nil:
    return RequiredByteInfo(valid: false)
  case node.kind
  of nkLiteral:
    let cp = int32(node.rune)
    if requiredRune(cp, flags):
      RequiredByteInfo(valid: true, byte: uint8(cp))
    else:
      RequiredByteInfo(valid: false)
  of nkEscapedLiteral:
    let cp = int32(node.escapedRune)
    if requiredRune(cp, flags):
      RequiredByteInfo(valid: true, byte: uint8(cp))
    else:
      RequiredByteInfo(valid: false)
  of nkString:
    let i = stringRequiredAt(node, flags)
    if i >= 0:
      return RequiredByteInfo(valid: true, byte: uint8(int32(node.runes[i])))
    RequiredByteInfo(valid: false)
  of nkConcat:
    # A look-ahead's byte sits where the search already stands; keep it as fallback.
    var fromLook = RequiredByteInfo(valid: false)
    for child in node.children.view:
      if child.kind == nkFlagGroup and child.flagBody == nil:
        continue
      if child.kind in {nkAnchor, nkCalloutMax, nkCalloutCount, nkCalloutCmp}:
        continue
      let rb = extractRequiredByte(child, flags)
      if not rb.valid:
        continue
      if child.kind == nkLookaround:
        if not fromLook.valid:
          fromLook = rb
        continue
      return rb
    fromLook
  of nkCapture:
    extractRequiredByte(node.captureBody, flags)
  of nkNamedCapture:
    extractRequiredByte(node.namedCaptureBody, flags)
  of nkGroup:
    extractRequiredByte(node.groupBody, flags)
  of nkFlagGroup:
    if node.flagBody != nil:
      extractRequiredByte(node.flagBody, flags + node.flagsOn - node.flagsOff)
    else:
      RequiredByteInfo(valid: false)
  of nkQuantifier:
    if node.quantMin >= 1:
      extractRequiredByte(node.quantBody, flags)
    else:
      RequiredByteInfo(valid: false)
  of nkAtomicGroup:
    extractRequiredByte(node.atomicBody, flags)
  of nkLookaround:
    # Positive look-ahead only; its byte is reached by every match.
    if node.lookKind == lkAhead:
      extractRequiredByte(node.lookBody, flags)
    else:
      RequiredByteInfo(valid: false)
  of nkConditional:
    # Both branches must require the same byte — too complex, skip
    RequiredByteInfo(valid: false)
  of nkAlternation:
    # All alternatives must require the same byte — too complex, skip
    RequiredByteInfo(valid: false)
  else:
    RequiredByteInfo(valid: false)

const MaxRuneBytes* = 4 ## Widest UTF-8 encoding of a single character.

const MaxFoldExpansionRunes = 3
  ## Longest multi-character case fold: ΐ, ΰ, ﬃ and ﬄ each fold to three
  ## characters, and nothing folds to more.

const MaxAsciiFoldEquivBytes = 3
  ## Widest character whose fold reaches an ASCII one, on its own (U+212A →
  ## ``k``) or through an expansion (ẞ, ﬀ…ﬆ, ẖ, ẗ, ẘ, ẙ, ẚ — all three bytes).
  ## It bounds an ``s`` inside a pair that starts a multi-character fold
  ## (``st``, ``ss``), and the pair's allowance.  Canonical encodings:
  ## Oniguruma matches such a pair (``ff`` too) against those only, and a
  ## wider bound would move a ``\Z`` scan's start back past a stray lead byte,
  ## which then swallows the match: ``(?i)ff\Z`` on ``\xF0aff``.  It is K's
  ## width, not ſ's: no expansion holds a ``k``, so such an ``s`` needs only
  ## 2.  And [lengthBounds] sums a bound per character and adds one byte a
  ## pair, which is Oniguruma's own bound for ``ff`` (3) alone: ``st`` gets 5
  ## and ``ss`` 7 where Oniguruma takes 3 and 4, and ``fff`` 5 where it takes 4.

const MaxLoneFoldEquivBytes = MaxRuneBytes
  ## Widest subject character that folds to a ``k``, or to an ``s`` standing
  ## outside such a pair: [decodeAt] also reads a 4-byte overlong ``ſ`` or
  ## ``K``, and Oniguruma folds those there as it does the real ones: its
  ## ``(?i)s\Z`` matches all four bytes of ``\xF0\x80\x85\xBF``.  Inside a
  ## pair it folds neither (its ``(?i)st\Z`` matches none of
  ## ``\xF0\x80\x85\xBFt``).  reni's matcher still takes that ``ſ`` there; the
  ## bound does not widen for it.

proc runeMaxByteLen*(
    r: Rune, flags: RegexFlags, inFoldPair = false, behind = false
): int =
  ## Upper bound on the subject bytes one pattern character can consume.
  ##
  ## Under ``(?i)`` that is not the character's own width: it also matches a
  ## fold equivalent with a wider encoding (``k`` ↔ U+212A), and a character
  ## with a multi-character fold matches that whole expansion (``ΐ`` ↔
  ## ``ι``+``◌̈``+``◌́``, six bytes), whose elements fold again in turn.
  ## ``(?I)`` folds neither kind ([foldsAboveAscii]).
  ## ``inFoldPair``: the character and a neighbour start a multi-character
  ## fold (the ``s`` of ``st``; no fold holds a ``k``), so only a canonical
  ## fold equivalent counts.
  ## ``behind``: the character sits in a look-behind body, where it matches
  ## one subject character, multi-character fold or not, as it does
  ## anywhere without [foldsMultiChar].
  if not foldsAboveAscii(flags):
    # The character itself, or under ``(?I)`` an ASCII letter's case pair,
    # which is as wide.  Under ``(?I)`` reni's matcher also takes an overlong
    # form of a non-ASCII character (``é`` for ``\xE0\x83\xA9``), which
    # Oniguruma does not; the bound follows Oniguruma.
    return r.size
  let cp = int32(r)
  if cp < 128:
    # No ASCII character has a multi-character fold, and only ``s`` and ``k``
    # have a non-ASCII fold equivalent.  Standing inside another character's
    # expansion needs a neighbour: [lengthBounds] adds that allowance where
    # it sees the pair.
    if not hasNonAsciiFoldEquiv(cp):
      return 1
    return if inFoldPair: MaxAsciiFoldEquivBytes else: MaxLoneFoldEquivBytes
  if spelledAlone(r, flags):
    return r.size
  if behind or not foldsMultiChar(flags):
    # One character, read as a class reads it, or a fold source's own bytes.
    return MaxRuneBytes
  max(r.size, MaxFoldExpansionRunes * MaxRuneBytes)

proc runeFixedByteLen*(r: Rune, flags: RegexFlags): int =
  ## The exact number of subject bytes one pattern character consumes, or -1
  ## when case folding lets it match text of another width — a fold
  ## equivalent with a wider encoding, or a multi-character fold expansion.
  ## See [runeMaxByteLen] for the bound that replaces it in that case.
  if not foldsAboveAscii(flags) or spelledAlone(r, flags):
    return r.size
  let cp = int32(r)
  if cp < 128 and not hasNonAsciiFoldEquiv(cp):
    return 1
  -1

proc runeBounds(r: Rune, flags: RegexFlags, behind: bool): LenBounds {.inline.} =
  LenBounds(
    maxLen: runeMaxByteLen(r, flags, behind = behind),
    fixedLen: runeFixedByteLen(r, flags),
  )

proc peelBareGroups*(node: Node): Node {.inline.} =
  ## Follow ``(?:...)`` wrappers to the body they hold. Bare groups match what
  ## their body matches, so shape readers see through them. Other groups stop it.
  result = node
  while result != nil and result.kind == nkGroup:
    result = result.groupBody

proc matchesEverywhere(node: Node): bool =
  ## Whether ``node`` has a match starting at every position, whatever the
  ## subject and the state it runs in.  Conservative: anything that might fail
  ## counts as failing.  So does an absent operator, which fails outright on
  ## the path of an absent pattern's scan (``absentScan`` in ``engine``).
  ##
  ## Every shape that answers true by itself is zero-width, so a window that
  ## ends where the match starts leaves one in place, an empty one.  A
  ## look-behind runs its body under such a window unless the body is
  ## fixed-length, and its length is then 0: either way a positive
  ## look-behind holds wherever its body matches everywhere.
  if node == nil:
    return false
  case node.kind
  of nkAnchor:
    # The start ``\K`` records is the scan's to discard.
    node.anchor == akKeep
  of nkLookaround:
    node.lookKind in {lkAhead, lkBehind} and matchesEverywhere(node.lookBody)
  of nkConcat:
    for child in node.children.view:
      if not matchesEverywhere(child):
        return false
    true
  of nkAlternation:
    for alt in node.alternatives.view:
      if matchesEverywhere(alt):
        return true
    false
  of nkQuantifier:
    effectiveQuantBounds(node.quantMin, node.quantMax).lo == 0 or
      matchesEverywhere(node.quantBody)
  of nkGroup:
    matchesEverywhere(node.groupBody)
  of nkCapture:
    matchesEverywhere(node.captureBody)
  of nkNamedCapture:
    matchesEverywhere(node.namedCaptureBody)
  of nkAtomicGroup:
    matchesEverywhere(node.atomicBody)
  of nkFlagGroup:
    node.flagBody == nil or matchesEverywhere(node.flagBody)
  else:
    false

proc loopLeafOf(expr: Node): Node =
  ## The leaf under ``expr``'s groups and repeats, or nil.  ``tuneRepeats``
  ## writes no string out of the repeats of an E that is the loop around X --
  ## it only reduces a repeat of a repeat there -- so a string of two or more
  ## here means a pass rewrote one.
  var node {.cursor.} = expr
  while node != nil:
    case node.kind
    of nkGroup:
      node = node.groupBody
    of nkAtomicGroup:
      node = node.atomicBody
    of nkQuantifier:
      node = node.quantBody
    of nkString:
      return (if node.runes.len == 1: node else: nil)
    of nkLiteral, nkEscapedLiteral, nkCharClass, nkCharType:
      return node
    else:
      return nil

proc markAbsents*(node: Node) =
  ## Fill in ``absentEmpty`` on every absent function under ``node``, and
  ## ``absentLoopLeaf`` on every absent expression that is the loop around
  ## its pattern.  Must run on the final tree, before anything reads
  ## [lengthBounds]: the compiler's rewrites rebuild nodes and would drop
  ## both.
  if node == nil:
    return
  if node.kind == nkAbsent:
    case node.absentKind
    of abFunction:
      node.absentEmpty = matchesEverywhere(node.absentBody)
    of abExpression:
      if node.absentLoopsOnExpr:
        node.absentLoopLeaf = loopLeafOf(node.absentExpr)
        # Without it the matcher would try X at every character and past
        # E's bound (``findExprAbsentPos``): a pass has rewritten E.
        doAssert node.absentLoopLeaf != nil,
          "a pass rewrote the loop around an absent pattern"
    else:
      discard
  for child in node.childNodes:
    markAbsents(child)

proc isEmptyAbsentFunc*(node: Node): bool {.inline.} =
  ## Whether ``node`` is an absent function whose pattern matches wherever the
  ## function starts -- ``(?~)``, ``(?~a*)``, ``(?~(?:))``.  The longest text
  ## without the pattern is then the empty one, so the function matches
  ## empty, only empty, and leaves the absent range as it found it.  The
  ## pattern is judged by what it matches rather than how it is spelt
  ## ([matchesEverywhere]): any spelling left out would walk a look-behind
  ## back to 0 again (see ``nkAbsent`` in [lengthBounds]).  The verdict is
  ## the one [markAbsents] cached at compile time.
  node.kind == nkAbsent and node.absentEmpty

func followedBy(a, b: LenBounds): LenBounds =
  ## What ``a`` and then ``b`` consume together; -1 where either is, or where
  ## the sum passes ``int.high``.
  LenBounds(
    maxLen:
      if a.maxLen < 0 or b.maxLen < 0 or b.maxLen > int.high - a.maxLen:
        -1
      else:
        a.maxLen + b.maxLen,
    fixedLen:
      if a.fixedLen < 0 or b.fixedLen < 0 or b.fixedLen > int.high - a.fixedLen:
        -1
      else:
        a.fixedLen + b.fixedLen,
  )

proc simpleFoldAsciiClass(node: Node): bool =
  ## Whether class ``node``, folded without [foldsMultiChar], takes one
  ## byte: not negated, every member ASCII and none of ``s``, ``k``
  ## ([SKFoldBytes]), whose fold equivalents ``ſ`` and ``K`` are wider.
  ## Oniguruma's ``anchor_dmax`` reads such a class as one byte, and a wider
  ## bound lets a ``\Z`` scan start on a stray lead whose sequence covers the
  ## match (``[0-9]\Z`` on ``"\xF01"``).  False where unsure: a predicate
  ## atom may hold a fold variant the byte set does not show.
  var matched: set[uint8]
  var nonAscii, predicate: bool
  (
    not node.negated and classAsciiMatches(node, matched, nonAscii, predicate) and
    not nonAscii and not predicate and matched * SKFoldBytes == {}
  )

proc lengthBounds*(node: Node, flags: RegexFlags, behind = false): LenBounds =
  ## Bound what ``node`` consumes.  See [LenBounds].
  ##
  ## ``flags`` are the ones in force where ``node`` sits: case folding changes
  ## how much subject a node eats, and a flag group anywhere above or beside
  ## it can have turned it on.  Grapheme mode changes no bound: ``\X`` has
  ## none under any mode, and ``.`` reads one character under all of them.
  ##
  ## Under ``(?i)`` one subject character can stand for two pattern characters
  ## (``ﬀ`` for ``ff``).  The matcher only folds like that inside an
  ## ``nkString``, so that is the only case handled below; ``mergeLiterals``
  ## runs last in the compiler and leaves no two literals adjacent in a
  ## concat, so summing concat children needs no allowance for a fold across
  ## them.
  ##
  ## ``behind``: ``node`` sits in a look-behind body, where Oniguruma folds a
  ## string, and a literal, one character for one: no pair there takes one
  ## subject character (``ß`` for ``ss``) nor a fold source several, and an
  ## ``s`` takes a 4-byte overlong ``ſ`` even inside a pair
  ## (``(?<=(?i)ss)x``).  The matcher reads what ``markFoldedRuns`` marked
  ## inside one the same way.  A call or a reference has no bound, so
  ## nothing written outside the body is measured under ``behind``.
  if node == nil:
    return LenBounds(maxLen: 0, fixedLen: 0)
  case node.kind
  of nkLiteral:
    runeBounds(node.rune, flags, behind)
  of nkEscapedLiteral:
    runeBounds(node.escapedRune, flags, behind)
  of nkString:
    let pairs = foldsMultiChar(flags) and not behind
    var total = 0
    var fixed = 0
    var pairEnd = false # The previous character and this one start a fold.
    for i, r in node.runes:
      let pairStart =
        pairs and i + 1 < node.runes.len and
        isMultiCharFoldPairStart(r, node.runes[i + 1])
      total += runeMaxByteLen(r, flags, pairStart or pairEnd, behind)
      if fixed >= 0:
        let rl = runeFixedByteLen(r, flags)
        if rl < 0:
          fixed = -1
        else:
          fixed += rl
      # One subject character can also match this pair (subject "ß" against
      # pattern "ss"), so the length is not fixed.  It is at most
      # ``MaxAsciiFoldEquivBytes`` wide and replaces two pattern characters of
      # at least one byte each, hence at most one extra byte per pair.
      if pairStart:
        fixed = -1
        total += MaxAsciiFoldEquivBytes - 2
      pairEnd = pairStart
    LenBounds(maxLen: total, fixedLen: fixed)
  of nkConcat:
    var total = LenBounds(maxLen: 0, fixedLen: 0)
    var currentFlags = flags
    for child in node.children.view:
      # A bare flag group — (?i) — applies to the rest of the concat rather
      # than to a body of its own.
      if child.kind == nkFlagGroup and child.flagBody == nil:
        currentFlags = currentFlags + child.flagsOn - child.flagsOff
        continue
      total = total.followedBy(lengthBounds(child, currentFlags, behind))
      if total.maxLen < 0 and total.fixedLen < 0:
        break
    total
  of nkAlternation:
    if node.alternatives.len == 0:
      return LenBounds(maxLen: 0, fixedLen: 0)
    # ``maxLen`` maximizes over the branches while ``fixedLen`` needs them all
    # to agree, so ``fixed`` is seeded from the first branch during the same
    # walk: a second walk would be exponential in the alternation depth.
    var best = 0
    var fixed = 0
    for i, alt in node.alternatives.view:
      let ab = lengthBounds(alt, flags, behind)
      if ab.maxLen < 0:
        best = -1
      elif best >= 0:
        best = max(best, ab.maxLen)
      if i == 0:
        fixed = ab.fixedLen
      elif ab.fixedLen != fixed:
        fixed = -1
    LenBounds(maxLen: best, fixedLen: fixed)
  of nkQuantifier:
    let bb = lengthBounds(node.quantBody, flags, behind)
    # Inverted range: use the swapped bounds.
    let (qlo, qhi) = effectiveQuantBounds(node.quantMin, node.quantMax)
    # ``{0,0}`` and repeats of zero-width bodies consume nothing.  A repeat
    # of ``(?~)`` stays variable-length, as the body is (see ``nkAbsent``).
    if qhi == 0:
      return LenBounds(maxLen: 0, fixedLen: 0)
    if bb.maxLen == 0:
      return LenBounds(maxLen: 0, fixedLen: if bb.fixedLen == 0: 0 else: -1)
    var total = -1
    if qhi >= 0 and bb.maxLen >= 0:
      if qhi == 0 or bb.maxLen <= int.high div qhi:
        total = bb.maxLen * qhi
    var fixed = -1
    if qlo == qhi and qlo >= 0 and bb.fixedLen >= 0:
      if qlo == 0 or bb.fixedLen <= int.high div qlo:
        fixed = bb.fixedLen * qlo
    LenBounds(maxLen: total, fixedLen: fixed)
  of nkCapture:
    lengthBounds(node.captureBody, flags, behind)
  of nkNamedCapture:
    lengthBounds(node.namedCaptureBody, flags, behind)
  of nkGroup:
    lengthBounds(node.groupBody, flags, behind)
  of nkFlagGroup:
    if node.flagBody != nil:
      lengthBounds(node.flagBody, flags + node.flagsOn - node.flagsOff, behind)
    else:
      LenBounds(maxLen: 0, fixedLen: 0)
  of nkAtomicGroup:
    lengthBounds(node.atomicBody, flags, behind)
  of nkAnchor, nkLookaround, nkCalloutMax, nkCalloutCount, nkCalloutCmp:
    LenBounds(maxLen: 0, fixedLen: 0)
  of nkCharType:
    # ``\X`` runs over as many characters as the cluster or the word holds,
    # so it has no bound at all.
    # ``\h`` is a class of ASCII members, one byte wide as in Oniguruma's
    # ``anchor_dmax`` ([leafLen]).
    let unbounded = node.charType == ctGraphemeCluster
    LenBounds(
      maxLen:
        if unbounded:
          -1
        elif node.charType == ctHexDigit:
          1
        else:
          MaxRuneBytes,
      fixedLen: -1,
    )
  of nkCharClass:
    # Under ``(?i)`` a class also matches the multi-character fold of a
    # member; without [foldsMultiChar] it takes one character, under
    # ``rfSimpleCaseFold`` maybe a wider fold equivalent (``K`` for ``k``;
    # none for ``[0-9]``, [simpleFoldAsciiClass]), and under ``(?I)`` one as
    # without folding.
    # A class of ASCII members takes one byte, never a sequence, so it is
    # one byte wide, as [leafLen] and Oniguruma's ``anchor_dmax`` read it:
    # measured 4, the ``\Z`` jump started early enough to land on a stray
    # lead whose sequence covered the match (``[ab]?\z`` on
    # ``"ab\x81fofooo\xF0o"``).
    LenBounds(
      maxLen:
        if foldsMultiChar(flags):
          MaxFoldExpansionRunes * MaxRuneBytes
        elif foldsAboveAscii(flags):
          if simpleFoldAsciiClass(node): 1 else: MaxRuneBytes
        elif not node.negated and not atomsReachNonAscii(node.atoms, negCover = true):
          1
        else:
          MaxRuneBytes,
      fixedLen: -1,
    )
  of nkBackreference, nkNamedBackref, nkSubexpCall:
    LenBounds(maxLen: -1, fixedLen: -1) # can't bound
  of nkConditional:
    # A regex condition consumes what it matched before the yes branch, as
    # ``BAG_IF_ELSE`` does: ``(?(a)|b)`` is one character either way, and
    # ``(?(a)|)`` is not fixed.  The other tests are zero-width.
    let test =
      if node.condKind == ckRegexCond:
        lengthBounds(node.condBody, flags, behind)
      else:
        LenBounds(maxLen: 0, fixedLen: 0)
    let yes = test.followedBy(lengthBounds(node.condYes, flags, behind))
    let no =
      if node.condNo != nil:
        lengthBounds(node.condNo, flags, behind)
      else:
        LenBounds(maxLen: 0, fixedLen: 0)
    LenBounds(
      maxLen:
        if yes.maxLen < 0 or no.maxLen < 0:
          -1
        else:
          max(yes.maxLen, no.maxLen),
      # One branch runs, so equal fixed lengths stay fixed.
      fixedLen:
        if yes.fixedLen >= 0 and yes.fixedLen == no.fixedLen: yes.fixedLen else: -1,
    )
  of nkAbsent:
    # ``abClear`` and ``abRange`` are zero-width; the other two consume subject
    # and stay unbounded.  ``(?~)`` and the other empty absent functions
    # ([isEmptyAbsentFunc]) consume nothing, but do not count as fixed-length:
    # Oniguruma compiles them like any absent function, so a look-behind body
    # holding one runs under a window.  Their ``maxLen`` is still 0, which
    # keeps such a body from trying every start position back to 0.
    if node.isEmptyAbsentFunc:
      return LenBounds(maxLen: 0, fixedLen: -1)
    case node.absentKind
    of abClear, abRange:
      LenBounds(maxLen: 0, fixedLen: 0)
    of abFunction, abExpression:
      LenBounds(maxLen: -1, fixedLen: -1)

const
  OptExactMax = 24 ## Oniguruma's ``OPT_EXACT_MAXLEN``.
  AsciiTypeFlags = {rfAsciiWord, rfAsciiDigit, rfAsciiSpace, rfAsciiPosix}
    ## Options that narrow a type, a POSIX bracket or a property to ASCII.
    ## A plain string or a class of code points reads the same under them,
    ## and so does ``rfIgnoreCaseAscii`` without ``rfIgnoreCase``.
  HexDigitBytes =
    {uint8('0') .. uint8('9'), uint8('A') .. uint8('F'), uint8('a') .. uint8('f')}
  OptInf = int.high div 4 ## Oniguruma's ``INFINITE_LEN``.

type
  OptBytes = object
    ## Up to [OptExactMax] bytes, held in place: the walk copies its strings
    ## at every node, and a ``string`` each would allocate.
    buf: array[OptExactMax, char]
    n: int

  OptStr = object
    ## One of Oniguruma's exact strings (regcomp.c ``OptStr``): bytes every
    ## match holds ``mmMin`` .. ``mmMax`` bytes past its start.
    s: OptBytes
    mmMin, mmMax: int
    reach: bool ## The string runs to the end of its node (``reach_end``).

  OptMap = object
    ## Oniguruma's byte map (regcomp.c ``OptMap``): every match holds one of
    ## ``bytes`` ``mmMin`` .. ``mmMax`` bytes past its start.  ``value`` sums
    ## [positionValue] over them; 0 means no map.
    bytes: set[uint8]
    value: int
    mmMin, mmMax: int

  OptInfo = object
    ## What Oniguruma's optimizer reads off a node (``OptNode``), less its
    ## anchors: the bytes it consumes, its exact strings and its byte map.
    lenMin, lenMax: int
    sb: OptStr ## the node is the string itself (``sb``): ``f``, ``(f)``, ``f+``
    sm: OptStr ## a string read in a list (``sm``): ``\bf``, ``()f``, ``f()``
    spr: OptStr ## a positive look-ahead's string (``spr``)
    map: OptMap
    unsure: bool
      ## Below is a node whose string or map the port does not follow
      ## (``(?i)``, an ASCII-range option, a call, a condition, an absent
      ## operator, ``\R``, ``\X``): [onigDistExact] states nothing then.

func len(b: OptBytes): int {.inline.} =
  b.n

func `[]`(b: OptBytes, i: int): char {.inline.} =
  b.buf[i]

template bytes(b: OptBytes): openArray[char] =
  b.buf.toOpenArray(0, b.n - 1)

proc optAdd(a, b: int): int {.inline.} =
  if a >= OptInf or b >= OptInf or b > OptInf - a:
    OptInf
  else:
    a + b

proc optMul(a, n: int): int {.inline.} =
  if n == 0 or a == 0:
    0
  elif a >= OptInf or n >= OptInf or a > OptInf div n:
    OptInf
  else:
    a * n

proc positionValue(b: char): int =
  ## ``map_position_value``: how rare a byte is, larger for rarer.
  const Vals: array[128, int8] = [
    5'i8, 1, 1, 1, 1, 1, 1, 1, 1, 10, 10, 1, 1, 10, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1, 12, 4, 7, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6,
    6, 6, 6, 6, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 7, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6,
    6, 6, 6, 6, 6, 6, 6, 6, 6, 5, 6, 5, 5, 5, 5, 6, 6, 6, 6, 7, 6, 6, 6, 6, 6, 6, 6, 6,
    6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 5, 5, 5, 5, 1,
  ]
  if int(b) < 128:
    int(Vals[int(b)])
  else:
    4

proc distanceValue(mmMin, mmMax: int): int =
  ## ``distance_value``: 1000 / (``mmMax - mmMin`` + 1), 0 when unbounded.
  const Vals: array[100, int16] = [
    1000'i16, 500, 333, 250, 200, 167, 143, 125, 111, 100, 91, 83, 77, 71, 67, 63, 59,
    56, 53, 50, 48, 45, 43, 42, 40, 38, 37, 36, 34, 33, 32, 31, 30, 29, 29, 28, 27, 26,
    26, 25, 24, 24, 23, 23, 22, 22, 21, 21, 20, 20, 20, 19, 19, 19, 18, 18, 18, 17, 17,
    17, 16, 16, 16, 16, 15, 15, 15, 15, 14, 14, 14, 14, 14, 14, 13, 13, 13, 13, 13, 13,
    12, 12, 12, 12, 12, 12, 11, 11, 11, 11, 11, 11, 11, 11, 11, 10, 10, 10, 10, 10,
  ]
  if mmMax >= OptInf:
    return 0
  let d = mmMax - mmMin
  if d < Vals.len:
    int(Vals[d])
  else:
    1

proc compDistanceValue(d1min, d1max, d2min, d2max, v1, v2: int): int =
  ## ``comp_distance_value``: positive where the second candidate rates
  ## better.
  if v2 <= 0:
    return -1
  if v1 <= 0:
    return 1
  let w1 = v1 * distanceValue(d1min, d1max)
  let w2 = v2 * distanceValue(d2min, d2max)
  if w2 > w1:
    return 1
  if w2 < w1:
    return -1
  if d2min < d1min:
    return 1
  if d2min > d1min:
    return -1
  0

proc addMapByte(m: var OptMap, b: uint8) {.inline.} =
  ## ``add_char_opt_map``.
  if b notin m.bytes:
    m.bytes.incl b
    m.value += positionValue(char(b))

proc selectMap(now: var OptMap, alt: OptMap) =
  ## ``select_opt_map``.
  const z = 1 shl 15
  if alt.value == 0:
    return
  if now.value == 0:
    now = alt
    return
  if compDistanceValue(
    now.mmMin, now.mmMax, alt.mmMin, alt.mmMax, z div now.value, z div alt.value
  ) > 0:
    now = alt

proc mapValue(bs: set[uint8]): int =
  ## [positionValue] summed over ``bs``, a word at a time: a walk of the set
  ## tests all 256 members, and the grammars' long alternations merge one
  ## map per branch.  Every byte from 0x80 up rates 4.  Byte ``8k + j`` is
  ## bit ``j`` of the set's byte ``k``, so the words read it as bit
  ## ``64i + 8k + j`` only in little-endian order: elsewhere the set is
  ## walked.
  when cpuEndian == littleEndian:
    let w = cast[array[4, uint64]](bs)
    for i in 0 .. 1:
      var x = w[i]
      while x != 0:
        result += positionValue(char(i * 64 + countTrailingZeroBits(x)))
        x = x and (x - 1)
    result += 4 * (countSetBits(w[2]) + countSetBits(w[3]))
  else:
    for b in bs:
      result += positionValue(char(b))

proc altMergeMap(to: var OptMap, add: OptMap) =
  ## ``alt_merge_opt_map``, which sums the value over the union again: here
  ## over the bytes ``add`` brings, to the same total.
  if to.value == 0:
    return
  if add.value == 0 or to.mmMax < add.mmMin:
    to = OptMap()
    return
  to.mmMin = min(to.mmMin, add.mmMin)
  to.mmMax = max(to.mmMax, add.mmMax)
  let added = add.bytes - to.bytes
  if added != {}:
    to.bytes = to.bytes + added
    to.value += mapValue(added)

proc selectExact(now: var OptStr, alt: OptStr) =
  ## ``select_opt_exact``: keep ``now`` or take ``alt``, whichever Oniguruma
  ## rates the better string to search for.  The swapped ``va``/``vn`` in
  ## the short-string arm are Oniguruma's own.
  var vn = now.s.len
  var va = alt.s.len
  if va == 0:
    return
  if vn == 0:
    now = alt
    return
  if vn <= 2 and va <= 2:
    va = positionValue(now.s[0])
    vn = positionValue(alt.s[0])
    if now.s.len > 1:
      vn += 5
    if alt.s.len > 1:
      va += 5
  # ``comp_distance_value``
  if va <= 0:
    return
  if vn > 0:
    let v1 = 2 * vn * distanceValue(now.mmMin, now.mmMax)
    let v2 = 2 * va * distanceValue(alt.mmMin, alt.mmMax)
    if v2 < v1 or (v2 == v1 and alt.mmMin >= now.mmMin):
      return
  now = alt

proc concatExact(to: var OptStr, add: openArray[char], addReach: bool) =
  ## ``concat_opt_exact``: whole characters, up to [OptExactMax] bytes.
  ## Pattern bytes are well-formed UTF-8, so a character ends where the next
  ## byte is no continuation byte.
  var p = min(add.len, OptExactMax - to.s.n)
  if p < add.len:
    while p > 0 and (uint8(add[p]) and 0xC0'u8) == 0x80'u8:
      dec p
  if p > 0:
    copyMem(addr to.s.buf[to.s.n], unsafeAddr add[0], p)
    to.s.n += p
  to.reach = p == add.len and addReach

proc altMergeExact(to: var OptStr, add: OptStr) =
  ## ``alt_merge_opt_exact``: the bytes both branches' strings begin with,
  ## where both sit at the same distance; nothing otherwise.
  if add.s.len == 0 or to.s.len == 0 or to.mmMin != add.mmMin or to.mmMax != add.mmMax:
    to = OptStr()
    return
  var i = 0
  while i < to.s.len and i < add.s.len:
    let n = encLen(uint8(to.s[i]))
    if i + n > add.s.len or i + n > to.s.len:
      break
    var same = true
    for j in i ..< i + n:
      if to.s[j] != add.s[j]:
        same = false
        break
    if not same:
      break
    i += n
  if not add.reach or i < add.s.len or i < to.s.len:
    to.reach = false
  to.s.n = i

proc compExactOrMap(e: OptStr, m: OptMap): int =
  ## ``comp_opt_exact_or_map``: positive where the map rates better.
  if m.value <= 0:
    return -1
  compDistanceValue(
    e.mmMin, e.mmMax, m.mmMin, m.mmMax, 20 * e.s.len * 3, 200 div m.value
  )

proc concatLeft(to: var OptInfo, add: OptInfo) =
  ## ``concat_left_node_opt_info``: ``add`` follows ``to`` in a list.
  var add = add
  let sbReach = to.sb.reach
  let smReach = to.sm.reach
  if add.lenMax != 0:
    to.sb.reach = false
    to.sm.reach = false
  if add.sb.s.len > 0:
    if sbReach:
      concatExact(to.sb, add.sb.s.bytes, add.sb.reach)
      add.sb = OptStr()
    elif smReach:
      concatExact(to.sm, add.sb.s.bytes, add.sb.reach)
      add.sb = OptStr()
  selectExact(to.sm, add.sb)
  selectExact(to.sm, add.sm)
  if to.spr.s.len > 0:
    if add.lenMax > 0:
      let spr = to.spr
      if spr.mmMax == 0:
        selectExact(to.sb, spr)
      else:
        selectExact(to.sm, spr)
  elif add.spr.s.len > 0:
    to.spr = add.spr
  selectMap(to.map, add.map)
  to.unsure = to.unsure or add.unsure
  to.lenMin = optAdd(to.lenMin, add.lenMin)
  to.lenMax = optAdd(to.lenMax, add.lenMax)

proc optimizeNode(
  node: Node,
  flags: RegexFlags,
  envMin, envMax: int,
  inList = false,
  lead = false,
  withMap = false,
): OptInfo {.gcsafe.}

proc optimizeList(
  children: seq[Node],
  start: int,
  flags: RegexFlags,
  envMin, envMax: int,
  lead = false,
  withMap = false,
): OptInfo {.gcsafe.}

proc spliceBody(child: Node): Node =
  ## The list a ``(?:...)`` holds, which Oniguruma's parser splices into the
  ## list around it (regparse.c ``prs_branch``), or nil.  Not a demoted
  ## capture, and not a list holding an isolated option, whose scope ends at
  ## the group: [walkList] walks that one on its own.
  var body = child
  while body != nil and body.kind == nkGroup and not body.groupFromCapture:
    body = body.groupBody
  if body == child or body == nil or body.kind != nkConcat:
    return nil
  for c in body.children.view:
    if c.kind == nkFlagGroup and c.flagBody == nil:
      return nil
  body

proc spliceRunes(node: Node): seq[Rune] =
  case node.kind
  of nkLiteral:
    @[node.rune]
  of nkEscapedLiteral:
    @[node.escapedRune]
  else:
    node.runes

proc joins(node: Node): bool =
  ## Whether ``node`` is a string node ``reduce_string_list`` joins with a
  ## neighbouring one: not a character written as a code (Oniguruma's raw
  ## string, flagged apart) and not a written-out repeat, which Oniguruma
  ## writes out only after joining.  A ``(?:f)`` joins too: what keeps it
  ## apart in [hasLiteralPrefix] (``literalCut``) is the list it leaves.
  case node.kind
  of nkLiteral:
    true
  of nkString:
    not node.runFromRepeat
  else:
    false

proc spliceInto(children: openArray[Node], start: int, outp: var seq[Node]) =
  ## ``children[start ..]`` with every [spliceBody] past the first spliced
  ## in, and the strings that meet across a splice joined, as
  ## ``reduce_string_list`` joins neighbouring string nodes after parsing:
  ## ``(?:(?=o)o)ff`` holds the string ``off``.
  for i in start ..< children.len:
    let c = children[i]
    if c.kind == nkFlagGroup and c.flagBody == nil:
      # The rest of the list is the option's body, a list of its own.
      for k in i ..< children.len:
        outp.add children[k]
      return
    let body =
      if i > start:
        spliceBody(c)
      else:
        nil
    if body != nil:
      spliceInto(body.children.view, 0, outp)
    elif outp.len > 0 and joins(c) and joins(outp[^1]):
      let runes = spliceRunes(outp[^1]) & spliceRunes(c)
      var bytes = ""
      for r in runes:
        bytes.add $r
      outp[^1] = Node(kind: nkString, runes: runes, bytes: bytes)
    else:
      outp.add c

proc walkList(
    to: var OptInfo,
    children: seq[Node],
    start: int,
    flags: RegexFlags,
    nMin, nMax: var int,
    lead = false,
    spliced = false,
    withMap = false,
): bool =
  ## ``optimize_nodes`` on ``ND_LIST``: concatenates ``children[start ..]``
  ## onto ``to`` in turn.  Oniguruma's parser splices a ``(?:...)`` that holds
  ## a list into the list it stands in, past the first element only
  ## (regparse.c ``prs_branch``): ``f(?:(?=f)o)`` is one list of three,
  ## ``(?:(?=f)o)f`` a list of two.  Such a list is walked spliced in
  ## ([spliceInto], ``spliced``), with the strings that meet joined.
  ##
  ## Stops where nothing further can change [hasLiteralPrefix]'s answer:
  ## past an unbounded length, where a string rates 0 and wins nothing
  ## (under ``withMap`` only once a string is held: one there still fills
  ## an empty slot); and,
  ## for the pattern's own list (``lead``), once no string at 0..0 is left,
  ## since a later one only ever replaces it.  False in that last case.
  result = true
  for k in start + 1 ..< (if spliced: 0 else: children.len):
    if children[k].kind == nkFlagGroup and children[k].flagBody == nil:
      # The rest of the list is the option's body: spliced there.
      break
    if spliceBody(children[k]) != nil:
      var flat: seq[Node]
      spliceInto(children.toOpenArray(start, children.len - 1), 0, flat)
      return walkList(
        to, flat, 0, flags, nMin, nMax, lead, spliced = true, withMap = withMap
      )
  var cur = flags
  var i = start
  while i < children.len:
    if nMax >= OptInf and
        not (
          withMap and to.sb.s.len == 0 and to.sm.s.len == 0 and to.map.value > 200 and
          to.map.mmMax < OptInf
        ):
      # Under ``withMap`` a later string still fills an empty slot, and
      # beats a bounded map rated below 1 (``200 / value`` with a value over
      # 200): ``.[a-zA-Z]x*fo`` takes ``fo`` and walks characters.  Against
      # any other map a string at an unbounded distance loses.
      return
    let child = children[i]
    var xo: OptInfo
    if child.kind == nkFlagGroup and child.flagBody == nil:
      cur = cur + child.flagsOn - child.flagsOff
      if i + 1 >= children.len:
        break
      # Oniguruma's isolated option holds the rest of the list as its body,
      # one node.
      xo =
        if i + 2 == children.len:
          optimizeNode(children[i + 1], cur, nMin, nMax, withMap = withMap)
        else:
          optimizeList(children, i + 1, cur, nMin, nMax, withMap = withMap)
      i = children.len
    else:
      inc i
      if i - 1 > start:
        var body = child
        while body != nil and body.kind == nkGroup and not body.groupFromCapture:
          body = body.groupBody
        if body != child and body != nil and body.kind == nkConcat and
            spliceBody(child) == nil:
          # A list holding an isolated option ([spliceBody]): its strings
          # stay apart from the list's.
          if not walkList(
            to, body.children, 0, cur, nMin, nMax, lead, withMap = withMap
          ):
            return false
          continue
      # A look-ahead's string still waiting at 0..0 (``spr``) moves onto
      # this child's start, so the child's length places every later
      # string: it is walked in full.
      xo = optimizeNode(
        child,
        cur,
        nMin,
        nMax,
        inList = true,
        lead = lead and nMax == 0 and to.spr.s.len == 0,
        withMap = withMap,
      )
    nMin = optAdd(nMin, xo.lenMin)
    nMax = optAdd(nMax, xo.lenMax)
    concatLeft(to, xo)
    if withMap and to.unsure:
      # [onigDistExact] drops the walk's answer.
      return
    if lead and nMax > 0 and
        not (
          (to.sb.s.len > 0 and to.sb.mmMax == 0) or
          (to.sm.s.len > 0 and to.sm.mmMax == 0) or
          (to.spr.s.len > 0 and to.spr.mmMax == 0)
        ):
      return false

proc optimizeList(
    children: seq[Node],
    start: int,
    flags: RegexFlags,
    envMin, envMax: int,
    lead = false,
    withMap = false,
): OptInfo =
  ## ``optimize_nodes`` on the list of ``children[start ..]`` ([walkList]).
  result.sb.mmMin = envMin
  result.sb.mmMax = envMax
  result.spr = result.sb
  result.map.mmMin = envMin
  result.map.mmMax = envMax
  var nMin = envMin
  var nMax = envMax
  discard walkList(result, children, start, flags, nMin, nMax, lead, withMap = withMap)

proc asciiOnlyType(ct: CharTypeKind, flags: RegexFlags): bool =
  ## Whether Oniguruma parses the type ``ct`` as a class of ASCII members
  ## under ``flags``: ``\d`` and ``\s`` under their ASCII option
  ## (``add_ctype_to_cc`` with ``ASCII_LIMIT``, no ``mbuf``).  ``\w`` stays a
  ## ctype node of one to four bytes, ``\D`` and ``\S`` a negated class.
  case ct
  of ctDigit:
    flags * {rfAsciiDigit, rfAsciiPosix} != {}
  of ctSpace:
    flags * {rfAsciiSpace, rfAsciiPosix} != {}
  else:
    false

proc atomsCodesOnly(atoms: openArray[CcAtom]): bool =
  ## Whether ``atoms`` name code points and ranges alone, through nested
  ## classes and intersections: no type, POSIX bracket or property, which an
  ## ASCII option narrows.
  for atom in atoms:
    case atom.kind
    of ccLiteral, ccRange:
      discard
    of ccNestedClass:
      if not atomsCodesOnly(atom.nestedAtoms):
        return false
    of ccIntersection:
      if not atomsCodesOnly(atom.interLeft) or not atomsCodesOnly(atom.interRight):
        return false
    else:
      return false
  true

type AsciiOptClass = enum
  aocUnknown ## not ported: the walk gives up
  aocAscii ## a class of one-byte members: a map, one byte
  aocWide ## an ``mbuf`` or ``NOT``: no map, one character

proc asciiOptClass(
    node: Node, flags: RegexFlags, bytes: var set[uint8]
): AsciiOptClass =
  ## What Oniguruma's optimizer makes of the class ``node`` under an option
  ## of [AsciiTypeFlags], where a type or a POSIX bracket it reads loses its
  ## members past ASCII, and with them its ``mbuf`` (``add_ctype_to_cc``
  ## with ``ASCII_LIMIT``): ``[\d]`` under ``(?D)`` is a map of the ten
  ## digits, one byte.  A negated class has ``NOT`` whatever it holds, and so
  ## does a negated type or bracket inside it (``ADD_ALL_MULTI_BYTE_RANGE``).
  ## ``bytes``: the ASCII members, for [aocAscii].  Ported for a flat class
  ## only: a class that is not negated and holds a property, a nested class
  ## or an intersection is [aocUnknown].  A negated class is [aocWide]
  ## whatever it holds.  The narrowing copies the matcher's
  ## (``unicode_utils.matchCcAtom``); a test holds the two to one answer.
  if node.negated:
    return aocWide
  var wide = false
  for atom in node.atoms:
    case atom.kind
    of ccLiteral:
      let cp = int32(atom.rune)
      if cp < 0x80:
        bytes.incl uint8(cp)
      else:
        wide = true
    of ccRange:
      let lo = int32(atom.rangeFrom)
      let hi = int32(atom.rangeTo)
      if hi >= 0x80:
        wide = true
      if lo < 0x80:
        bytes = bytes + {uint8(lo) .. uint8(min(hi, 0x7F))}
    of ccCharType:
      case atom.charType
      of ctHexDigit:
        bytes = bytes + XdigitAsciiBytes
      of ctDigit, ctSpace:
        if asciiOnlyType(atom.charType, flags):
          bytes =
            bytes + (if atom.charType == ctDigit: DigitAsciiBytes else: SpaceAsciiBytes)
        else:
          wide = true
      of ctWord:
        if flags * {rfAsciiWord, rfAsciiPosix} != {}:
          bytes = bytes + WordAsciiBytes
        else:
          wide = true
      of ctNotWord, ctNotDigit, ctNotSpace, ctNotHexDigit:
        wide = true
      else:
        return aocUnknown
    of ccPosix:
      # ``unicode_utils.posixAsciiOnly`` under ``flags``, which imports us.
      let narrowed =
        rfAsciiPosix in flags or (
          case atom.posixClass
          of pcWord: rfAsciiWord in flags
          of pcDigit: rfAsciiDigit in flags
          of pcSpace: rfAsciiSpace in flags
          else:
            false
        )
      if posixAsciiOnly(atom.posixClass) or narrowed:
        bytes = bytes + posixBytes(atom.posixClass)
      else:
        wide = true
    of ccNegPosix:
      wide = true
    else:
      return aocUnknown
  if wide: aocWide else: aocAscii

proc classAsciiOptUnsure(node: Node, flags: RegexFlags): bool =
  ## Whether an option of [AsciiTypeFlags] may change what Oniguruma's
  ## optimizer makes of the class ``node`` in a way [asciiOptClass] does not
  ## port.  Not ported: the walk gives up on it.
  var bytes: set[uint8]
  flags * AsciiTypeFlags != {} and not atomsCodesOnly(node.atoms) and
    asciiOptClass(node, flags, bytes) == aocUnknown

proc leafLen(node: Node, flags: RegexFlags): tuple[lo, hi: int] =
  ## The bytes Oniguruma's optimizer gives a node that states no string:
  ## a class of one-byte members is one byte, any other class or type one
  ## character, and the rest [lengthBounds]'s answer, with no minimum where
  ## that has no fixed length.
  case node.kind
  of nkAnchor, nkCalloutMax, nkCalloutCount, nkCalloutCmp, nkLookaround:
    return (0, 0)
  of nkCharClass:
    if rfIgnoreCase notin flags and flags * AsciiTypeFlags != {} and
        not atomsCodesOnly(node.atoms):
      var bytes: set[uint8]
      case asciiOptClass(node, flags, bytes)
      of aocAscii:
        return (1, 1)
      of aocWide:
        return (1, MaxRuneBytes)
      of aocUnknown:
        discard
    if rfIgnoreCase notin flags:
      return (
        1,
        if node.negated or atomsReachNonAscii(node.atoms, negCover = true):
          MaxRuneBytes
        else:
          1,
      )
  of nkCharType:
    if node.charType == ctHexDigit or asciiOnlyType(node.charType, flags):
      # A class of ASCII members in Oniguruma.
      return (1, 1)
    if node.charType notin {ctGraphemeCluster, ctNewlineSeq}:
      # ``ONIGENC_MBC_MAXLEN_DIST``
      return (1, MaxRuneBytes)
  else:
    discard
  let lb = lengthBounds(node, flags)
  result.hi = (if lb.maxLen < 0: OptInf else: lb.maxLen)
  result.lo =
    if lb.fixedLen >= 0:
      lb.fixedLen
    elif node.kind in {nkLiteral, nkEscapedLiteral, nkString, nkCharClass, nkCharType}:
      1
    else:
      0

proc absentOptMax(node: Node, hi: int): int =
  ## The most bytes Oniguruma's optimizer gives an absent function: the tree
  ## ``make_absent_tree`` builds holds a ``\O*`` loop for ``(?~X)``, ``(?~)``
  ## included, and a repeat for the range cutter ``(?~|X)``, so no bound,
  ## though reni knows ``(?~)`` matches only the empty string.  ``hi`` for
  ## the other forms.
  if node.absentKind in {abFunction, abRange}: OptInf else: hi

proc optLen(node: Node, flags: RegexFlags): tuple[lo, hi: int] =
  ## [optimizeNode]'s ``lenMin`` and ``lenMax`` alone, for the branches of an
  ## alternation whose strings are already merged away.
  if node == nil:
    return (0, 0)
  case node.kind
  of nkLiteral, nkEscapedLiteral:
    if rfIgnoreCase notin flags:
      let w = (if node.kind == nkLiteral: node.rune else: node.escapedRune).size
      return (w, w)
    leafLen(node, flags)
  of nkString:
    if rfIgnoreCase notin flags:
      return (node.bytes.len, node.bytes.len)
    leafLen(node, flags)
  of nkCapture:
    optLen(node.captureBody, flags)
  of nkNamedCapture:
    optLen(node.namedCaptureBody, flags)
  of nkGroup:
    optLen(node.groupBody, flags)
  of nkAtomicGroup:
    optLen(node.atomicBody, flags)
  of nkFlagGroup:
    if node.flagBody != nil:
      optLen(node.flagBody, flags + node.flagsOn - node.flagsOff)
    else:
      (0, 0)
  of nkConcat:
    var cur = flags
    var r: tuple[lo, hi: int]
    for child in node.children.view:
      if child.kind == nkFlagGroup and child.flagBody == nil:
        cur = cur + child.flagsOn - child.flagsOff
        continue
      let c = optLen(child, cur)
      r = (optAdd(r.lo, c.lo), optAdd(r.hi, c.hi))
    r
  of nkAlternation:
    var r = (lo: OptInf, hi: 0)
    for alt in node.alternatives.view:
      let c = optLen(alt, flags)
      r = (min(r.lo, c.lo), max(r.hi, c.hi))
    if node.alternatives.len == 0:
      (0, 0)
    else:
      r
  of nkQuantifier:
    let (lo, hi) = effectiveQuantBounds(node.quantMin, node.quantMax)
    if hi == 0:
      return (0, 0)
    let c = optLen(node.quantBody, flags)
    (
      optMul(c.lo, lo),
      if hi < 0:
        (if c.hi > 0: OptInf else: 0)
      else:
        optMul(c.hi, hi),
    )
  of nkAbsent:
    let b = leafLen(node, flags)
    (b.lo, absentOptMax(node, b.hi))
  else:
    leafLen(node, flags)

proc foldRunUnsure(bytes: openArray[char]): bool =
  ## Whether a caseless string may be one Oniguruma expands into
  ## alternatives of other lengths (``expand_case_fold_string``): it holds a
  ## character with a multi-character fold (``ß``), or two that start one
  ## (``st`` ← ``ﬆ``).
  var prev = Rune(-1)
  var i = 0
  while i < bytes.len:
    var r: Rune
    fastRuneAt(bytes, i, r, true)
    if hasMultiCharFold(r) or (int32(prev) >= 0 and isMultiCharFoldPairStart(prev, r)):
      return true
    prev = r
  false

proc optUnsure(node: Node, flags: RegexFlags): bool =
  ## Whether a branch of an alternation [optimizeNode] reads by [optLen]
  ## only, under ``withMap``, may have other lengths in Oniguruma, so that
  ## [onigDistExact] must drop its answer: ``(?:|(?i:st))[fo]``, where
  ## Oniguruma's ``st`` also stands for ``ﬆ``.  Narrower than the walk's own
  ## ``unsure``, which stands for strings and maps not ported under those
  ## options: [optLen]'s lengths of ``(?i:b)``, ``\R`` or a condition are
  ## Oniguruma's (a fuzz of such branches: 103 rows lost to dropping them,
  ## 6 gained).  A class under ``(?i)`` (``(?i:[b])`` drops the answer
  ## where ``(?i:b)`` keeps it: a caseless class may hold a multi-character
  ## fold) or under one of [AsciiTypeFlags] where [asciiOptClass] does not
  ## port it, a class holding a property, a nested class or an intersection
  ## ([classAsciiOptUnsure]), a call, an absent
  ## function and a backreference (unbounded in [optLen], bounded by its
  ## group in Oniguruma) are unsure as in the walk.  Also read for the body
  ## of a repeat that may be skipped.
  if node == nil:
    return false
  case node.kind
  of nkLiteral, nkEscapedLiteral:
    rfIgnoreCase in flags and
      hasMultiCharFold(if node.kind == nkLiteral: node.rune else: node.escapedRune)
  of nkString:
    rfIgnoreCase in flags and foldRunUnsure(node.bytes)
  of nkCharClass:
    rfIgnoreCase in flags or classAsciiOptUnsure(node, flags)
  of nkCharType:
    # Under an ASCII option [leafLen] gives Oniguruma's lengths.
    node.charType == ctGraphemeCluster
  of nkSubexpCall, nkAbsent, nkBackreference, nkNamedBackref:
    true
  of nkConditional:
    node.condKind == ckRegexCond or optUnsure(node.condYes, flags) or
      optUnsure(node.condNo, flags)
  of nkLookaround:
    node.lookKind == lkAhead and optUnsure(node.lookBody, flags)
  of nkCapture:
    optUnsure(node.captureBody, flags)
  of nkNamedCapture:
    optUnsure(node.namedCaptureBody, flags)
  of nkGroup:
    optUnsure(node.groupBody, flags)
  of nkAtomicGroup:
    optUnsure(node.atomicBody, flags)
  of nkFlagGroup:
    node.flagBody != nil and
      optUnsure(node.flagBody, flags + node.flagsOn - node.flagsOff)
  of nkConcat:
    var cur = flags
    for child in node.children.view:
      if child.kind == nkFlagGroup and child.flagBody == nil:
        cur = cur + child.flagsOn - child.flagsOff
        continue
      if optUnsure(child, cur):
        return true
    false
  of nkAlternation:
    for alt in node.alternatives.view:
      if optUnsure(alt, flags):
        return true
    false
  of nkQuantifier:
    effectiveQuantBounds(node.quantMin, node.quantMax)[1] != 0 and
      optUnsure(node.quantBody, flags)
  else:
    false

proc unravelledOpt(
    runes: openArray[Rune], flags: RegexFlags, envMin, envMax: int
): OptInfo =
  ## ``optimize_nodes`` on what ``unravel_case_fold_string`` makes of a
  ## string folded one for one (``rfSimpleCaseFold``), Oniguruma's case fold
  ## without ``INTERNAL_ONIGENC_CASE_FOLD_MULTI_CHAR``: a list of a class per
  ## character with a case variant, and a string for every run of the
  ## others.  ``xﬁ`` is ``[xX]ﬁ``, so ``ﬁ`` is an exact string at one byte,
  ## found inside a stray lead's sequence (``\xC5xﬁ``).  A run character
  ## reni's matcher does not read as its own bytes alone (not
  ## [spelledAlone]: ``日``, ``1``) states no string, only its length.
  result.sb.mmMin = envMin
  result.sb.mmMax = envMax
  result.spr = result.sb
  result.map.mmMin = envMin
  result.map.mmMax = envMax
  var nMin = envMin
  var nMax = envMax
  var i = 0
  while i < runes.len:
    var xo: OptInfo
    xo.sb.mmMin = nMin
    xo.sb.mmMax = nMax
    xo.spr = xo.sb
    xo.map.mmMin = nMin
    xo.map.mmMax = nMax
    let r = runes[i]
    if spelledAlone(r, flags):
      var bytes = ""
      while i < runes.len and spelledAlone(runes[i], flags):
        bytes.add $runes[i]
        inc i
      concatExact(xo.sb, bytes, true)
      addMapByte(xo.map, uint8(bytes[0]))
      xo.lenMin = bytes.len
      xo.lenMax = bytes.len
    else:
      inc i
      var ascii = true
      var variants = 0
      for v in resolveCaseFold(r):
        inc variants
        if v.int32 >= 0x80:
          ascii = false
      if variants > 1:
        # A class: a map of its members where all are ASCII, else Oniguruma's
        # ``mbuf`` and no map, as [optimizeNode]'s class arm reads one.
        xo.lenMin = 1
        xo.lenMax = if ascii: 1 else: MaxRuneBytes
        if ascii:
          for v in resolveCaseFold(r):
            addMapByte(xo.map, uint8(v.int32))
      else:
        let lb = runeBounds(r, flags, behind = false)
        xo.lenMin = if lb.fixedLen >= 0: lb.fixedLen else: 1
        xo.lenMax = lb.maxLen
    nMin = optAdd(nMin, xo.lenMin)
    nMax = optAdd(nMax, xo.lenMax)
    concatLeft(result, xo)

proc optimizeNode(
    node: Node,
    flags: RegexFlags,
    envMin, envMax: int,
    inList = false,
    lead = false,
    withMap = false,
): OptInfo =
  ## ``optimize_nodes`` for [hasLiteralPrefix], at ``envMin`` .. ``envMax``
  ## bytes past the match start.  Strings only from case-sensitive literals;
  ## references, calls, conditions and absent functions state none.
  ## ``inList``: ``node`` is a child of a list, where a string reni merged
  ## across Oniguruma's string nodes (``runParted``) reads as the pieces it
  ## stands for, each one a ``sb`` the list concatenates.
  ##
  ## ``lead``: ``node`` starts the match, inside the pattern's own list
  ## ([walkList]), so a result with no string at 0..0 and some length ends
  ## [hasLiteralPrefix]'s walk, and need not be complete.
  result.sb.mmMin = envMin
  result.sb.mmMax = envMax
  result.spr = result.sb
  result.map.mmMin = envMin
  result.map.mmMax = envMax
  if node == nil:
    return
  if withMap and foldsAboveAscii(flags) and not foldsMultiChar(flags) and (
    node.kind in {nkLiteral, nkEscapedLiteral} or
    node.kind == nkString and node.runCopyLen == 0 and not node.runParted
  ):
    # Folded one for one, a string is a list Oniguruma's optimizer walks as
    # it walks any other ([unravelledOpt]); the options below fold nothing
    # of it.
    case node.kind
    of nkLiteral:
      return unravelledOpt([node.rune], flags, envMin, envMax)
    of nkEscapedLiteral:
      return unravelledOpt([node.escapedRune], flags, envMin, envMax)
    else:
      return unravelledOpt(node.runes, flags, envMin, envMax)
  if withMap and rfIgnoreCase in flags:
    # [onigDistExact] drops the walk's answer: nothing below matters.  The
    # ASCII options are read by node: [classAsciiOptUnsure], [leafLen].
    result.unsure = true
    return
  template bounds() =
    (result.lenMin, result.lenMax) = leafLen(node, flags)

  case node.kind
  of nkLiteral, nkEscapedLiteral, nkString:
    if rfIgnoreCase in flags:
      # Folded one for one, Oniguruma keeps a [spelledAlone] character as
      # plain bytes of its string (``unravel_case_fold_string``), and a run
      # of them at the start is the exact string it searches for:
      # ``rfSimpleCaseFold``'s ``ﬁ`` is found inside a stray lead's
      # sequence (``\xC5ﬁ``).  The rest of the string is classes there.
      var n = 0
      var whole = true
      if node.kind == nkString:
        if node.runCopyLen == 0 and not node.runParted:
          for r in node.runes:
            if not spelledAlone(r, flags):
              whole = false
              break
            n += r.size
      else:
        let r = if node.kind == nkLiteral: node.rune else: node.escapedRune
        if spelledAlone(r, flags):
          n = r.size
      # No map: under ``(?i)`` a walk ``withMap`` stopped or went to
      # [unravelledOpt] above.
      bounds()
      if n > 0:
        let bytes =
          if node.kind == nkString:
            node.bytes[0 ..< n]
          elif node.kind == nkLiteral:
            $node.rune
          else:
            $node.escapedRune
        concatExact(result.sb, bytes, whole)
      return
    var width: int
    if node.kind == nkString:
      width = node.bytes.len
      concatExact(result.sb, node.bytes, true)
      if withMap and width > 0:
        addMapByte(result.map, uint8(node.bytes[0]))
    else:
      var buf: array[4, char]
      width = utf8Encode(
        if node.kind == nkLiteral:
          int32(node.rune)
        else:
          int32(node.escapedRune),
        buf,
      )
      concatExact(result.sb, buf.toOpenArray(0, width - 1), true)
      if withMap:
        addMapByte(result.map, uint8(buf[0]))
    if node.kind == nkString and node.runCopyLen > 0:
      # The repeat Oniguruma keeps, as the ``nkQuantifier`` branch reads
      # it over one ``runParted`` copy: no string, one copy in ``sm`` that
      # does not reach the end.
      result.sb = OptStr(mmMin: envMin, mmMax: envMax)
      concatExact(result.sb, node.bytes.toOpenArray(0, int(node.runCopyLen) - 1), true)
      result.lenMin = width
      result.lenMax = width
      result.sm = result.sb
      result.sm.reach = false
      result.sb = OptStr()
      return
    result.lenMin = width
    result.lenMax = width
    if node.kind == nkString and node.runParted and not inList:
      result.sm = result.sb
      result.sb = OptStr()
  of nkAnchor, nkCalloutMax, nkCalloutCount, nkCalloutCmp:
    discard
  of nkLookaround:
    if node.lookKind == lkAhead:
      let xo = optimizeNode(node.lookBody, flags, envMin, envMax, withMap = withMap)
      if xo.sb.s.len > 0:
        result.spr = xo.sb
      elif xo.sm.s.len > 0:
        result.spr = xo.sm
      result.spr.reach = false
      if xo.map.value > 0:
        result.map = xo.map
      result.unsure = result.unsure or xo.unsure
  of nkCapture:
    result = optimizeNode(
      node.captureBody, flags, envMin, envMax, lead = lead, withMap = withMap
    )
  of nkNamedCapture:
    result = optimizeNode(
      node.namedCaptureBody, flags, envMin, envMax, lead = lead, withMap = withMap
    )
  of nkGroup:
    result = optimizeNode(
      node.groupBody, flags, envMin, envMax, lead = lead, withMap = withMap
    )
  of nkAtomicGroup:
    result = optimizeNode(
      node.atomicBody, flags, envMin, envMax, lead = lead, withMap = withMap
    )
  of nkFlagGroup:
    if node.flagBody != nil:
      result = optimizeNode(
        node.flagBody,
        flags + node.flagsOn - node.flagsOff,
        envMin,
        envMax,
        lead = lead,
        withMap = withMap,
      )
  of nkConcat:
    result = optimizeList(node.children, 0, flags, envMin, envMax, lead, withMap)
  of nkAlternation:
    for i, alt in node.alternatives.view.pairs:
      if i > 0 and result.sb.s.len == 0 and result.sm.s.len == 0 and
          result.spr.s.len == 0 and
          (not withMap or result.map.value == 0 and not result.unsure):
        # Merged away: what is left to learn is the length, and at the
        # match start only whether there is any.
        if lead and result.lenMax > 0:
          return
        if withMap and optUnsure(alt, flags):
          # [onigDistExact] drops the walk's answer.
          result.unsure = true
          return
        let c = optLen(alt, flags)
        result.lenMin = min(result.lenMin, c.lo)
        result.lenMax = max(result.lenMax, c.hi)
        continue
      let xo = optimizeNode(alt, flags, envMin, envMax, lead = lead, withMap = withMap)
      if withMap and xo.unsure:
        # [onigDistExact] drops the walk's answer.
        result.unsure = true
        return
      if i == 0:
        result = xo
      else:
        altMergeExact(result.sb, xo.sb)
        altMergeExact(result.sm, xo.sm)
        altMergeExact(result.spr, xo.spr)
        altMergeMap(result.map, xo.map)
        result.unsure = result.unsure or xo.unsure
        result.lenMin = min(result.lenMin, xo.lenMin)
        result.lenMax = max(result.lenMax, xo.lenMax)
  of nkQuantifier:
    let (lo, hi) = effectiveQuantBounds(node.quantMin, node.quantMax)
    if hi == 0:
      return
    let xo = optimizeNode(
      node.quantBody, flags, envMin, envMax, lead = lead and lo > 0, withMap = withMap
    )
    var (bodyMin, bodyMax) = (xo.lenMin, xo.lenMax)
    if lo == 0 and withMap and xo.unsure:
      # No string or map survives a repeat that may be skipped: what is left
      # is the length, read as a merged-away alternation branch is.  The
      # walk gave up on the body without measuring it (``(?i:st)?``,
      # ``(?:\R)?``), and its 0..0 would place every later string wrong.
      # Unbounded, only whether the body has any length matters: ``\X*``
      # ends the walk at an unbounded distance and keeps what came before.
      if hi >= 0 and optUnsure(node.quantBody, flags):
        # [onigDistExact] drops the walk's answer.
        result.unsure = true
        return
      (bodyMin, bodyMax) = optLen(node.quantBody, flags)
    if lo > 0:
      result = xo
      if xo.sb.s.len > 0 and xo.sb.reach:
        var i = 2
        while i <= lo and result.sb.s.len < OptExactMax:
          let before = result.sb.s.len
          concatExact(result.sb, xo.sb.s.bytes, xo.sb.reach)
          if result.sb.s.len - before < xo.sb.s.len:
            break
          inc i
        if i < lo:
          result.sb.reach = false
      if lo != hi:
        result.sb.reach = false
        result.sm.reach = false
      if lo > 1:
        result.sm.reach = false
    result.lenMin = optMul(bodyMin, lo)
    result.lenMax =
      if hi < 0:
        (if bodyMax > 0: OptInf else: 0)
      else:
        optMul(bodyMax, hi)
  of nkCharClass:
    if withMap and classAsciiOptUnsure(node, flags):
      result.unsure = true
      return
    bounds()
    if rfIgnoreCase notin flags and flags * AsciiTypeFlags != {} and
        not atomsCodesOnly(node.atoms):
      # [leafLen] read the class as [asciiOptClass] does.
      var bytes: set[uint8]
      if asciiOptClass(node, flags, bytes) == aocAscii and withMap:
        for b in bytes:
          addMapByte(result.map, b)
      return
    # Only a class of ASCII members, not negated, has a map: any other has
    # Oniguruma's ``mbuf`` or ``NOT``.
    if withMap and not node.negated and not atomsReachNonAscii(node.atoms):
      for b in classLeadBytes(node, flags):
        addMapByte(result.map, b)
  of nkCharType:
    bounds()
    case node.charType
    of ctHexDigit:
      # A class in Oniguruma, of ASCII members only.
      if withMap:
        for b in HexDigitBytes:
          addMapByte(result.map, b)
    of ctDigit, ctSpace:
      # Under its ASCII option a class of ASCII members in Oniguruma too
      # (``add_ctype_to_cc``); [leafLen] made it one byte.
      if withMap and asciiOnlyType(node.charType, flags):
        for b in (if node.charType == ctDigit: DigitAsciiBytes else: SpaceAsciiBytes):
          addMapByte(result.map, b)
    of ctNewlineSeq, ctGraphemeCluster:
      result.unsure = true
    else:
      discard
  of nkBackreference, nkNamedBackref:
    bounds()
    # Unbounded here, bounded by the group in Oniguruma
    # (``node_max_byte_len``): a later string would sit elsewhere.
    result.unsure = true
  of nkSubexpCall, nkConditional, nkAbsent:
    bounds()
    if node.kind == nkAbsent:
      result.lenMax = absentOptMax(node, result.lenMax)
    result.unsure = true

proc mayNameRareByte(pattern: string): bool =
  ## Whether ``pattern`` can name a byte [positionValue] rates 1 (``0x7F``,
  ## or a control character other than ``\0``, ``\t``, ``\n``, ``\r``): as
  ## the byte itself, or through an escape that spells a code (``\x``,
  ## ``\u``, ``\o``, octal digits, ``\c``, ``\C-``, ``\M-``) or one of
  ## ``\a``, ``\e``, ``\f``, ``\v``, ``\b`` inside a class (backspace), or
  ## a backslash before the byte itself.  A superset: false only where no map
  ## can hold such a byte.  Classes are counted by bracket depth, which a
  ## ``[`` in a comment only raises: ``\b`` is then taken as a class member,
  ## never the other way round.
  var i = 0
  var depth = 0
  while i < pattern.len:
    let c = pattern[i]
    if c == '\\':
      if i + 1 < pattern.len:
        let e = pattern[i + 1]
        if e in {'x', 'u', 'o', '0' .. '7', 'c', 'C', 'M', 'a', 'e', 'f', 'v'} or
            (e == 'b' and depth > 0) or positionValue(e) == 1:
          return true
      i += 2
      continue
    if positionValue(c) == 1:
      return true
    if c == '[':
      inc depth
      # A ``]`` first in a class (after ``[`` or ``[^``) is a member.
      if i + 1 < pattern.len and pattern[i + 1] == '^':
        inc i
      if i + 1 < pattern.len and pattern[i + 1] == ']':
        inc i
    elif c == ']' and depth > 0:
      dec depth
    inc i
  false

const DistExactMaxPattern* = 4096
  ## Longest pattern [onigDistExact] walks, and [hasLiteralPrefix] weighs a
  ## byte map in.  The walk follows every branch while a byte map stays
  ## alive, which the grammars' keyword alternations of 30-280 KB keep:
  ## three of them cost 64% of the walk over all 5,981 grammar patterns.  A
  ## longer pattern walks characters, as before.

proc hasLiteralPrefix*(node: Node, flags: RegexFlags, pattern: string): bool =
  ## Whether Oniguruma searches for the pattern's leading bytes byte by byte:
  ## the exact string its optimizer picks sits at the match start.
  ##
  ## Oniguruma searches for that string as raw bytes, which means the scan
  ## can start in the middle of a character: ``/1/`` finds the ``0x31`` at
  ## offset 1 of ``"\xC0\x31"``, where ``/[1]/`` — which gets no such
  ## optimization and walks characters — finds nothing.  A literal is
  ## compared byte for byte anyway (``matchBytes``), so a match found this way
  ## is a real one; it is only the set of positions that widens.
  ##
  ## Its optimizer carries the string past a node of length 0 (``(\b)?f``,
  ## ``()f``), merges an alternation's strings slot by slot (``f|f`` and
  ## ``\bf|()f`` keep ``f``; ``f|\bf``, ``()f|f`` and ``f|f()`` keep none),
  ## and in a list keeps whichever string it rates best: a later one there
  ## (``f(o|p)foobar``, ``(f)(o(o))``) is searched for at its own distance,
  ## by ``dist_scan`` ([onigDistExact]), and is no prefix.  Ported from
  ## regcomp.c ``optimize_nodes``.
  ##
  ## A string at the start still loses to a byte map Oniguruma rates better
  ## (``comp_opt_exact_or_map``), which it looks for by a character walk:
  ## one of rare control characters, at the start (``\x01``, ``()\x01``) or
  ## past it (``a[\x01]``).  Weighed by a second walk with the map
  ## ([onigDistExact]'s), only for a prefix of up to three bytes, the most a
  ## map can beat, in a ``pattern`` that can name a byte such a map holds
  ## ([mayNameRareByte]) of up to [DistExactMaxPattern] bytes; where that
  ## walk gives up (``unsure``) the string stays.
  ##
  ## Runs after ``normaliseInvertedRanges``, so ``quantMin`` reads as written.
  var o: OptInfo
  if node != nil and node.kind == nkConcat:
    var nMin, nMax = 0
    if not walkList(o, node.children, 0, flags, nMin, nMax, lead = true):
      return false
  else:
    o = optimizeNode(node, flags, 0, 0, lead = true)
  selectExact(o.sb, o.sm)
  if o.sb.s.len == 0 or o.sb.mmMax != 0:
    return false
  if o.sb.s.len >= 4 or pattern.len > DistExactMaxPattern or not mayNameRareByte(
    pattern
  ):
    # A map rates at most 200 (``200 / value``), a string at the start
    # ``60 * len``: from four bytes up the string wins, and below that only
    # a map of value 3 or less beats it, one of bytes rated 1.
    return true
  var m: OptInfo
  if node.kind == nkConcat:
    var nMin, nMax = 0
    discard walkList(m, node.children, 0, flags, nMin, nMax, withMap = true)
  else:
    m = optimizeNode(node, flags, 0, 0, withMap = true)
  if m.unsure:
    return true
  selectExact(m.sb, m.sm)
  compExactOrMap(m.sb, m.map) <= 0

proc onigDistExact*(node: Node, flags: RegexFlags): DistExact =
  ## The exact string Oniguruma searches for when it sits past the match
  ## start, at a bounded distance; empty where its string sits at 0..0
  ## ([hasLiteralPrefix]), at an unbounded distance, or is none.
  ##
  ## Oniguruma reaches such a string from each scan position by stepping
  ## ``dmin`` characters, searches for it byte by byte, and tries starts from
  ## ``dmax`` bytes before the hit, adjusted to a character head by the
  ## continuation bits around it (regexec.c ``forward_search``): on malformed
  ## input that start may sit inside a character the walk steps over, and
  ## the step may jump past a hit the walk would try.  ``dist_scan`` runs
  ## that loop.  The same walk as [hasLiteralPrefix], in full.
  var o: OptInfo
  if node != nil and node.kind == nkConcat:
    var nMin, nMax = 0
    discard walkList(o, node.children, 0, flags, nMin, nMax, withMap = true)
  else:
    o = optimizeNode(node, flags, 0, 0, withMap = true)
  if o.unsure:
    return
  selectExact(o.sb, o.sm)
  if o.sb.s.len > 0 and compExactOrMap(o.sb, o.map) <= 0:
    if o.sb.mmMax > 0 and o.sb.mmMax < OptInf:
      result.bytes = newString(o.sb.s.len)
      for i in 0 ..< o.sb.s.len:
        result.bytes[i] = o.sb.s[i]
      result.dmin = o.sb.mmMin
      result.dmax = o.sb.mmMax
  elif o.map.value > 0 and o.map.mmMax > 0 and o.map.mmMax < OptInf:
    # ``map_search``: the bytes looked for by a character walk.
    result.isMap = true
    result.map = o.map.bytes
    result.dmin = o.map.mmMin
    result.dmax = o.map.mmMax

proc literalBytes*(node: Node): string =
  ## The exact bytes ``node`` matches with case folding off, or ``""`` when it
  ## is not a plain literal.  Read where the matcher reads them: an
  ## ``nkString`` carries ``bytes``, a literal re-encodes its rune as
  ## ``matchBytes`` (in ``engine``) does.
  case node.kind
  of nkString:
    node.bytes
  of nkLiteral, nkEscapedLiteral:
    var buf: array[4, char]
    let cp = int32(if node.kind == nkLiteral: node.rune else: node.escapedRune)
    let n = utf8Encode(cp, buf)
    var s = newString(n)
    for i in 0 ..< n:
      s[i] = buf[i]
    s
  else:
    ""

proc flagsBefore(node: Node, at: int, flags: RegexFlags): RegexFlags =
  ## The flags in force at child ``at`` of the concat ``node``, which
  ## ``flags`` hold at its start: a bare flag group switches them for the rest
  ## of the concat, as in [lengthBounds].
  result = flags
  for i in 0 ..< at:
    let child = node.children[i]
    if child.kind == nkFlagGroup and child.flagBody == nil:
      result = result + child.flagsOn - child.flagsOff

type TailRead = object ## What [readTail] finds in one piece of a look-behind body.
  zero: bool ## The piece consumes nothing, whatever it meets.
  bytes: string
    ## When not ``zero``: the bytes every match of the piece ends with, or
    ## empty when it names none.

proc readTail(node: Node, flags: RegexFlags): TailRead =
  ## [lookBehindTail]'s walk.  Each piece is read once: a group by its body,
  ## a concat from its end, and [lengthBounds] asked only of a piece no rule
  ## here reads (a repeat, a class, an alternation, ...), which consumes
  ## nothing when its maximum is 0.
  if node == nil:
    return TailRead(zero: true)
  case node.kind
  of nkString, nkLiteral, nkEscapedLiteral:
    # [stringAdvance] and ``matchBytes`` compare these bytes and no others,
    # overlong forms included, unless ``(?i)`` folds them.
    if rfIgnoreCase notin flags:
      result.bytes = literalBytes(node)
  of nkAnchor, nkLookaround, nkCalloutMax, nkCalloutCount, nkCalloutCmp:
    result.zero = true
  of nkGroup:
    result = readTail(node.groupBody, flags)
  of nkCapture:
    result = readTail(node.captureBody, flags)
  of nkNamedCapture:
    result = readTail(node.namedCaptureBody, flags)
  of nkAtomicGroup:
    result = readTail(node.atomicBody, flags)
  of nkFlagGroup:
    if node.flagBody == nil:
      result.zero = true
    else:
      result = readTail(node.flagBody, flags + node.flagsOn - node.flagsOff)
  of nkConcat:
    # From the end, past what consumes nothing, to the last child that may
    # consume.  The flags in force at a child are the concat's unless a bare
    # flag group switches them on the way ([flagsBefore]).
    var switches = false
    for child in node.children.view:
      if child.kind == nkFlagGroup and child.flagBody == nil:
        switches = true
        break
    for at in countdown(node.children.high, 0):
      let f =
        if switches:
          flagsBefore(node, at, flags)
        else:
          flags
      result = readTail(node.children[at], f)
      if not result.zero:
        return
    result.zero = true
  else:
    result.zero = lengthBounds(node, flags, behind = true).maxLen == 0

proc lookBehindTail(node: Node, flags: RegexFlags): string =
  ## The bytes every match of ``node``, a branch of a look-behind body, ends
  ## with, or empty when it names none: its last item that consumes anything,
  ## when that is a string or a literal compared case-sensitively.  Only
  ## items that consume nothing may follow it (anchors, look-arounds, flag
  ## switches, anything [lengthBounds] gives a maximum of 0).  ``flags`` are
  ## those in force where ``node`` sits, threaded through flag groups as
  ## [lengthBounds] threads them, so ``(?i)`` anywhere before the item leaves
  ## it no tail.
  readTail(node, flags).bytes

proc annotateLookaroundBounds*(node: Node, flags: RegexFlags) =
  ## Cache [lengthBounds] of every lookaround body on its node, and each
  ## look-behind branch's [lookBehindTail].  Must run on the final AST.
  ## A look-around's own kind says whether its body is measured as one in a
  ## look-behind: no look-behind body holds a look-ahead
  ## (``compiler.validateLookbehinds``), and one nested in another is a
  ## look-behind itself.
  if node == nil:
    return
  case node.kind
  of nkLookaround:
    let behind = node.lookKind in {lkBehind, lkNegBehind}
    node.lookBounds = lengthBounds(node.lookBody, flags, behind)
    # ``tuneLookBehinds`` may have sized ``lookAlts`` already, to mark a
    # branch unclipped.
    let peeled = peelBareGroups(node.lookBody)
    if peeled != nil and peeled.kind == nkAlternation:
      node.lookAlts.setLen(peeled.alternatives.len)
      for i, alt in peeled.alternatives.view:
        node.lookAlts[i].bounds = lengthBounds(alt, flags, behind)
        if behind:
          node.lookAlts[i].tail = lookBehindTail(alt, flags)
    else:
      node.lookAlts.setLen(0)
    node.lookBoundsFlags = flags
    node.lookBoundsValid = true
    annotateLookaroundBounds(node.lookBody, flags)
  of nkConcat:
    var currentFlags = flags
    for child in node.children.view:
      # A bare flag group applies to the rest of the concat, as in
      # [lengthBounds].
      if child.kind == nkFlagGroup and child.flagBody == nil:
        currentFlags = currentFlags + child.flagsOn - child.flagsOff
        continue
      annotateLookaroundBounds(child, currentFlags)
  of nkFlagGroup:
    if node.flagBody != nil:
      annotateLookaroundBounds(node.flagBody, flags + node.flagsOn - node.flagsOff)
  else:
    for child in node.childNodes:
      annotateLookaroundBounds(child, flags)

proc maxByteLen*(node: Node, flags: RegexFlags): int {.inline.} =
  ## Upper bound on the bytes ``node`` consumes, or -1 when unbounded.
  ## See [lengthBounds].
  lengthBounds(node, flags).maxLen

proc fixedByteLen*(node: Node, flags: RegexFlags): int {.inline.} =
  ## The one length every match of ``node`` consumes, or -1 when it varies.
  ## See [lengthBounds].
  lengthBounds(node, flags).fixedLen

proc holdsAbsentLoop(node: Node): bool =
  ## Whether ``node`` holds an absent operator other than the range clear
  ## ``(?~|)`` where [lengthBounds] counts what it consumes: outside every
  ## lookaround, every conditional test but a pattern, and every repeat that
  ## runs zero times.
  if node == nil:
    return false
  case node.kind
  of nkAbsent:
    return node.absentKind != abClear
  of nkLookaround:
    return false
  of nkQuantifier:
    if effectiveQuantBounds(node.quantMin, node.quantMax).hi == 0:
      return false
  of nkConditional:
    return
      (node.condKind == ckRegexCond and holdsAbsentLoop(node.condBody)) or
      holdsAbsentLoop(node.condYes) or holdsAbsentLoop(node.condNo)
  else:
    discard
  for child in node.childNodes:
    if holdsAbsentLoop(child):
      return true
  false

proc anchorDMax*(node: Node, flags: RegexFlags): int =
  ## How far left of the ``\Z`` anchor a match of ``node`` may start, as
  ## Oniguruma's ``anchor_dmax`` counts it, or -1 when unbounded.  That is
  ## [maxByteLen] except for the absent operators: Oniguruma compiles every
  ## one but the range clear to a loop, so it counts a pattern holding one as
  ## unbounded even where the operator consumes nothing, as ``(?~)`` and
  ## ``(?~|a)`` do.  The bound decides where the scan jumps to (see
  ## ``semiEndScanStart`` in ``engine``), and on malformed UTF-8 a jump can
  ## land where ``onig_search``'s walk does not: ``(?~)\Z`` on ``"\xC0\n"``
  ## is 2..2 in Oniguruma, and was 1..1 here under a bound of 0.
  if holdsAbsentLoop(node):
    -1
  else:
    maxByteLen(node, flags)

proc endsAtAnchor(node: Node, anchor: set[AnchorKind]): bool =
  ## Whether every path through ``node`` ends with one of the anchors in
  ## ``anchor``, any one being enough: a false positive would skip start
  ## positions that can still match.  A list looks
  ## back through its trailing run of nodes that consume nothing, and takes
  ## the anchor anywhere in it, as Oniguruma's ``concat_opt_anc_info`` carries
  ## the left side's right anchors past a right side of length 0: ``\z$``,
  ## ``\Z()``, ``\za{0}``, ``\z(?i:)``, ``\b\z()\b``.  Missed, the scan walks
  ## characters where Oniguruma jumps, and a last character the end truncates
  ## steps past the end before the end is tried.
  if node == nil:
    return false
  case node.kind
  of nkAnchor:
    node.anchor in anchor
  of nkConcat:
    for i in countdown(node.children.high, 0):
      let child = node.children[i]
      if endsAtAnchor(child, anchor):
        return true
      if not consumesNothing(child):
        return false
    false
  of nkAlternation:
    if node.alternatives.len == 0:
      return false
    for alt in node.alternatives.view:
      if not endsAtAnchor(alt, anchor):
        return false
    true
  of nkCapture:
    endsAtAnchor(node.captureBody, anchor)
  of nkNamedCapture:
    endsAtAnchor(node.namedCaptureBody, anchor)
  of nkGroup:
    endsAtAnchor(node.groupBody, anchor)
  of nkFlagGroup:
    endsAtAnchor(node.flagBody, anchor)
  of nkAtomicGroup:
    endsAtAnchor(node.atomicBody, anchor)
  of nkQuantifier:
    # A repeat that runs at least once ends where its last iteration does,
    # as Oniguruma's ``optimize_nodes`` keeps the body's anchors for a
    # lower bound of 1 or more: ``(\z){2}``, ``(\Z){1,3}``.
    effectiveQuantBounds(node.quantMin, node.quantMax).lo >= 1 and
      endsAtAnchor(node.quantBody, anchor)
  else:
    false

proc semiEndAnchored*(node: Node): bool =
  ## Whether every match of ``node`` has to end at ``\Z`` — the end of the
  ## subject, or just before a newline that ends it.
  ##
  ## This is Oniguruma's ``ANCHOR_SEMI_END_BUF``, and the scan uses it the way
  ## ``onig_search`` does: it jumps the first start position to the anchor
  ## instead of walking there.  The analysis is deliberately conservative —
  ## every path must end with the anchor, followed only by nodes that consume
  ## nothing ([endsAtAnchor]) — because a false positive would skip start
  ## positions that can still match.  ``$`` is not
  ## included: Oniguruma gives it ``ANCHOR_END_LINE``, which gets no jump.
  endsAtAnchor(node, {akStringEndOrNewline})

proc endsAtLineEnd*(node: Node): bool =
  ## Whether every match of ``node`` ends at ``$``, ``\Z`` or ``\z``, as
  ## [endsAtAnchor] reads it.  In line mode a clean line's view holds no
  ## ``\n`` (nor, under ``rfCrlf``, the ``\r`` before it), so each of the
  ## three holds at the view's end alone.
  endsAtAnchor(node, {akLineEnd, akStringEnd, akStringEndOrNewline})

proc endBufAnchored*(node: Node): bool =
  ## Whether every match of ``node`` has to end at ``\z``, the end of the
  ## subject: Oniguruma's ``ANCHOR_END_BUF``, which ``onig_search`` jumps to
  ## as it does to ``\Z`` (see [semiEndAnchored]), from the end alone.
  endsAtAnchor(node, {akStringEnd})
