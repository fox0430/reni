## High-level public API for the reni regex engine.
##
## This module is the user-facing entry point re-exported from ``reni``.
## It wraps the low-level matcher in ``engine`` with the documented
## operations: ``search`` / ``searchBackward`` / ``matchAt`` to run a
## pattern against a subject, ``matchSpan`` / ``captureSpan`` /
## ``captureText`` / ``captured`` / ``groupCount`` / ``captureIndex`` to
## inspect ``Match`` results (including named groups), the ``findAll``
## iterator, string / callback ``replace`` (with ``$0``-``$N``, ``${name}``,
## ``$$`` substitutions), and ``split``.
##
## All matching procs accept ``stepLimit`` and ``maxRecursionDepth``
## parameters for ReDoS protection.  ``stepLimit`` bounds each start position
## a search tries; see ``SearchStepsPerByte`` for the search as a whole.
## Out-of-range indices raise ``ValueError`` and invalid replacement
## references raise ``RegexError``.
## ``search``, ``searchBackward``, ``matchAt`` and their ``IntoCtx`` variants
## also take ``options: MatchOptions`` to disable ``\A`` / ``\G`` per call
## without recompiling the pattern; omitted options enable both anchors.

import std/options

import types, engine, line_mode, fold_scan, dist_scan, byte_scan

export MatchContext, newMatchContext

proc searchIntoCtx*(
    ctx: MatchContext,
    subject: string,
    regex: Regex,
    m: var Match,
    start: int = 0,
    stepLimit: int = DefaultStepLimit,
    maxRecursionDepth: int = DefaultMaxRecursionDepth,
    options: MatchOptions = {},
    sameSubject: bool = false,
): bool {.discardable.} =
  ## Allocation-reusing search.  Writes the result into ``m`` and reuses
  ## ``ctx``'s scratch buffers, so after the first call the matcher itself
  ## allocates nothing.  ``ctx`` must not be shared across threads.
  ##
  ## ``sameSubject`` promises that ``subject`` is the string the last call on
  ## ``ctx`` read, with not a byte of it changed since, as each search of a
  ## ``MatchScanner`` after its first does.  The search then reads what that
  ## call kept about ``subject``.  Under ``rfLineMode`` that is the line it
  ## tried, as ``matchAtIntoCtx`` documents, checked by the buffer's address
  ## and length.  With or without the flag it is also how far a bounded
  ## repeat of a sequence, such as ``(?:[a-z][0-9]){1,3}``, was found to
  ## run, checked by the buffer's address alone; so unlike for
  ## ``matchAtIntoCtx`` the promise counts for every pattern.  Any regex may
  ## have made the last call.  A broken promise gives wrong answers.  Any
  ## call on ``ctx`` that runs without the promise drops what was kept.
  ##
  ## Returns ``m.found`` for ``if searchIntoCtx(...): ...`` usage.
  if not sameSubject:
    forgetLine(ctx)
  if start < 0 or start > subject.len:
    raise newException(ValueError, "start index out of range: " & $start)
  if rfLineMode in regex.flags:
    searchLinesInto(
      ctx,
      subject,
      regex,
      m,
      start = start,
      stepLimit = stepLimit,
      maxRecursionDepth = maxRecursionDepth,
      options = options,
      sameSubject = sameSubject,
    )
  elif regex.altScan:
    if regex.distExact.active:
      searchDistInto(
        ctx,
        subject,
        regex,
        m,
        start = start,
        stepLimit = stepLimit,
        maxRecursionDepth = maxRecursionDepth,
        options = options,
        sameSubject = sameSubject,
      )
    else:
      searchFoldInto(
        ctx,
        subject,
        regex,
        m,
        start = start,
        stepLimit = stepLimit,
        maxRecursionDepth = maxRecursionDepth,
        options = options,
        sameSubject = sameSubject,
      )
  else:
    searchImplInto(
      ctx,
      subject,
      regex,
      m,
      start = start,
      stepLimit = stepLimit,
      maxRecursionDepth = maxRecursionDepth,
      options = options,
      sameSubject = sameSubject,
    )
  m.found

proc nextCandidateIntoCtx*(
    ctx: MatchContext,
    subject: string,
    regex: Regex,
    start: int = 0,
    sameSubject: bool = false,
): int =
  ## A position at or after ``start`` before which no match begins, or -1
  ## when none can: what ``searchIntoCtx``'s quick rejects, its first-byte
  ## skips and its lead prefilter leave, with no attempt run.  It also
  ## refuses starts by the byte before them, which a leading look-behind
  ## reads and the search does not, so the answer may lie past the first
  ## position the search would try.  That check weighs a start with the
  ## byte it stands on, so it never refuses the end of ``subject``:
  ## ``(?<=[,;])$`` may be answered there whatever the last byte is.
  ## No match begins at a position between ``start`` and the answer, so a
  ## caller walking ``subject`` forward, such as a set of patterns tried
  ## position by position, may keep the answer for any later start up to
  ## it, and -1 for the rest of the subject.  A refused candidate ``q`` is
  ## stepped past with ``nextRunePos(subject, q)``.  The end of a subject
  ## whose last character it truncates is weighed as a candidate too: the
  ## scan's steps pass it, but ``nextRunePos`` stops there, and a search
  ## asked from it tries it.
  ##
  ## Under ``rfLineMode``, for a pattern ``searchIntoCtx`` hands to its
  ## caseless or distance scans, and for one that every match begins with
  ## ``\G``, the answer is ``start`` itself: those skips are not read here,
  ## and ``\G`` holds only at the start a search is asked from, so no answer
  ## for one start would hold for the next.  A pattern searched by a
  ## string after an unbounded run that may take the string's first byte
  ## (``\w+nn``, ``\w+[eE]rr``) is not one of those: it is skipped here by
  ## a byte every match holds in one case.  With no such byte
  ## (``(?i)\w+error``) the answer is ``start``.  After a bounded
  ## one (``\w{2,3}nn``) the distance scan has it.  A pattern that begins
  ## with a fixed string, or whose alternatives share one
  ## (``\bfn is\b|fn as``), is skipped here by that string, unless the
  ## distance scan has it, a caseless string is searched for with no such
  ## byte, or the search starts from a set of bytes every match holds
  ## (``(?:\bin|int)[a-z ]*[~^]``): the answer is then ``start``.  Under ``rfLineMode`` step past a refused ``q``
  ## one byte when no well-formed character begins there, not with
  ## ``nextRunePos``, which steps the length a malformed lead byte
  ## declares and passes the starts inside, a line's end among them; or drive
  ## the walk with ``MatchScanner``.  ``sameSubject`` is the promise
  ## ``searchIntoCtx`` documents.
  if not sameSubject:
    forgetLine(ctx)
  if start < 0 or start > subject.len:
    raise newException(ValueError, "start index out of range: " & $start)
  if rfLineMode in regex.flags or not regex.candidateScan or
      akSearchBegin in regex.leadAnchors:
    # Answered without a search, so drop the region memo as one would
    # ([forgetRegion]), and count it as a candidate scan so the context
    # still hands back what an earlier search grew.
    if not sameSubject:
      forgetRegion(ctx)
    noteCandidateScan(ctx)
    start
  else:
    nextCandidateImplInto(ctx, subject, regex, start, sameSubject)

proc searchBackwardIntoCtx*(
    ctx: MatchContext,
    subject: string,
    regex: Regex,
    m: var Match,
    start: int = -1,
    stepLimit: int = DefaultStepLimit,
    maxRecursionDepth: int = DefaultMaxRecursionDepth,
    options: MatchOptions = {},
): bool {.discardable.} =
  ## In-place variant of ``searchBackward``.  See ``searchIntoCtx`` for
  ## the allocation-reuse contract.
  ##
  ## ``start = -1`` means "scan from the end of ``subject``"; any other
  ## negative value or ``start > subject.len`` raises ``ValueError``.
  forgetLine(ctx)
  if start < -1 or start > subject.len:
    raise newException(ValueError, "start index out of range: " & $start)
  if rfLineMode in regex.flags:
    searchBackwardLinesInto(
      ctx,
      subject,
      regex,
      m,
      start = start,
      stepLimit = stepLimit,
      maxRecursionDepth = maxRecursionDepth,
      options = options,
    )
  else:
    searchBackwardImplInto(
      ctx,
      subject,
      regex,
      m,
      start = start,
      stepLimit = stepLimit,
      maxRecursionDepth = maxRecursionDepth,
      options = options,
    )
  m.found

proc matchAtIntoCtx*(
    ctx: MatchContext,
    subject: string,
    regex: Regex,
    m: var Match,
    pos: int = 0,
    stepLimit: int = DefaultStepLimit,
    maxRecursionDepth: int = DefaultMaxRecursionDepth,
    options: MatchOptions = {},
    sameSubject: bool = false,
): bool {.discardable.} =
  ## In-place variant of ``matchAt``.  See ``searchIntoCtx`` for the
  ## allocation-reuse contract.
  ##
  ## ``sameSubject`` promises that ``subject`` is the string the last call on
  ## ``ctx`` read, with not a byte of it changed since.  Under ``rfLineMode``
  ## each call then reads what the last one found out about the line it
  ## tried: where it begins and ends, and whether it holds malformed UTF-8.
  ## Without the promise every call reads the whole line holding ``pos``, so
  ## a walk of one long line costs a pass over it per call.  Any regex may
  ## have made the last call.  Only the buffer's address and length are
  ## checked; a broken promise gives wrong answers.  Any call on ``ctx``
  ## without the promise drops what was kept, one that raises included, and
  ## so does every ``scanNext`` of a scanner without ``rfLineMode``.  Without
  ## ``rfLineMode`` the flag changes nothing.
  if not sameSubject:
    forgetLine(ctx)
  if pos < 0 or pos > subject.len:
    raise newException(ValueError, "pos index out of range: " & $pos)
  if rfLineMode in regex.flags:
    matchAtLinesInto(
      ctx,
      subject,
      regex,
      m,
      pos = pos,
      stepLimit = stepLimit,
      maxRecursionDepth = maxRecursionDepth,
      options = options,
      sameSubject = sameSubject,
    )
  else:
    matchAtImplInto(
      ctx,
      subject,
      regex,
      m,
      pos = pos,
      stepLimit = stepLimit,
      maxRecursionDepth = maxRecursionDepth,
      options = options,
    )
  m.found

proc search*(
    subject: string,
    regex: Regex,
    start: int = 0,
    stepLimit: int = DefaultStepLimit,
    maxRecursionDepth: int = DefaultMaxRecursionDepth,
    options: MatchOptions = {},
): Match =
  if start < 0 or start > subject.len:
    raise newException(ValueError, "start index out of range: " & $start)
  if rfLineMode in regex.flags:
    searchLinesInto(
      newMatchContext(regex.captureCount),
      subject,
      regex,
      result,
      start = start,
      stepLimit = stepLimit,
      maxRecursionDepth = maxRecursionDepth,
      options = options,
    )
  elif regex.altScan:
    if regex.distExact.active:
      searchDistInto(
        newMatchContext(regex.captureCount),
        subject,
        regex,
        result,
        start = start,
        stepLimit = stepLimit,
        maxRecursionDepth = maxRecursionDepth,
        options = options,
      )
    else:
      searchFoldInto(
        newMatchContext(regex.captureCount),
        subject,
        regex,
        result,
        start = start,
        stepLimit = stepLimit,
        maxRecursionDepth = maxRecursionDepth,
        options = options,
      )
  else:
    result = searchImpl(
      subject,
      regex,
      start = start,
      stepLimit = stepLimit,
      maxRecursionDepth = maxRecursionDepth,
      options = options,
    )

proc searchBackward*(
    subject: string,
    regex: Regex,
    start: int = -1,
    stepLimit: int = DefaultStepLimit,
    maxRecursionDepth: int = DefaultMaxRecursionDepth,
    options: MatchOptions = {},
): Match =
  ## Search backward from the end (or from `start` if >= 0).
  ##
  ## ``start = -1`` means "scan from the end of ``subject``"; any other
  ## negative value or ``start > subject.len`` raises ``ValueError``.
  if start < -1 or start > subject.len:
    raise newException(ValueError, "start index out of range: " & $start)
  if rfLineMode in regex.flags:
    searchBackwardLinesInto(
      newMatchContext(regex.captureCount),
      subject,
      regex,
      result,
      start = start,
      stepLimit = stepLimit,
      maxRecursionDepth = maxRecursionDepth,
      options = options,
    )
  else:
    result = searchBackwardImpl(
      subject,
      regex,
      start = start,
      stepLimit = stepLimit,
      maxRecursionDepth = maxRecursionDepth,
      options = options,
    )

proc matchAt*(
    subject: string,
    regex: Regex,
    pos: int = 0,
    stepLimit: int = DefaultStepLimit,
    maxRecursionDepth: int = DefaultMaxRecursionDepth,
    options: MatchOptions = {},
): Match =
  ## Try to match only at the given position (no forward scanning).
  if pos < 0 or pos > subject.len:
    raise newException(ValueError, "pos index out of range: " & $pos)
  if rfLineMode in regex.flags:
    matchAtLinesInto(
      newMatchContext(regex.captureCount),
      subject,
      regex,
      result,
      pos = pos,
      stepLimit = stepLimit,
      maxRecursionDepth = maxRecursionDepth,
      options = options,
    )
  else:
    result = matchAtImpl(
      subject,
      regex,
      pos = pos,
      stepLimit = stepLimit,
      maxRecursionDepth = maxRecursionDepth,
      options = options,
    )

proc matchSpan*(m: Match): Span {.inline.} =
  ## Get the overall match span [a, b).
  ## Returns ``UnsetSpan`` when ``m.found`` is false.
  if not m.found or m.boundaries.len == 0:
    return UnsetSpan
  m.boundaries[0]

proc captureSpan*(m: Match, group: int): Span {.inline.} =
  ## Get the span of a capture group (1-indexed). Unset groups have ``a < 0``.
  ## Returns ``UnsetSpan`` when the group index is out of range.
  if group < 0 or group >= m.boundaries.len:
    return UnsetSpan
  m.boundaries[group]

proc groupCount*(m: Match): int {.inline.} =
  ## Number of capture groups (excluding the overall match).
  max(0, m.boundaries.len - 1)

proc captured*(m: Match, group: int): bool =
  ## Check whether a capture group participated in the match.
  m.found and group >= 0 and group < m.boundaries.len and m.boundaries[group].a >= 0

proc captureText*(m: Match, group: int, subject: string): Option[string] =
  ## Get the text of a capture group.
  ## Returns ``none(string)`` when the group did not participate in the match.
  if not m.found or group < 0 or group >= m.boundaries.len:
    return none(string)
  let b = m.boundaries[group]
  if b.a < 0:
    return none(string)
  some(subject[b.a ..< b.b]) # b.b is exclusive

proc captureIndex*(regex: Regex, name: string): int =
  ## Get the index of a named capture group. Returns -1 if not found.
  ##
  ## The one name lookup that still compares strings: the name comes from the
  ## caller, so ``types.resolveNameRefs`` cannot settle it.  Indexed rather
  ## than unpacked, since ``for (n, idx) in ...`` copies each name.
  for i in 0 ..< regex.namedCaptures.len:
    if regex.namedCaptures[i][0] == name:
      return regex.namedCaptures[i][1] + 1 # boundaries are 1-indexed for groups
  -1

proc captured*(m: Match, name: string, regex: Regex): bool =
  ## Check whether a named capture group participated in the match.
  let idx = captureIndex(regex, name)
  if idx < 0:
    return false
  captured(m, idx)

proc captureText*(
    m: Match, name: string, subject: string, regex: Regex
): Option[string] =
  ## Get the text of a named capture group.
  ## Returns ``none(string)`` when the group did not participate in the match.
  let idx = captureIndex(regex, name)
  if idx < 0:
    return none(string)
  captureText(m, idx, subject)

proc nextRunePos*(subject: string, pos: int): int =
  ## Advance past one character. Returns the byte offset after it.
  ##
  ## Uses the same length rule as the scan loops, so the positions
  ## ``findAll`` / ``replace`` / ``split`` step to after a zero-width match
  ## are exactly the positions ``search`` starts an attempt at.  Not under
  ## ``rfLineMode``, whose scan steps past a malformed byte one byte at a
  ## time, where this steps the length its lead declares and passes the
  ## starts inside, a line's end among them.  Drive such a scan with
  ## ``MatchScanner``.
  ##
  ## The step never leaves the subject: a sequence truncated by the end
  ## declares more bytes than are there, and stepping past ``subject.len``
  ## would skip the end position — which is a start position the scan does
  ## visit — and hand a caller an out-of-range slice bound.
  ##
  ## At ``pos == subject.len`` there is no character to advance past, and the
  ## result is ``pos + 1``: one past the end, which ends a scan.
  if pos >= subject.len:
    pos + 1
  else:
    min(pos + encLen(subject[pos].uint8), subject.len)

proc advanceAfterMatch*(
    subject: string, matchSpan: Span
): int {.inline, deprecated: "drive a reni scan with MatchScanner".} =
  ## Return the next search position after a match spanning ``matchSpan``.
  ## For a zero-width match, advance by one rune to avoid an infinite loop.
  ## Returns -1 to signal that iteration should stop.
  ##
  ## **Deprecated.**  This rule assumes a match reports exactly what it
  ## consumed, which holds for every pattern without a ``\K``.  With one,
  ## progress and repetition need separate spans, and a ``\K`` inside a
  ## lookbehind reports a span this loop resumes inside and never ends.
  ## Drive a ``reni`` scan with ``MatchScanner`` instead.
  ##
  ## Nor does it fit ``rfLineMode``: it steps past an empty match with
  ## ``nextRunePos``, which runs on over the bytes after a malformed lead byte,
  ## a line's end among them, and skips the starts there.
  ##
  ## The span is taken whole rather than as two ``int`` parameters so that a
  ## caller written against an older argument order fails to compile instead
  ## of silently iterating differently.
  if matchSpan.b == matchSpan.a:
    if matchSpan.a < subject.len:
      nextRunePos(subject, matchSpan.a)
    else:
      -1
  else:
    matchSpan.b

proc consumedSpan*(m: Match): Span {.inline.} =
  ## What the attempt behind ``m`` ran over: from the position it started at
  ## to where the match ended.  See ``Match.startChar``.
  ##
  ## Returns ``UnsetSpan`` when ``m.found`` is false, the way ``matchSpan``
  ## does, rather than an ``IndexDefect``.
  if not m.found or m.boundaries.len == 0:
    return UnsetSpan
  Span(a: m.startChar, b: m.boundaries[0].b)

type MatchScanner* = object
  ## Cursor for a left-to-right scan over one subject: what ``findAll``,
  ## ``replace`` and ``split`` run on, and what a caller running its own scan
  ## should run on too.
  ##
  ## A ``\K`` makes the span a match *reports* differ from the one its attempt
  ## *consumed*, and a scan needs both:
  ##
  ## - **Progress** comes from the consumed span.  An attempt that ran over
  ##   text resumes at its end even when its report is empty (``a\K``); one
  ##   that consumed nothing steps a character even when its report is wide (a
  ##   ``\K`` inside a lookbehind reports text behind the scan position).
  ## - **Repetition** comes from the reported span.  ``a*\K`` reports the same
  ##   empty span again from the attempt that resumes where it sat; a scan
  ##   yields that span once, keeping the first match whole.  Captures are not
  ##   part of the key: ``(a*)\K`` over ``"aa"`` reports the empty span at 2
  ##   twice with different captures, and yielding it twice would replace twice
  ##   at one position.
  ##
  ## Stepping on the consumed span is where this scan parts company with
  ## Oniguruma's, which steps on the report because an ovector leaves a caller
  ## no way not to: over ``"aa"``, ``a\K`` answers twice here and once in Ruby,
  ## and a scan of ``(?<=\Ka)`` ends here and runs forever there.  Patterns
  ## without a ``\K`` report what they consumed and cannot tell the two rules
  ## apart.
  ##
  ## Both cursors belong to the scanner: ``scanNext`` moves the scan, ``takeGap``
  ## and ``takeTail`` move the output.  They part company after a match that
  ## consumed nothing, whose stepped-over character belongs to the output.
  ## ``findAll`` has no output and never asks for the gap.
  ##
  ## The cursors are byte offsets into one subject.  The scanner keeps that
  ## subject's length and raises on a string of a different one; it does not
  ## keep the subject itself, so another string of the same length is not told
  ## apart.  The check is a guard against the mistake, not a proof.
  ##
  ## Under ``rfLineMode`` the scan also keeps where the line of its last
  ## match begins and ends, so that a scan through one long line does not
  ## read to its ends on every match.  A subject rewritten in place between
  ## two calls must keep that line's ``\n`` where it was and add none inside,
  ## and must not change which of the line's bytes are well-formed UTF-8: the
  ## scan keeps that too, and where the stretch between two malformed bytes
  ## that its last match lies in begins and ends.
  ## Under ``rfCrlf`` nothing more is required: whether a ``\r`` stands
  ## before that ``\n`` is read again on every call.
  subjectLen: int ## Length of the subject the cursors point into.
  scanPos: int ## Where the next attempt starts.
  outPos: int ## Where the subject text not yet written out begins.
  prevReported: Span ## Reported span of the last yielded match, or unset.
  finished: bool ## Whether the scan has run off the end of the subject.
  started: bool
    ## Whether a search of this scan has already run.  [scanNextSole]'s reads
    ## leave it unset; until it is set, every call drops the region memo an
    ## earlier search on the context left, as the scan's first search does.
  stepLimit: int ## Step limit every search of this scan runs under.
  maxRecursionDepth: int ## Recursion limit every search runs under.
  soleHits: int ## Matches [scanNextSole] read itself.
  soleMisses: int ## Calls [scanNextSole] handed to the search.
  soleOff: bool ## Whether [scanNextSole] hands every call over.

proc initMatchScanner*(
    subject: string,
    start: int = 0,
    stepLimit: int = DefaultStepLimit,
    maxRecursionDepth: int = DefaultMaxRecursionDepth,
): MatchScanner {.inline.} =
  ## A scanner over ``subject``, positioned at ``start``, before the first
  ## match.  A ``start`` outside ``subject`` raises ``ValueError`` here rather
  ## than ending the scan later with the empty answer an exhausted scan also
  ## gives.  The limits belong to the scan, so two searches of one scan cannot
  ## run under different ones.  Each search's step budget starts over from
  ## where the scan stands.
  if start < 0 or start > subject.len:
    raise newException(ValueError, "start index out of range: " & $start)
  MatchScanner(
    subjectLen: subject.len,
    scanPos: start,
    outPos: start,
    prevReported: UnsetSpan,
    stepLimit: stepLimit,
    maxRecursionDepth: maxRecursionDepth,
  )

proc scanPos*(sc: MatchScanner): int {.inline.} =
  ## Where the next attempt will start.  A yielded match is stepped past before
  ## ``scanNext`` hands it over, so this reads past the match a caller is
  ## holding.
  ##
  ## Read-only: the scanner moves its own cursor.  A loop that wants to carry
  ## on elsewhere in the subject starts a second scanner there.
  sc.scanPos

proc advancePast(
    sc: var MatchScanner,
    subject: string,
    consumed: Span,
    stepOver: bool,
    lineMode: static bool,
): bool {.inline.} =
  ## Move ``scanPos`` past an attempt that ran over ``consumed``.
  ## ``stepOver`` forces the one-character step an attempt consuming nothing
  ## needs anyway; a suppressed repeat asks for it, since its end is where the
  ## scan already stands.  Returns false when the scan has run off the subject.
  ## Under ``rfLineMode`` the step is one byte past a malformed byte
  ## (``nextLineRunePos``).
  ##
  ## The span is passed in rather than kept on the scanner, so there is no
  ## second copy of it to get out of step with ``scanPos``.
  if stepOver or consumed.b == consumed.a:
    if consumed.b >= subject.len:
      # Nothing left to step onto: end at the end of the subject, not back
      # where this attempt began, which is already answered from.
      sc.scanPos = subject.len
      return false
    sc.scanPos =
      when lineMode:
        nextLineRunePos(subject, consumed.b)
      else:
        nextRunePos(subject, consumed.b)
  else:
    sc.scanPos = consumed.b
  sc.scanPos <= subject.len

proc checkSubject(sc: MatchScanner, subject: string) {.inline.} =
  if subject.len != sc.subjectLen:
    raise newException(
      ValueError,
      "scanner is bound to a subject of " & $sc.subjectLen & " bytes, not " &
        $subject.len,
    )

proc scanNextIn(
    sc: var MatchScanner,
    ctx: MatchContext,
    subject: string,
    regex: Regex,
    m: var Match,
    lineMode: static bool,
    fold: static bool = false,
    dist: static bool = false,
): bool {.inline.} =
  ## [scanNext], with the search and the step fixed for ``rfLineMode`` or not,
  ## for ``altScan`` ([searchFoldInto]) or not, and for a ``distExact``
  ## ([searchDistInto]) or not.
  sc.checkSubject(subject)
  while not sc.finished and sc.scanPos <= subject.len:
    when lineMode:
      searchLinesInto(
        ctx,
        subject,
        regex,
        m,
        start = sc.scanPos,
        stepLimit = sc.stepLimit,
        maxRecursionDepth = sc.maxRecursionDepth,
        # Keep the region memo; the matcher still checks the buffer pointer.
        sameSubject = sc.started,
      )
    elif dist:
      searchDistInto(
        ctx,
        subject,
        regex,
        m,
        start = sc.scanPos,
        stepLimit = sc.stepLimit,
        maxRecursionDepth = sc.maxRecursionDepth,
        sameSubject = sc.started,
      )
    elif fold:
      searchFoldInto(
        ctx,
        subject,
        regex,
        m,
        start = sc.scanPos,
        stepLimit = sc.stepLimit,
        maxRecursionDepth = sc.maxRecursionDepth,
        sameSubject = sc.started,
      )
    else:
      searchImplInto(
        ctx,
        subject,
        regex,
        m,
        start = sc.scanPos,
        stepLimit = sc.stepLimit,
        maxRecursionDepth = sc.maxRecursionDepth,
        # Keep the region memo; the matcher still checks the buffer pointer.
        sameSubject = sc.started,
      )
    sc.started = true
    if not m.found:
      sc.finished = true
      return false
    let consumed = consumedSpan(m)
    # One step of memory is enough: reported ends never decrease over a scan,
    # so an answer left behind cannot come back.  The span alone is the key --
    # telling two attempts over it apart by their captures would yield it
    # twice, which is two replacements at one position.
    # Field by field: ``==`` on two ``Span`` objects is system's generic
    # one, an out-of-line call.
    let reported = m.boundaries[0]
    if reported.a == sc.prevReported.a and reported.b == sc.prevReported.b:
      if not sc.advancePast(subject, consumed, stepOver = true, lineMode):
        sc.finished = true
        return false
      continue
    sc.prevReported = reported
    # Step past this match now rather than at the top of the next call, so
    # ``scanPos`` is true while the caller still holds the match.  Running off
    # the subject here ends the scan; this match is still handed over.
    if not sc.advancePast(subject, consumed, stepOver = false, lineMode):
      sc.finished = true
    return true
  false

proc scanNextLines(
    sc: var MatchScanner, ctx: MatchContext, subject: string, regex: Regex, m: var Match
): bool {.noinline.} =
  ## [scanNext] for an ``rfLineMode`` pattern.  Out of line, so that the
  ## scan of a whole subject pays one flag test for it and nothing else: with
  ## the test inside its loop, ``scanNext`` cost the benchmark +0.6% of its
  ## instructions.
  if not sc.started:
    # The scan's first search makes no promise ([forgetLine]).
    forgetLine(ctx)
  scanNextIn(sc, ctx, subject, regex, m, true)

proc scanNextFold(
    sc: var MatchScanner, ctx: MatchContext, subject: string, regex: Regex, m: var Match
): bool {.noinline.} =
  ## [scanNext] for a pattern with ``altScan`` ([searchFoldInto]), or with
  ## a ``distExact`` ([searchDistInto]).
  forgetLine(ctx)
  if regex.distExact.active:
    scanNextIn(sc, ctx, subject, regex, m, false, dist = true)
  else:
    scanNextIn(sc, ctx, subject, regex, m, false, fold = true)

const SoleMissRatio = 32
  ## [scanNextSole] stands down for the rest of a scan once its hand-overs at
  ## a character no memo answers ([WideNever]), times this, pass the matches
  ## it read itself, from the second hand-over on: there each hand-over reads
  ## its stretch twice.  One at the step limit's window does not count: it
  ## read at most a quarter of the limit, and stands for nothing about the
  ## text.  Nor does one before the leaf's memo is made: those are at most
  ## ``WideMemoAfter`` for the pattern.

type SoleAnswer = enum
  saNone ## No match is left: the scan has ended.
  saFound ## A match is in ``m``.
  saHandOver ## The search answers this call.

template soleHandOver(sc: var MatchScanner): SoleAnswer =
  ## A hand-over at a character [scanNextSole] could not answer.
  inc sc.soleMisses
  # The first hand-over alone never stands down: a byte-order mark or one
  # emoji at the top of an ASCII file would cost the whole scan.
  if sc.soleMisses > 1 and sc.soleMisses * SoleMissRatio > sc.soleHits:
    sc.soleOff = true
  saHandOver

const
  WideUnknown = -2 ## [soleWideEnd]: the leaf has not answered on this code point yet.
  WideNever = -3
    ## [soleWideEnd]: no memo answers this character: four bytes, a stray or
    ## malformed byte, an overlong form below U+0080, or cut by the
    ## subject's end.
  WideCut = -4
    ## [soleWideEnd]: the character runs past ``readEnd`` before the
    ## subject's end, the step limit's window: a plain hand-over, which says
    ## nothing about the text ([SoleMissRatio]).

proc soleWideEnd(
    subject: string, p, readEnd: int, memo: ptr WideMemoObj, skip: var int
): int {.inline.} =
  ## The end of the leaf's repetition on the character of two or three bytes
  ## at ``p``, as the leaf's [WideMemo] recorded it: ``p`` plus its length,
  ## or -1 when the leaf refuses it, with ``skip`` that length either way.
  ## Otherwise [WideUnknown], [WideNever] or [WideCut].  The memo's code point is the
  ## one the engine's ``wideEnd`` decodes; the continuation bytes are checked
  ## here as well, so the character is one whose bytes a failed search start
  ## steps over together.
  let b0 = subject[p].uint8
  if b0 < 0xC2'u8 or b0 >= 0xF0'u8:
    return WideNever
  let w = if b0 < 0xE0'u8: 2 else: 3
  if p + w > readEnd:
    return (if p + w <= subject.len: WideCut else: WideNever)
  let b1 = subject[p + 1].uint8
  if (b1 and 0xC0'u8) != 0x80'u8:
    return WideNever
  var code: int
  if w == 2:
    code = (int(b0 and 0x1F'u8) shl 6) or int(b1 and 0x3F'u8)
  else:
    let b2 = subject[p + 2].uint8
    if (b2 and 0xC0'u8) != 0x80'u8:
      return WideNever
    code =
      (int(b0 and 0x0F'u8) shl 12) or (int(b1 and 0x3F'u8) shl 6) or int(b2 and 0x3F'u8)
  if code < 0x80:
    return WideNever
  if memo == nil:
    return WideUnknown
  let page = widePage(memo, code)
  if page[].len == 0:
    return WideUnknown
  let row = wideRow(page, code)
  let bit = wideBit(code)
  if (row.known and bit) == 0:
    return WideUnknown
  skip = w
  if (row.held and bit) != 0:
    p + w
  else:
    -1

proc soleWideFill(
    regex: Regex, subject: string, p: int, memo: ptr WideMemoObj, skip: var int
): int {.noinline.} =
  ## [soleWideEnd] for a character it found [WideUnknown], answered by
  ## ``wideLeafHolds`` and recorded in the memo, its page made if need be.
  let b0 = subject[p].uint8
  let w = if b0 < 0xE0'u8: 2 else: 3
  var code: int32
  var next: int
  discard decodeAt(subject, p, code, next)
  let page = widePage(memo, code)
  if page[].len == 0:
    allocWidePage(page[])
  let row = wideRow(page, code)
  let bit = wideBit(code)
  let leaf {.cursor.} = regex.nodes[regex.soleScan.leaf]
  let held = wideLeafHolds(leaf, code, w, regex.flags)
  when not defined(release):
    checkWideLeafHolds(leaf, subject, p, regex.flags, held)
  row.known = row.known or bit
  skip = w
  if held:
    row.held = row.held or bit
    p + w
  else:
    -1

proc scanNextSoleWide(
    sc: var MatchScanner,
    subject: string,
    regex: Regex,
    m: var Match,
    readEnd: int,
    runStart0, pos0: int,
): SoleAnswer {.noinline.} =
  ## [scanNextSole] from a byte past ASCII at ``pos0``: between runs when
  ## ``runStart0`` is -1, else inside the run from ``runStart0``, every
  ## character of which so far is ASCII.  Characters of two or three bytes
  ## are answered from the leaf's [WideMemo] ([soleWideEnd]), and the run
  ## counts characters, not bytes, against ``qmin`` and ``qmax``.  Hands
  ## over at a character the memo does not answer.  Out of line: an ASCII
  ## text's scan does not pay for it.
  let ss {.cursor.} = regex.soleScan
  let n = subject.len
  # Borrowed, as the engine's ``wideMemoFor`` does: a ``ref`` local costs a
  # reference count each way.
  var memo = cast[ptr WideMemoObj](regex.leafGates[ss.leaf].wide)
  template unknown(): int =
    # Made here once ``WideMemoAfter`` asks were counted, the search's and
    # these together, as the search makes it: a leaf the search never asks
    # about past ASCII (``\d`` between runs) still gets one.  Before that
    # the search answers, and the hand-over says nothing about the text.
    if memo == nil:
      if not soleMemoAsk(regex, ss.leaf, WideMemoAfter):
        return saHandOver
      memo = cast[ptr WideMemoObj](regex.leafGates[ss.leaf].wide)
    soleWideFill(regex, subject, p, memo, skip)

  var runStart = runStart0
  var p = pos0
  var count =
    if runStart >= 0:
      pos0 - runStart0
    else:
      0
  var skip = 0
  while true:
    if runStart < 0:
      # The next start: a byte the gate takes, or a character the memo holds.
      while p < readEnd:
        let b = subject[p].uint8
        if b < 0x80'u8:
          if b in ss.accept:
            break
          if ss.gap.runs > 0:
            # The rest of an ASCII stretch in one call, as [scanNextSole]
            # reads it: byte by byte, a leaf that takes no ASCII byte
            # (``\p{Han}``) read mostly-ASCII text 7-10x slower than the
            # search.
            let hit = findAnyByte(
              cast[ptr UncheckedArray[char]](unsafeAddr subject[0]),
              p + 1,
              readEnd,
              ss.gapSet,
              ss.gap,
            )
            p = if hit < 0: readEnd else: hit
          else:
            inc p
        else:
          var r = soleWideEnd(subject, p, readEnd, memo, skip)
          if r == WideUnknown:
            r = unknown()
          if r >= 0:
            break
          if r == WideNever:
            return soleHandOver(sc)
          if r == WideCut:
            return saHandOver
          p += skip
      if p >= readEnd:
        if readEnd < n:
          return saHandOver
        sc.finished = true
        m.found = false
        m.startChar = -1
        if m.boundaries.len > 0:
          m.boundaries.setLen(0)
        return saNone
      runStart = p
      count = 0
    # The run: as long as the gate or the memo takes characters, up to qmax.
    var cut = false
    while true:
      if ss.qmax >= 0 and count >= ss.qmax:
        break
      if p >= readEnd:
        cut = true
        break
      let b = subject[p].uint8
      if b < 0x80'u8:
        if b notin ss.accept:
          break
        inc p
      else:
        var r = soleWideEnd(subject, p, readEnd, memo, skip)
        if r == WideUnknown:
          r = unknown()
        if r == -1:
          break
        if r == WideNever:
          return soleHandOver(sc)
        if r == WideCut:
          return saHandOver
        p = r
      inc count
    if cut and p < n:
      # Cut by ``readEnd``: the run may go on past what may be read here.
      return saHandOver
    if count >= ss.qmin:
      break
    runStart = -1
  inc sc.soleHits
  m.found = true
  m.startChar = runStart
  if m.boundaries.len != 1:
    m.boundaries.setLen(1)
  m.boundaries[0] = Span(a: runStart, b: p)
  sc.prevReported = m.boundaries[0]
  sc.scanPos = p
  saFound

proc scanNextSoleRun(
    sc: var MatchScanner,
    subject: string,
    regex: Regex,
    m: var Match,
    readEnd, pos0: int,
): SoleAnswer {.noinline.} =
  ## [scanNextSole] from ``pos0``, where a run short of ``qmin`` ended, under
  ## ``SoleScan.minRun``: the next start is looked for by that many bytes at
  ## once ([minRunStart]).  Out of line and returned from: as a call inside
  ## that loop it cost ``\w+``, which never comes here, 4% more instructions.
  let ss {.cursor.} = regex.soleScan
  var wide: bool
  let p = minRunStart(
    cast[ptr UncheckedArray[char]](subject.cstring),
    pos0,
    readEnd,
    readEnd,
    ss.minRun,
    wide,
  )
  if wide:
    return scanNextSoleWide(sc, subject, regex, m, readEnd, -1, p)
  if p >= readEnd:
    if readEnd < subject.len:
      return saHandOver
    sc.finished = true
    m.found = false
    m.startChar = -1
    if m.boundaries.len > 0:
      m.boundaries.setLen(0)
    return saNone
  # ``qmin`` bytes from ``p`` are the run's.
  let limit =
    if ss.qmax < 0:
      readEnd
    else:
      min(readEnd, p + ss.qmax)
  var e = p + ss.qmin
  while e < limit and subject[e].uint8 in ss.accept:
    inc e
  if e < limit:
    if subject[e].uint8 >= 0x80'u8:
      return scanNextSoleWide(sc, subject, regex, m, readEnd, p, e)
  elif e < subject.len and e - p != ss.qmax:
    # Cut by ``readEnd``, as in [scanNextSole].
    return saHandOver
  inc sc.soleHits
  m.found = true
  m.startChar = p
  if m.boundaries.len != 1:
    m.boundaries.setLen(1)
  m.boundaries[0] = Span(a: p, b: e)
  sc.prevReported = m.boundaries[0]
  sc.scanPos = e
  saFound

proc scanNextSole(
    sc: var MatchScanner, subject: string, regex: Regex, m: var Match
): SoleAnswer {.noinline.} =
  ## [scanNext] for a pattern with a [SoleScan]: the next match read here,
  ## as the search would find it.  The search's attempt at a start takes the
  ## longest run of characters the leaf takes, capped at ``qmax``, and holds
  ## when that is at least ``qmin`` long; one that fails moves on past the
  ## run, every start inside it failing too, and a start at a character the
  ## leaf refuses moves on past the whole character.  So the match is the
  ## first run from ``scanPos`` at least ``qmin`` long, cut at ``qmax``.
  ## ASCII bytes are read here; from the first byte past ASCII on,
  ## [scanNextSoleWide] reads.  Out of line, as [scanNextFold].
  ##
  ## Hands the call to the search, from ``scanPos``, at a character
  ## [scanNextSoleWide] cannot answer, and where the search could charge its
  ## step limit: what is read here
  ## stays within a quarter of the limit less four, and the search charges
  ## at most three steps a byte over it (a repetition each, a failed one and
  ## the repeat's own at each start) and two at the subject's end, so no
  ## search it answers for would raise.
  ## Charges no steps: ``stepsUsed`` is left as the last search left it.
  ## Leaves ``started`` unset: until the scan's first search, [scanNext]
  ## drops the region memo on every call answered here.
  ##
  ## The caller runs the search on ``saHandOver``: called from here too,
  ## ``scanNextIn`` lost its inlining into ``scanNext``, and every other
  ## pattern's scan paid 1-9% more instructions.
  sc.checkSubject(subject)
  if sc.finished or sc.scanPos > subject.len:
    return saNone
  let ss {.cursor.} = regex.soleScan
  let n = subject.len
  var readEnd = n
  if sc.stepLimit > 0:
    # Four steps for the attempts that read no byte (one at the subject's
    # end charges two): below that even a search over nothing may raise.
    if sc.stepLimit < 4:
      return saHandOver
    let room = (sc.stepLimit - 4) div 4
    if room < n - sc.scanPos:
      readEnd = sc.scanPos + room
  var p = sc.scanPos
  var e: int
  while true:
    # The next start: a byte the gate takes.
    if ss.gap.runs > 0:
      if p < readEnd:
        let hit = findAnyByte(
          cast[ptr UncheckedArray[char]](unsafeAddr subject[0]),
          p,
          readEnd,
          ss.gapSet,
          ss.gap,
        )
        p = if hit < 0: readEnd else: hit
        if p < readEnd and subject[p].uint8 >= 0x80'u8:
          return scanNextSoleWide(sc, subject, regex, m, readEnd, -1, p)
    else:
      while p < readEnd:
        let b = subject[p].uint8
        if b in ss.accept:
          break
        if b >= 0x80'u8:
          return scanNextSoleWide(sc, subject, regex, m, readEnd, -1, p)
        inc p
    if p >= readEnd:
      if readEnd < n:
        return saHandOver
      # No start left: the search finds nothing, and the scan ends.
      sc.finished = true
      m.found = false
      m.startChar = -1
      if m.boundaries.len > 0:
        m.boundaries.setLen(0)
      return saNone
    let limit =
      if ss.qmax < 0:
        readEnd
      else:
        min(readEnd, p + ss.qmax)
    e = p + 1
    while e < limit and subject[e].uint8 in ss.accept:
      inc e
    if e < limit:
      if subject[e].uint8 >= 0x80'u8:
        return scanNextSoleWide(sc, subject, regex, m, readEnd, p, e)
    elif e < n and e - p != ss.qmax:
      # Cut by ``readEnd``, not by ``qmax`` or the subject's end: the run may
      # go on past what may be read here.
      return saHandOver
    if e - p >= ss.qmin:
      break
    p = e
    # Not for a short run right at the scan's start: the next is as likely
    # long enough, and reading it twice cost ``\w{5,}`` 20%.  Told by the
    # distance: a local for it cost ``\w+`` up to 0.8% more instructions.
    if ss.minRun != nil and e - sc.scanPos >= ss.qmin:
      return scanNextSoleRun(sc, subject, regex, m, readEnd, p)
  inc sc.soleHits
  m.found = true
  m.startChar = p
  if m.boundaries.len != 1:
    m.boundaries.setLen(1)
  m.boundaries[0] = Span(a: p, b: e)
  # A run is never empty, so it neither repeats the last report nor needs the
  # step past an empty match: the scan resumes at its end.
  sc.prevReported = m.boundaries[0]
  sc.scanPos = e
  saFound

proc scanNext*(
    sc: var MatchScanner, ctx: MatchContext, subject: string, regex: Regex, m: var Match
): bool =
  ## Write the next match of the scan into ``m`` and report whether there was
  ## one.  Advances past the previous match first, so the loop around it is
  ## ``while scanNext(sc, ...): <use m>`` with no cursor arithmetic of its own.
  ##
  ## A match whose reported span repeats the previous one is stepped past
  ## rather than handed back.
  ##
  ## ``subject`` must be the string the scanner was initialized over: one of a
  ## different length raises ``ValueError``, one of the same length is not told
  ## apart -- see ``MatchScanner``.
  ##
  ## A call answered without running a search, as a [SoleScan] pattern's
  ## mostly is, leaves ``stepsUsed`` as the last search left it.
  if rfLineMode in regex.flags:
    return scanNextLines(sc, ctx, subject, regex, m)
  if regex.altScan:
    return scanNextFold(sc, ctx, subject, regex, m)
  # No search here reads the line memo, so it is dropped on every call, which
  # costs a store; testing for the scan's first call cost the benchmark +0.15%
  # of its instructions.
  forgetLine(ctx)
  if regex.hasSoleScan and not sc.soleOff:
    if not sc.started:
      # The scan makes no promise until its first search: a call answered
      # here must drop the region memo as that search would ([forgetRegion]).
      forgetRegion(ctx)
    let a = scanNextSole(sc, subject, regex, m)
    if a != saHandOver:
      return a == saFound
  scanNextIn(sc, ctx, subject, regex, m, false)

proc takeGap*(sc: var MatchScanner, m: Match): Span =
  ## The run of subject text before ``m`` that no match covered; the output
  ## cursor moves past what ``m`` reports, so a replacing loop writes this span,
  ## then the replacement, and owes the cursor nothing.
  ##
  ## The gap ends at the *reported* start, so a plain ``\K`` leaves what it
  ## dropped in the output.  Inside a lookbehind that start can sit behind text
  ## already written out; the gap is clamped at the output cursor, so a match
  ## only ever replaces what is left.
  ##
  ## A match that is not there covers nothing and moves nothing: the answer is
  ## the empty span at the cursor.
  if not m.found or m.boundaries.len == 0:
    return Span(a: sc.outPos, b: sc.outPos)
  let reported = m.boundaries[0]
  result = Span(a: sc.outPos, b: max(reported.a, sc.outPos))
  sc.outPos = max(sc.outPos, reported.b)

proc takeTail*(sc: var MatchScanner, subject: string): Span =
  ## Everything the scan left behind: the text after the last match, and
  ## whatever a match that consumed nothing made it step over.  The cursor ends
  ## at the end of the subject, so asking twice answers empty the second time.
  sc.checkSubject(subject)
  result = Span(a: min(sc.outPos, subject.len), b: subject.len)
  sc.outPos = subject.len

iterator findAll*(
    subject: string,
    regex: Regex,
    stepLimit: int = DefaultStepLimit,
    maxRecursionDepth: int = DefaultMaxRecursionDepth,
): Match =
  ## Yield the matches of a left-to-right scan.
  ##
  ## The scan never stands still and never repeats an answer, but the spans it
  ## yields stay non-overlapping only without a ``\K``: inside a lookbehind one
  ## reports text behind the position the scan stands at.  What the attempts
  ## consumed does not overlap -- see ``Match.startChar``.
  ##
  ## Every attempt that can still make progress is reached, which over a
  ## trailing ``\K`` is further than Oniguruma's own scan reaches: ``a\K`` over
  ## ``"aa"`` yields twice here and once in Ruby.  See ``MatchScanner``.
  var sc = initMatchScanner(
    subject, stepLimit = stepLimit, maxRecursionDepth = maxRecursionDepth
  )
  let ctx = newMatchContext(regex.captureCount)
  var m: Match
  while scanNext(sc, ctx, subject, regex, m):
    yield m

func groupNumber(s: string, a, b: int, captureCount: int): int =
  ## The group the digits ``s[a ..< b]`` number, or -1 past the last group or
  ## when a non-digit is among them.  Once past the last group the reference is
  ## invalid whatever digits follow, so stop accumulating there: a long run of
  ## digits would overflow.
  result = 0
  for i in a ..< b:
    if s[i] notin {'0' .. '9'}:
      return -1
    if result <= captureCount:
      result = result * 10 + ord(s[i]) - ord('0')
  if result > captureCount:
    result = -1

type TemplatePart = object
  ## Literal text, then the group to write after it, or -1 for none.
  text: string
  group: int

proc parseTemplate(repl: string, regex: Regex): seq[TemplatePart] =
  ## Split a ``replace`` template into literal text and group references once,
  ## before the scan, so an invalid reference raises whether or not the subject
  ## matches.
  var text = ""
  var i = 0
  while i < repl.len:
    if repl[i] == '$' and i + 1 < repl.len:
      i += 1
      if repl[i] == '$':
        text.add '$'
        i += 1
      elif repl[i] in {'0' .. '9'}:
        # Support multi-digit: $12 etc.
        let start = i
        while i < repl.len and repl[i] in {'0' .. '9'}:
          i += 1
        let n = groupNumber(repl, start, i, regex.captureCount)
        if n < 0:
          raise newException(
            RegexError, "invalid replacement reference '$" & repl[start ..< i] & "'"
          )
        result.add TemplatePart(text: text, group: n)
        text = ""
      elif repl[i] == '{':
        i += 1
        var name = ""
        while i < repl.len and repl[i] != '}':
          name.add repl[i]
          i += 1
        if i >= repl.len:
          raise newException(RegexError, "unterminated ${...} in replacement string")
        i += 1 # skip }
        # A group name cannot start with a digit, so a digit starts a number.
        let idx =
          if name.len > 0 and name[0] in {'0' .. '9'}:
            groupNumber(name, 0, name.len, regex.captureCount)
          else:
            captureIndex(regex, name)
        if idx < 0:
          raise
            newException(RegexError, "invalid replacement reference '${" & name & "}'")
        result.add TemplatePart(text: text, group: idx)
        text = ""
      else:
        text.add '$'
        text.add repl[i]
        i += 1
    else:
      text.add repl[i]
      i += 1
  if text.len > 0:
    result.add TemplatePart(text: text, group: -1)

proc replace*(
    subject: string,
    regex: Regex,
    repl: string,
    count: int = 0,
    stepLimit: int = DefaultStepLimit,
    maxRecursionDepth: int = DefaultMaxRecursionDepth,
): string =
  ## Replace matches with `repl`. Supports $0, $1...$99+, ${1}, ${name}, $$.
  ## Multi-digit group refs are greedy: $12 means group 12, not group 1 + "2".
  ## Use ${1}2 for group 1 followed by literal "2". count=0 means replace all.
  ##
  ## ``$N`` and ``${N}`` number named groups too, though a pattern with named
  ## groups forbids ``\k<N>``.  An invalid reference raises ``RegexError`` even
  ## when nothing matches.
  ##
  ## A match replaces what it *reports*, so a ``\K`` leaves what it dropped in
  ## the output.  Where two reports overlap, subject text still passes into the
  ## output once and in order: the earlier replacement stands and the later one
  ## replaces the rest.  The replacement text is not bound by that -- ``$0``
  ## writes what the report covers, which across an overlap is text already
  ## written, so there the identity replacement is not the identity:
  ## ``replace("abcabcabc", re("c(?<=\\Kabcabc)"), "$0")`` answers
  ## ``"abcabcabcabc"``.
  ##
  ## A pattern reporting less than it consumed replaces at more positions than
  ## Ruby's ``gsub``, which scans by the reported end:
  ## ``replace("aa", re("a\\K"), "-")`` answers ``"a-a-"`` where ``gsub``
  ## answers ``"a-a"``.  See ``MatchScanner``.
  result = ""
  let parts = parseTemplate(repl, regex)
  var sc = initMatchScanner(
    subject, stepLimit = stepLimit, maxRecursionDepth = maxRecursionDepth
  )
  var replaced = 0
  var m: Match
  let ctx = newMatchContext(regex.captureCount)
  while scanNext(sc, ctx, subject, regex, m):
    let gap = sc.takeGap(m)
    result.add subject[gap.a ..< gap.b]
    for part in parts:
      result.add part.text
      if part.group >= 0:
        # Group exists but may not have participated — empty string is correct.
        result.add captureText(m, part.group, subject).get("")
    inc replaced
    if count > 0 and replaced >= count:
      break
  let tail = sc.takeTail(subject)
  result.add subject[tail.a ..< tail.b]

proc replace*(
    subject: string,
    regex: Regex,
    fn: proc(m: Match, s: string): string,
    count: int = 0,
    stepLimit: int = DefaultStepLimit,
    maxRecursionDepth: int = DefaultMaxRecursionDepth,
): string {.effectsOf: fn.} =
  ## Replace matches using a callback function.  The output rule is the one
  ## the template ``replace`` above states.
  ##
  ## Takes on ``fn``'s effects: with a ``gcsafe`` callback it is ``gcsafe``,
  ## and it raises what ``fn`` raises in addition to its own ``RegexError``
  ## and ``RegexLimitError``.
  result = ""
  var sc = initMatchScanner(
    subject, stepLimit = stepLimit, maxRecursionDepth = maxRecursionDepth
  )
  var replaced = 0
  var m: Match
  let ctx = newMatchContext(regex.captureCount)
  while scanNext(sc, ctx, subject, regex, m):
    let gap = sc.takeGap(m)
    result.add subject[gap.a ..< gap.b]
    result.add fn(m, subject)
    inc replaced
    if count > 0 and replaced >= count:
      break
  let tail = sc.takeTail(subject)
  result.add subject[tail.a ..< tail.b]

proc split*(
    subject: string,
    regex: Regex,
    maxSplit: int = 0,
    stepLimit: int = DefaultStepLimit,
    maxRecursionDepth: int = DefaultMaxRecursionDepth,
): seq[string] =
  ## Split subject by regex matches.
  ##
  ## A separator is what the match *reports*, so a ``\K`` leaves what it
  ## dropped in the field before it.  Where a report reaches back over a field
  ## already taken, that field stands and the next one starts after the
  ## separator: the fields, plus the text the separators removed, reconstruct
  ## the subject.  What the separators *report* can be more than that text,
  ## since two reports can overlap --
  ## ``split("abcabcabc", re("c(?<=\\Kabcabc)"))`` answers three empty fields
  ## with separators reported at ``0 .. 6`` and ``3 .. 9``.
  result = @[]
  var sc = initMatchScanner(
    subject, stepLimit = stepLimit, maxRecursionDepth = maxRecursionDepth
  )
  var splits = 0
  var m: Match
  let ctx = newMatchContext(regex.captureCount)
  while maxSplit <= 0 or splits < maxSplit:
    if not scanNext(sc, ctx, subject, regex, m):
      break
    let gap = sc.takeGap(m)
    result.add subject[gap.a ..< gap.b]
    # Add capture groups to result (like Python re.split)
    for i in 1 ..< m.boundaries.len:
      let b = m.boundaries[i]
      if b.a >= 0:
        result.add subject[b.a ..< b.b]
      else:
        result.add ""
    inc splits
  let tail = sc.takeTail(subject)
  result.add subject[tail.a ..< tail.b]
