## Backtracking regex matching engine.
## Uses an explicit frame stack on ``MatchContext`` for continuation
## passing, giving correct backtracking through alternations,
## quantifiers, and flag groups without per-call closure allocations.

import std/[unicode, tables, macros, bitops]
from std/strutils import find
from std/typetraits import supportsCopyMem

import types, unicode_utils, stackguard, leafgate, fold_unravel, word_edge, byte_scan

# Re-exported so callers can read the compiled-in budget (used by tests).
export stackguard.MaxStackBytes

const CapDirtyMax = 16
  ## Writes [noteCapWrite] records slot by slot before ``resetForPosition``
  ## clears the whole vector instead.  A match of a TypeScript pattern of a
  ## hundred groups writes a few, and clearing them all after it was most of
  ## the clears' cost; an attempt that writes more is rarer and dearer anyway.
const CapDirtyAll = CapDirtyMax + 1 ## ``capDirtyLen`` for "clear every slot".

type
  ContId = int32
    ## Index into ``MatchContext.frames`` identifying a continuation.
    ## ``TrueCont`` (-1) is the sentinel for "no further work, succeed".

  CapOff = distinct int32
    ## Where a capture snapshot's slot starts on ``MatchContext.capSaves``,
    ## counted in ``Span`` elements.  A slot is ``ctx.captures.len`` elements
    ## wide, not one; distinct so that ``off + 1`` does not compile and the
    ## width stays inside ``releaseTo`` / ``retainSlot`` / ``capturesBackTo``.

  ContKind = enum
    ## Continuation kinds.  Each kind encodes a specific post-match
    ## action that closures used to perform via captured locals.
    ckSeqContinue ## After a child node, resume the next sibling.
    ckCapture ## After capture body, write capture span and chain.
    ckGroup ## After group body, restore flags before chaining.
    ckFlagGroup ## After flag group body, restore flags / grapheme mode.
    ckQuantGreedyMore ## Greedy quantifier: try one more rep, then fall back.
    ckQuantLazyMore ## Lazy quantifier: try one more rep, then fall back.
    ckRestoreAbsentEnd ## Absent abExpression: widen ``absentEnd`` back after ``expr``.
    ckEndCheckPos ## Lookbehind: succeed iff ctx.pos == targetPos.
    ckFindLongestRec ## findLongest top level: record longest, return false.
    ckCallReturn ## After a called body, leave the call: depths, caller's flags.

  Frame = object
    ## Continuation frame. Frames live in a flat ``seq`` on ``MatchContext``;
    ## ``parent`` chains them. A frame names an AST node by [NodeId] rather
    ## than holding one -- see ``Choice`` below for what that buys.
    parent: ContId
    case kind: ContKind
    of ckSeqContinue:
      sNode: NodeId ## parent nkConcat node (children walked by idx)
      sIdx: int32 ## next child index to match
    of ckCapture:
      cCapIdx: int32
      cIndex: int32
      cMyDepth: int32
      cOpened: int32 ## [openStamp] of this entry; the close records it.
      cStartPos: int
      cSavedFlags: RegexFlags
    of ckGroup:
      grpSavedFlags: RegexFlags
    of ckFlagGroup:
      fgSavedFlags: RegexFlags
      fgSavedGM: GraphemeMode
    of ckQuantGreedyMore, ckQuantLazyMore:
      qBody: NodeId
      qMinRep: int32
      qMaxRep: int32
      qCount: int32
      qPure: bool
        ## Mirror of the quantifier's ``quantBodyPure``: the repetition is
        ## re-entered from this frame, with the node no longer in hand, so the
        ## verdict travels along. Sits in ``qCount``'s padding, so ``Frame``
        ## does not grow.
      qSnap: CapOff
        ## The captures as this iteration found them: the slot of the rollback
        ## the repetition left behind it, or ``NoCapOff`` for a pure body,
        ## which writes none.  Read only where the iteration consumed nothing
        ## ([emptyPassProgressed]).  In the same padding as ``qPure``.
      qSavedPos: int
    of ckRestoreAbsentEnd:
      reSavedEnd: int
      reAbsentPos: int
    of ckEndCheckPos:
      ecpTargetPos: int
    of ckFindLongestRec:
      flStartPos: int
    of ckCallReturn:
      crFlags: RegexFlags ## The caller's flags, put back on the way out.

  Subject = object
    ## Non-owning view of the subject string: starting a search must not
    ## copy it, or a findAll loop turns quadratic.  Borrows the caller's
    ## buffer and is only valid for one matcher entry point call.
    data: ptr UncheckedArray[char]
    size: int

  MatchContext* {.acyclic.} = ref object
    ## Caller-owned matcher scratch buffer (engine-private, not thread-safe).
    ## Reuse across searches to keep seq capacity. ``{.acyclic.}``: nothing
    ## reachable links back.
    subject: Subject
    pos: int
    flags: RegexFlags
    captures: seq[Span]
    searchStart: int
    matchOptions: MatchOptions
    keepStart: int
    regex: ptr Regex
      ## Borrowed for one matcher entry point, exactly like ``subject``:
      ## holding the value would make ``resetForRegex`` deep-copy the pattern
      ## string and the group tables, which a findAll loop pays per search,
      ## not per pattern.  Each entry point passes the address of its own
      ## ``regex`` parameter, whose frame outlives every read below, and
      ## clears it again on the way out.  Only matching code may read it,
      ## and only past ``resetForRegex``: an entry point's quick-reject
      ## return runs before the reset and has to read the parameter
      ## directly.
    trackCaptureStacks: bool
      ## Mirror of ``Regex.levelBackrefs``: when false, both capture-history
      ## write sites -- ``runCapture`` and the ``ckCapture`` arm of
      ## ``runMachine``, which is the path the common case actually runs --
      ## skip the per-group history entirely.  The two have to stay in step:
      ## each records ``-1`` for the stack depth so ``chUndoCapture`` skips
      ## the matching restore.
    trackOpenOrder: bool
      ## Mirror of ``Regex.openOrder``: when true, ``captures`` also holds an
      ## [openedSlot] for each of ``Regex.openedGroups``, written by the same
      ## two sites.
    openClock: int32 ## The last [openStamp] handed out this attempt.
    trackCloses: bool
      ## ``trackCaptureStacks or trackOpenOrder``: the loop's close tests
      ## this once, so a pattern with neither pays one test for both.
    openedBase: int32
      ## [openedSlot] less the group number: ``groupSlots`` less the first of
      ## ``Regex.openedGroups``.  In ``trackCloses``'s padding, so the fields
      ## after it keep their offsets: moving them measured up to 0.7% on
      ## items with no reference.
    groupSlots: int ## The slots of ``captures`` that hold groups, the whole match first.
    capturesLen: int
      ## ``captures.len``: ``groupSlots``, and under ``trackOpenOrder`` the
      ## [openedSlot]s past them.  Set once per tree in ``resetForRegex``:
      ## working it out per bind measured up to 0.7% dearer on items with no
      ## reference.
    absentEnd: int
      ## The end the absent operator narrows: ``(?~|absent)`` and
      ## ``(?~|absent|expr)`` move it in, the range clear ``(?~|)`` puts it
      ## back at the end of the subject.  ``(?~)`` is not a clear -- it is
      ## the absent function with an empty pattern, and leaves this alone, as
      ## Oniguruma's does.  Like ``lookLimit`` it bounds consumption, not the
      ## zero-width shapes: ``$``, ``\z``, ``\Z`` and ``\b`` answer from the
      ## real subject, as Oniguruma's do -- its absent operator moves only
      ## ``right_range``, which they do not read.  The one exception is ``\b``
      ## at position 0; see [matchWordBoundary].
    lookLimit: int
      ## The window a running look-behind body may not consume past, or
      ## ``NoLookLimit`` outside one.  Bounds consumption only, apart from
      ## ``\b`` at position 0 ([matchWordBoundary]).
      ##
      ## Written by [enterLookaroundBody], by [lookbehindBodyEndsAt] putting
      ## back what it found, and by the per-search resets.  A look-behind
      ## *narrows* rather than replaces: a nested one reads the same span its
      ## enclosing body is clipped to, and one that needs no window of its own
      ## keeps running under the enclosing clip, which is what Oniguruma does
      ## with ``right_range``.  A look-ahead is the exception and replaces it
      ## with ``NoLookLimit``; [enterLookaroundBody] has the list.  How far the
      ## matcher may consume is [subjectEnd], which derives from this and
      ## ``absentEnd`` rather than being stored beside them.
    absentScan: int
      ## Nesting depth of a running absent-pattern scan -- the walk that looks
      ## for the first position an absent operator's own pattern matches.
      ## Zero outside one, and cleared again for any body whose backtracking
      ## its caller discards ([matchDiscardedBody]).
      ##
      ## While it is above zero, an absent operator refuses ([absentSuppressed]).
      ## Oniguruma reaches the same answer by construction rather than by a
      ## flag: it compiles ``(?~X)`` into a loop that narrows the range and
      ## then fails on purpose, so that a *nested* absent operator, whose own
      ## tail restores the range as the failure unwinds through it, takes the
      ## narrowing back with it.  A path holding one therefore never narrows,
      ## which is what refusing the path amounts to here -- and a path that
      ## can reach the same match without one still narrows, since the scan
      ## simply backtracks into it.
    recursionDepth: int
      ## Subroutine calls open, held under ``maxRecursionDepth``: Oniguruma's
      ## ``subexp_call_nest_counter``.
    captureStacks: seq[seq[Span]]
      ## per-group capture history for recursion-level backrefs
    groupRecursionDepth: seq[int] ## per-group recursion depth counter
    steps: int ## match step counter for ReDoS protection
    graphemeMode: GraphemeMode ## current grapheme mode from (?y{g}) or (?y{w})
    stepLimit: int
      ## Where ``steps`` raises.  A search loop may raise it to the budget of
      ## the attempt it runs ([stepBudget]); it is never above that budget.
    attemptStepLimit: int
      ## The caller's step limit for one attempt (``int.high`` = unlimited).
    budgetOrigin: int
      ## Where the search started; its step budget grows with every block of
      ## bytes an attempt's start has moved away from here ([stepBudget]).
    rerunCount: int ## Backs [stepReruns]; nothing resets it.
    maxRecursionDepth: int
      ## The calls that may be open at once, one fewer than asked when a
      ## ``\g<0>`` makes the whole pattern a call ([Regex.wholeCalled]), so
      ## a match starts one deep as in Oniguruma: cheaper than starting
      ## ``recursionDepth`` at 1 on every attempt.  Such a pattern under a
      ## limit below one never gets here: the entry points refuse it first
      ## ([callLimitRefuses]).  A negative limit counts as 0, so the
      ## subtraction cannot wrap.
    calloutCounters: Table[string, int] ## (*COUNT) / (*MAX) tag counters
    callDepth: int
      ## ``matchNodeRecursive`` nesting depth. Paces the stack sampling and
      ## guards debug builds under ``TrackCallDepth``.
    chainDepth: int
      ## Native frames currently held by ``runCont`` chain links (two for a
      ## capture link). Held-frame count, not total work; read only under
      ## ``TrackCallDepth``.
    stackBase: int
      ## Search start frame for ``stackUsed``. Recorded per start position to
      ## stay close to the running frame.
    captureStacksDirty: bool
      ## true when at least one ``captureStacks[i]`` is non-empty, letting
      ## ``resetForPosition`` skip the per-group ``setLen(0)`` loop in the
      ## common case.
    capDirty: array[CapDirtyMax, int32]
      ## The slots of ``captures`` written since the last clear, in the order
      ## written, repeats included: the first ``capDirtyLen`` of them.
    capDirtyLen: int
      ## How many of ``capDirty`` are live: 0 when ``captures`` holds only
      ## ``UnsetSpan``, letting ``resetForPosition`` skip the clear, and
      ## ``CapDirtyAll`` when any slot may hold something else.  Every site
      ## that writes a capture span notes its slot ([noteCapWrite]); a copy
      ## back from ``capSaves`` or an undo needs none, since what it puts back
      ## went through one of those sites since the clear, or is ``UnsetSpan``.
    groupDepthDirty: bool
      ## true when some ``groupRecursionDepth[i]`` may be non-zero. Only
      ## subexpression recursion ever increments one.
    calloutsDirty: bool
      ## true when ``calloutCounters`` may hold a tag, letting
      ## ``resetForPosition`` skip ``Table.len``, an out-of-line call, on
      ## every attempt.  Set wherever a counter is written; the undo that
      ## deletes one runs after such a write.  Debug builds assert this.
    frames: seq[Frame]
      ## Frame buffer; live length is ``framesLen``. Never shrinks, so push/pop
      ## avoids destructors. Stale entries own nothing, under every memory
      ## management: a frame is plain values down to the last field.
    framesLen: int ## Live length of ``frames``.
    choices: seq[Choice]
      ## Backtrack buffer; live length is ``choicesLen``. Never shrinks; stale
      ## entries own nothing, in the same way ``frames`` above notes.
    choicesLen: int ## Live length of ``choices``. LIFO with ``frames`` and ``capSaves``.
    repPositions: seq[int]
      ## Repetition end positions for ``chSimpleRepeat``, LIFO with ``choices``.
      ## One ``int`` per rep; no snapshot needed since only ``pos`` changes.
      ## Live length is ``repLen`` so release is a length store.
    repLen: int ## Live length of ``repPositions``.
    repPeak: int
      ## High-water mark of ``repLen``. Needed because simple repeats push no
      ## choice point, so ``choicesPeak`` cannot see them.
    capSaves: seq[Span]
      ## Capture vectors for live ``SavedState`` snapshots (bulk copy).  Live
      ## length is ``capSavesLen``, so release is a length store and growth
      ## zero-fills only when the buffer is full.
    capSavesLen: int ## Live length of ``capSaves``.
    capSavesPeak: int ## High-water mark of ``capSaves`` for the current search.
    capUndos: seq[CapUndo]
      ## Pre-images for the groups a kept body actually wrote, for
      ## ``chUndoSparse`` entries. LIFO with ``choices``; live length is
      ## ``capUndosLen``, so release is a length store.
    capUndosLen: int ## Live length of ``capUndos``.
    capUndosPeak: int
      ## High-water mark of ``capUndosLen``. Its own mark because one
      ## ``chUndoSparse`` entry can push many groups.
    capUndosHigh: int ## Highest peak seen since the buffer was last released.
    stackLensSaves: seq[seq[int]]
      ## ``captureStacks`` length snapshots for ``chLookbehindAlt`` entries.
    choicesPeak: int
      ## High-water mark of ``choices``; measures whether a search was big.
    scratchQuiet: int ## Consecutive small searches within the keep marks.
    scratchUnread: bool
      ## Set by [noteScratchUsage]: the peaks may hold a search's usage that
      ## no call has read yet (an early return that ran no search sets it
      ## too).  A ``candidate`` scan reads them only then.
    flBestLen: int ## findLongest: best match length so far (-1 if none)
    flBestMatch: Match ## findLongest: deepest match recorded
    leadRun: NodeId
      ## Cached ``Regex.leadRun``, as an index: the comparison below is an
      ## identity test, which an index answers without the question of what a
      ## recycled address might have been reused for.
    leadRunEnd: int
      ## End of ``leadRun``'s run at this start, or -1 if never reached.
      ## Valid only after a failed attempt.
    leadLeafFor: pointer
      ## The ``Regex.ast`` all cached fields below belong to. Identity-compared,
      ## never dereferenced. Load-bearing: it also gates ``captures`` sizing,
      ## whose writes are unguarded, so ``boundAst`` must keep the address live.
    leadLeafTried: int32
      ## Positions answered and payoffs (refusals, and matches the lead chain
      ## read whole) for ``leadLeafFor``'s lead prefilter: ``Regex.leadLeaf``
      ## or ``Regex.leadRepeat``, its anchors and its chain, tested before each
      ## attempt unless these counters turn it off. Outlives one search since a
      ## ``findAll`` loop pays the cost a few positions at a time.
      ##
      ## Payoffs may outnumber the positions: a refusal under
      ## ``LeadChainObj.wholeRuns``, or by a ``minRun`` that goes on, adds the
      ## bytes it passed too, up to ``LeadLeafCapacity``.
    leadLeafSkips: int32
    leadLeafSpared: int32
      ## Starts the byte before them refused (``leadPrev``) ahead of the
      ## prefilter, which never saw them: no refusals of its own, but where
      ## they are most starts its tests are too few to cost much.  At most
      ## ``LeadLeafSparedCap``.
    leadLeafOff: bool
      ## Whether the counters turned the prefilter off. Retried after
      ## ``leadLeafCool`` positions: a refusing-nothing prefix says nothing
      ## about what follows.
    leadChainWaste: int16
      ## Weighs the chain's ``minRun`` read apart from the rest of the
      ## prefilter: one per start it left to the attempt, or
      ## ``LeadChainWide`` on a byte past ASCII, less ``LeadLeafPayoff`` per
      ## refusal, from 0; a refusal that goes on past more starts clears it
      ## where the run's characters are counted.  Below 0 that read is off,
      ## for that many starts, and so is a chain of no more than it.  In
      ## ``leadLeafOff``'s padding.
    leadAnchorsLen: int32 ## Filled entries in ``leadAnchors``.
    leadAnchors: array[AnchorKind.high.ord + 1, AnchorKind]
      ## ``Regex.leadAnchors`` unpacked, derived once per pattern beside the
      ## lead indices. A ``set`` here cost ``leadAnchorsHold`` a walk of the
      ## whole enum range per admitted position. Shares the ``leadLeaf``
      ## counters as one prefilter.
    leadLeafCool: int32 ## Positions left before retrying an off prefilter.
    boundAst: Node
      ## Holds the tree ``leadLeafFor`` names so its address cannot be recycled.
    gates: ptr UncheckedArray[LeafGate]
      ## The bound pattern's [LeafGate] table, borrowed the way ``regex`` above
      ## is, and retaken on every bind rather than with the per-tree
      ## derivations: two ``Regex`` values can share one ``ast`` -- a copy does
      ## -- and own a table each.  ``nil`` where the pattern carries no table.
    gatesLen: int
      ## Slots behind ``gates``, which as an unchecked array carries no bound
      ## of its own; [gateAt] checks an id against this.
    seqCacheNode: NodeId
      ## The repeat ``seqCacheElems`` describes, or ``NoNodeId``.  One slot,
      ## keyed on the node id: the bind that switches trees clears it.
    seqCacheK: int32 ## Elements behind ``seqCacheElems``.
    seqCacheElems: array[MaxSeqRunElems, SeqRunElem]
    seqCacheAccept: array[MaxSeqRunElems, set[uint8]]
      ## Accept sets under ``boundFlags``.
    seqCacheUnion: set[uint8] ## Union of those sets; bounds a whole walk.
    seqRegionFrom: int
    seqRegionEnd: int
      ## Stretch walked so far: every byte in ``[seqRegionFrom, seqRegionEnd)``
      ## is in ``seqRegionUnion``.  ``seqRegionEnd < 0`` means nothing cached.
      ## Grown across one scan (``sameSubject``); rebuilding per match is
      ## quadratic on a long run.
    seqRegionUnion: set[uint8]
      ## Union the stretch was walked under.  Keyed on the set, not the node.
    seqRegionDone: bool
      ## Byte at ``seqRegionEnd`` is known and outside the union.  False when
      ## the walk stopped at ``subjectEnd`` or ran out of budget.
    seqRegionHigh: bool
      ## Terminator is non-ASCII, so no accept set decides it.  Read only
      ## under ``seqRegionDone``.
    seqCacheCap: int32
      ## Group (1-based) of [seqRunCapture] around ``seqCacheNode``'s body, or
      ## 0.  Here, not beside ``seqCacheK``, to sit in the padding before
      ## ``seqRegionData``: the matcher's code moves with field offsets.
    seqRegionData: pointer
      ## Buffer the stretch was walked on.  ``releaseBorrowed`` clears
      ## ``subject``, so ``sameSubject`` is checked against this pointer.
    boundFlags: RegexFlags
      ## The flags ``gates`` was derived under. A scoped ``(?i:...)`` moves
      ## ``ctx.flags`` under a node the compiler already answered, so every
      ## reader compares the two first.
    reqHit: int
      ## Where ``requiredLit`` was found, in the buffer at ``reqHitData`` for
      ## the tree at ``reqHitFor``.  A search over that buffer from at or
      ## before it compares the literal there instead of reading up to it.
      ## The bytes decide, not the key: a caller may have rewritten them, or
      ## freed them and handed their address to another subject, so the key
      ## is a pointer, held by nothing.
    reqHitData: pointer
    reqHitFor: pointer
    lineMemoData: pointer
      ## Line mode: the line ``[lineMemoStart, lineMemoEnd]`` of the buffer at
      ## ``lineMemoData``, ``lineMemoLen`` bytes long, of the last search's
      ## match or ``matchAt`` attempt; ``lineMemoEnd`` is its ``\n``, or the
      ## subject end.  A scan's next search starts in that line, and reading
      ## to its ends on every call would cost a long line a pass per match.
      ## Honoured only under ``sameSubject``, as the region memo is; at the
      ## end so the fields before it keep their offsets.
    lineMemoLen: int
    lineMemoStart: int
    lineMemoEnd: int
    lineMemoClean: bool
      ## Line mode: the memo's line holds no malformed byte, so a scan that
      ## stays in it need not check its bytes again.
    lineMemoStretch: int
    lineMemoStretchEnd: int
      ## Line mode: in a memo line that holds a malformed byte, the stretch
      ## ``[lineMemoStretch, lineMemoStretchEnd)`` of that match or attempt
      ## (an attempt's holds its ``pos``).  A scan's next search walks on
      ## from there, not from the line's start, and does not look for the
      ## stretch's end again; either would cost a long line a pass per match.
    cut: bool
      ## Line mode: the view is cut by a malformed byte at an edge
      ## (``cutStart``, ``cutEnd``); ``\B`` declines there ([atCut]).
    cutStart: bool
      ## Line mode: the view begins just past a malformed byte, not at its
      ## line's start, so ``^`` and ``\A`` do not hold at offset 0, nor ``\B``
      ## unless ``line_mode.readCutPrev`` reads a character before the view,
      ## or under ``(?W)`` or ``(?P)``.
    cutEnd: bool
      ## Line mode: the view ends at a malformed byte, not at its line's end,
      ## so ``$``, ``\z`` and ``\Z`` do not hold there, nor ``\B``.
    cutPrevValid: bool
    cutPrevWord: bool
      ## Line mode, under ``cutStart``: whether a character decodes just
      ## before the view and whether it is a word one, as rg reads them for
      ## ``\b``, ``\B``, ``\<`` and ``\>`` at offset 0.  See
      ## ``line_mode.readCutPrev``.  Neither is read under ``(?W)`` or
      ## ``(?P)``, where rg looks at the byte before, a malformed one.
    leadRunBody: NodeId
      ## ``leadRun``'s body, or ``NoNodeId``.  A multi-way body (a bracket
      ## class under ``(?i)``) runs through ``chQuantGreedy``, which knows its
      ## body but not its repeat; a single-way one never reaches it.  Last,
      ## so the hot fields keep their offsets.
    leadAt: int
      ## Line mode, under ``Regex.leadIsLine``: the first ``Regex.leadLit``
      ## at or after the line scan's ``start``, in the view's offsets, which
      ## the scan need not look for again; -1 for none known.  Written by
      ## ``line_mode`` before each scan, read in the scan's arm for a lead
      ## string alone: a parameter, or a flag tested per line, cost the
      ## patterns without one up to 0.6% of their instructions.
    prevHead: PrevHead
      ## [onigPrevCode]'s memo over ``subject``, emptied wherever ``subject``
      ## is set.
    scanLastStart: int
      ## The last start ``fold_scan``'s ``searchFoldInto`` tries, which sets
      ## it; read only in that form of [searchScan], over a whole string.
      ## ``dist_scan``'s hand-over bounds its scan by it, short of a
      ## malformed byte.  At the end so the fields before it keep their
      ## offsets.

  CapUndo = object
    ## One group's pre-image.  A nested machine leaves no ``chUndoCapture``
    ## entries behind, so a caller that keeps what the body captured records
    ## the changed groups instead of a whole vector -- see ``keepCaptures``.
    cuIdx: int32
    cuSpan: Span

  ScalarState = object
    ## Rollback snapshot without captures; for bodies that write none.
    pos: int
    flags: RegexFlags
    keepStart: int
    absentEnd: int
    lookLimit: int
    graphemeMode: GraphemeMode

  ChoiceKind = enum
    ## Backtrack entry action. The first four offer an untried alternative;
    ## the rest undo an effect and keep failing.
    chAlt ## alternation: try the next branch
    chAltHinted ## alternation carrying first-byte hints: skip dead branches
    chAltTrie ## alternation of literals: ask the trie for the next branch
    chLeafVariant ## literal / class: try the next way it can match
    chQuantGreedy ## greedy quantifier: stop repeating, run the continuation
    chQuantLazy ## lazy quantifier: the continuation failed, repeat once more
    chSimpleRepeat ## greedy repetition of a single-way leaf: give one rep back
    chLazyScan
      ## lazy repetition of a single-way leaf: scan to the next admissible position
    chSeqRun ## greedy sequence of leaf runs: hand the next split back
    chUndoState ## roll back to a snapshot, then keep failing
    chUndoSparse ## roll back the scalars and only the groups a body wrote
    chUndoScalars ## roll back everything but the captures, then keep failing
    chUndoFlags ## put back the flags a group boundary restored
    chUndoFlagsGM ## put back the flags and grapheme mode a flag group restored
    chUndoCapture ## put back the span, flags and stack entry a capture wrote
    chUndoAbsentEnd
      ## re-narrow the ``absentEnd`` ``(?~|)`` or an absent expression's end widened
    chWidenAbsentEnd ## widen the ``absentEnd`` an absent marker narrowed
    chAbsentFunc ## absent function: retry the continuation shorter
    chUndoPos ## rewind the position a backreference advanced
    chSubexpScope ## leave a subexpression call: depths and flags
    chLookbehindAlt ## divided lookbehind: try the next alternative
    chUndoCallout ## put back the counter a callout incremented
    chSubexpReturn ## re-enter a call that returned: depths and the body's flags

  Choice = object
    ## Backtrack stack entry. Reifies the choice points and undo work the
    ## recursive matcher kept in native frames, so the matcher can run as a
    ## loop (see ``runMachine``). Restores only what its site restored; e.g.
    ## alternation leaves ``flags`` alone so ``(?i)`` spans branches.
    ##
    ## An AST node is named by [NodeId], not held: the tree outlives every
    ## match, so a reference here would only cost the hot path an atomic pair
    ## per push.  An index makes an entry plain data, which is what lets
    ## ``storeSlot`` move one with ``copyMem`` under every memory management,
    ## and lets an arm read a node out of an entry it has already popped.
    case kind: ChoiceKind
    of chAlt, chAltHinted, chAltTrie:
      aNode: NodeId
      aIdx: int32 ## next branch to try
      aCont: ContId
      aFramesLen: int32
      aPos: int
      aKeepStart: int
      when not defined(release):
        aCapCheck: CapOff
          ## Debug builds only: the captures at the push, which every pop
          ## asserts it finds again; see [altCheckPush].
    of chLeafVariant:
      lNode: NodeId
      lWays: uint32 ## the ways left to try, as [leafWays] numbers them
      lCont: ContId
      lFramesLen: int32
      lPos: int
    of chQuantGreedy, chQuantLazy:
      qcBody: NodeId
      qcMinRep: int32
      qcMaxRep: int32
      qcCount: int32
      qcCont: ContId
      qcFramesLen: int32
      qcPhase: int32 ## lazy only: 0 = body not yet tried, 1 = exhausted
      qcPure: bool
        ## Body writes no captures (``Node.quantBodyPure``), so ``qcSaved``
        ## holds scalars only and is rolled back with ``restoreScalars``.
      qcSaved: SavedState
        ## Rollback point. ``capOff`` is ``NoCapOff`` when ``qcPure``, so a
        ## stray ``restore`` fails loudly instead of copying a slice that was
        ## never pushed.
    of chSimpleRepeat:
      srCont: ContId
      srFramesLen: int32
      srMinRep: int32
      srCount: int32 ## repetitions currently handed to the continuation
      srPosOff: int32 ## start of this repeat's tail in ``MatchContext.repPositions``
      srRunCount: int32
        ## Leading repetitions taken as one ASCII run, storing no position:
        ## each is one byte wide, so repetition ``k <= srRunCount`` ends ``k``
        ## bytes past ``srScalars.pos``. ``srPosOff`` indexes the rest.
      srFollow: int16
        ## ``Node.quantFollowByte``, or -1.  A give-back hands the continuation
        ## the character at its stop position, so a position not holding this
        ## byte (or a byte of the [FollowSet] it names) is skipped rather than
        ## dispatched -- see [retreatToFollowByte].
      srScalars: ScalarState
        ## State at repeat start. Only ``pos`` comes from the body; the rest
        ## covers what the continuation changed (``\K``, flags). Captures need
        ## no snapshot: a single-way leaf writes none, and continuation
        ## captures have their own ``chUndoCapture`` entries.
    of chLazyScan:
      lsBody: NodeId
      lsNext: NodeId ## continuation leaf, ``Node.quantNextLeaf``
      lsCont: ContId
      lsFramesLen: int32
      lsCount: int32
        ## repetitions currently handed to the continuation; see [storedCount]
      lsMaxRep: int32
      lsPos: int ## stop position of those reps; the scan only moves forward
      lsScalars: ScalarState ## state at repeat start; see ``srScalars``
    of chSeqRun:
      qrNode: NodeId ## the repeat
      qrCont: ContId
      qrFramesLen: int32
      qrIters: int32 ## iterations the current state holds
      qrPosOff: int32
        ## Start of this repeat's element ends in ``MatchContext.repPositions``:
        ## one ``int`` per element per iteration.  A give-back is a decrement.
      qrRegion: int ## First position no element accepts; carried from [seqRunRegion].
      qrScalars: ScalarState ## state at repeat start; see ``srScalars``
    of chUndoState:
      usFramesLen: int32
      usSaved: SavedState
    of chUndoSparse:
      upFramesLen: int32
      upUndoOff: int32
        ## Where this entry's run starts in ``MatchContext.capUndos``; popping
        ## walks back to it.
      upScalars: ScalarState
    of chUndoScalars:
      uzFramesLen: int32
      uzScalars: ScalarState
    of chUndoFlags:
      ufFlags: RegexFlags
    of chUndoFlagsGM:
      ugFlags: RegexFlags
      ugGM: GraphemeMode
    of chUndoCapture:
      ucCapIdx: int32
      ucIndex: int32
      ucMyDepth: int32
        ## The history entry to put back, or ``-1`` for none; ``-2`` for none
        ## but the group's [openedSlot], which ``ucSavedStackEntry`` holds.
      ucSavedCap: Span
      ucSavedStackEntry: Span
      ucFlags: RegexFlags
    of chUndoAbsentEnd:
      useAbsentPos: int
    of chWidenAbsentEnd:
      wsSavedEnd: int ## ``absentEnd`` before narrowing; popping widens it back.
    of chAbsentFunc:
      afCont: ContId
      afFramesLen: int32
      afStart: int
      afTry: int ## Last tried end; a retry takes the chain end before it.
      afClean: bool ## The chain can be walked back ([absentFuncPrevEnd]).
    of chUndoPos:
      upPos: int ## ``pos`` before a backreference advanced it.
    of chSubexpScope:
      ssCapIdx: int32
        ## Called group (0-based), or -1 for ``\g<0>`` and for a called group
        ## run where it is written, which leave the group depths alone.
      ssFlags: RegexFlags ## Flags before the called group's flags.
    of chLookbehindAlt:
      lbaNode: NodeId ## Lookaround node under test.
      lbaNext: int32 ## Next alternative index to try.
      lbaCont: ContId
      lbaFramesLen: int32
      lbaTarget: int ## Position the lookbehind ends at (entry ``pos``).
      lbaSaved: SavedState ## Entry snapshot, replayed until exhausted.
      lbaLensOff: int32 ## Stack-length snapshot offset in `stackLensSaves`.
    of chUndoCallout:
      ucoNode: NodeId ## Callout node whose counter was incremented.
      ucoPrev: int
      ucoExisted: bool
    of chSubexpReturn:
      srFlags: RegexFlags ## Flags the called body ended with.

  SavedState = object
    ## Rollback snapshot.  ``capOff`` locates the capture vector's slot on
    ## ``MatchContext.capSaves``, so taking one is a bulk copy rather than an
    ## allocation.  Strictly LIFO: every ``save`` must release its slot before
    ## returning, via ``restore``, ``keepCaptures`` or ``drop`` (``rewind``
    ## rolls back without releasing, to replay the snapshot; a snapshot handed
    ## to a choice entry is released when that entry pops).  ``NoCapOff`` means
    ## the snapshot carries scalars only.
    scalars: ScalarState
    capOff: CapOff

proc indexOfByte(s: string, start: int, b: uint8): int {.inline.} =
  ## Index of the first ``b`` at or after a non-negative ``start``, or -1.
  ## Goes through ``strutils.find``, which is libc's vectorized ``memchr``
  ## on the C backend and a byte loop everywhere else.
  if start >= s.len:
    -1
  else:
    find(s, char(b), start)

proc indexOfAnyByte(
    s: string, start: int, bs: set[uint8], sc: ByteSetScan
): int {.inline.} =
  ## Index of the first byte of ``bs`` at or after ``start``, or -1.  ``sc``
  ## is ``bs`` laid out for the block scan ([initByteSetScan]).
  if start >= s.len:
    -1
  else:
    findAnyByte(cast[ptr UncheckedArray[char]](unsafeAddr s[0]), start, s.len, bs, sc)

proc indexOfEither(s: string, start: int, pair: array[2, uint8]): int {.inline.} =
  ## Index of the first byte of ``pair`` at or after ``start``, or -1.
  if start >= s.len:
    -1
  else:
    findEither(
      cast[ptr UncheckedArray[char]](unsafeAddr s[0]), start, s.len, pair[0], pair[1]
    )

proc indexOfPrefix(s: string, start: int, ps: PrefixScan): int {.inline.} =
  ## First index at or after ``start`` where ``ps`` holds, or -1.
  if start >= s.len:
    -1
  else:
    findPrefix(cast[ptr UncheckedArray[char]](unsafeAddr s[0]), start, s.len, ps)

proc indexOfNeedle(s: string, start: int, lit: RequiredLiteral): int {.inline.} =
  ## First index at or after ``start`` where ``lit.str`` stands, or -1
  ## ([findNeedle]).
  if start >= s.len:
    -1
  else:
    findNeedle(
      cast[ptr UncheckedArray[char]](unsafeAddr s[0]),
      start,
      s.len,
      lit.str,
      lit.at,
      lit.at2,
    )

proc lastIndexOfAnyByte(
    s: string, start: int, bs: set[uint8], sc: ByteSetScan
): int {.inline.} =
  ## Index of the last byte of ``bs`` at or after ``start``, or -1.
  if start >= s.len:
    -1
  else:
    rfindAnyByte(cast[ptr UncheckedArray[char]](unsafeAddr s[0]), start, s.len, bs, sc)

const ReqCandidates = 4
  ## Places [findString] compares before it hands the rest to ``memmem``.

proc findString(s: string, lit: RequiredLiteral, start: int): int =
  ## Index of the first ``lit.str`` at or after ``start``, or -1.  A scan
  ## asks once per match, and glibc's ``memmem`` builds a shift table on
  ## every call, as costly as a small match; ``memchr`` for the string's
  ## least likely byte and a compare around it cost nothing to set up.  After
  ## a few places that fail, the rest goes to ``memmem``, so the search stays
  ## linear in the subject.
  ##
  ## Over sixteen starts or more, two of its bytes are compared at many starts
  ## at once instead ([findPair]), until candidates fail too often.
  ##
  ## [findNeedle] is the same search for a leading string; a change to one
  ## belongs in both.  Calling it from here instead costs the grammars 0.33%
  ## more instructions (gcc's inlining in this module), where the bench gains
  ## 0.06%.  It needs a string of two bytes or more, and a required one may be
  ## a byte.
  let n = lit.str.len
  let k = lit.at
  var c = start # The first place not yet ruled out.
  when PairScan:
    if n >= 2 and s.len - n + 1 - c >= 16:
      let hit = findPair(
        cast[ptr UncheckedArray[char]](unsafeAddr s[0]),
        c,
        s.len,
        lit.str,
        k,
        lit.at2,
        c,
      )
      if hit != PairGaveUp:
        return hit
      return find(s, lit.str, c)
  for _ in 0 ..< ReqCandidates:
    let p = indexOfByte(s, c + k, uint8(lit.str[k]))
    if p < 0 or p - k > s.len - n:
      return -1
    c = p - k
    if equalMem(unsafeAddr s[c], unsafeAddr lit.str[0], n):
      return c
    inc c
  find(s, lit.str, c)

proc findRequired(
    s: string, lit: RequiredLiteral, scan: ByteSetScan, start: int
): int {.inline.} =
  ## Index of the first occurrence of ``lit`` at or after ``start``, or -1.
  ## ``scan`` is ``lit.set`` laid out ([Regex.requiredScan]).
  case lit.kind
  of rlString:
    findString(s, lit, start)
  of rlFoldString:
    findFoldNeedle(
      cast[ptr UncheckedArray[char]](unsafeAddr s[0]),
      start,
      s.len,
      lit.str,
      lit.mask,
      lit.at,
      lit.at2,
    )
  else:
    when not defined(release):
      # ``rlRun`` keeps its sets in ``Regex.requiredRun``, not ``lit.set``:
      # its callers read it with [indexOfPrefix] and [runAt].
      doAssert lit.kind != rlRun
    indexOfAnyByte(s, start, lit.set, scan)

proc requiredAt(s: string, lit: RequiredLiteral, p: int): bool {.inline.} =
  ## Whether ``lit`` occurs at ``p``.
  case lit.kind
  of rlString:
    p + lit.str.len <= s.len and
      equalMem(unsafeAddr s[p], unsafeAddr lit.str[0], lit.str.len)
  of rlFoldString:
    foldNeedleAt(
      cast[ptr UncheckedArray[char]](unsafeAddr s[0]), s.len, p, lit.str, lit.mask
    )
  else:
    when not defined(release):
      doAssert lit.kind != rlRun # See [findRequired].
    p < s.len and uint8(s[p]) in lit.set

proc runAt(s: string, ps: PrefixScan, p: int): bool =
  ## Whether ``ps``'s sets hold one after another at ``p``: the test a hit
  ## [indexOfPrefix] found is still there.  The sets, not the buckets, which
  ## they hold: a looser test, but only ever of a place the scan passed.
  if p + ps.len > s.len:
    return false
  for k in 0 ..< ps.len:
    if uint8(s[p + k]) notin ps.sets[k]:
      return false
  true

proc requiredLitRead(
    ctx: MatchContext, subject: string, regex: Regex, start: int, held: bool
): bool {.noinline.} =
  ## [requiredLitAbsent] where the occurrence it holds does not answer:
  ## reads the subject, and holds what it finds.
  var q: int
  if regex.requiredLit.kind == rlRun:
    # Forward, as a string is read.
    q = indexOfPrefix(subject, start, regex.requiredRun)
  elif held and start > ctx.reqHit and regex.requiredLit.kind == rlSet:
    # Past the occurrence it holds, a scan wants the last one, which answers
    # every start up to it; a byte set is read back from the end for it,
    # once.  A string is read forward from the start, so a scan reads each
    # stretch once: ``rfind`` compares the whole string at every position,
    # and tails read from the end would read a tail that lacks it again on
    # every step through occurrences close together.
    q = lastIndexOfAnyByte(subject, start, regex.requiredLit.set, regex.requiredScan)
  else:
    q = findRequired(subject, regex.requiredLit, regex.requiredScan, start)
  if q < 0:
    return true
  ctx.reqHit = q
  ctx.reqHitData = cast[pointer](unsafeAddr subject[0])
  ctx.reqHitFor = cast[pointer](regex.ast)
  false

proc requiredLitAbsent(
    ctx: MatchContext, subject: string, regex: Regex, start: int
): bool {.noinline.} =
  ## Whether ``subject`` lacks ``regex.requiredLit`` at or after ``start``,
  ## so that no match can begin there.  Off the hot path: the caller tests
  ## the kind first.
  if start >= subject.len:
    return true
  let held =
    ctx.reqHitData == cast[pointer](unsafeAddr subject[0]) and
    ctx.reqHitFor == cast[pointer](regex.ast)
  if held and start <= ctx.reqHit and (
    if regex.requiredLit.kind == rlRun:
      runAt(subject, regex.requiredRun, ctx.reqHit)
    else:
      requiredAt(subject, regex.requiredLit, ctx.reqHit)
  ):
    return false
  requiredLitRead(ctx, subject, regex, start, held)

const RepeatPairStride = 8
  ## Positions a word step of [nextRepeatPairPos] answers at once.

proc nextRepeatPairPos(s: string, start: int): int =
  ## First position at or after ``start`` where a ``(leaf)\1`` prefilter can
  ## still hold, or -1 when the subject holds none: an ASCII byte equal to the
  ## byte after it, or a byte at or above 0x80, which [leadRepeatHolds] hands
  ## back unanswered because the byte test cannot measure its width.
  ##
  ## An ASCII position holds a one-byte character, so the single-character leaf
  ## [leadRepeatLeaf] matches one byte there and the backreference then needs
  ## ``s[p] == s[p + 1]``: what this skips is refused, not merely prefiltered.
  ## The last position is refused for want of room, so the walk stops one short.
  var p = max(start, 0)
  let n = s.len
  # A non-ASCII candidate answers itself, so loading a window would be pure
  # overhead on a subject that holds no ASCII to skip over.
  if p + 1 < n and s[p].uint8 >= 0x80'u8:
    return p
  when cpuEndian == littleEndian:
    # Eight positions a step: exclusive-or the window against itself shifted
    # one byte, and a zero byte marks a pair; the unshifted window's high bits
    # mark where the byte test stops.  Both masks set bit 8i+7 for position
    # ``p + i``, so the lowest set bit names the first candidate -- and only
    # that one may be read, because the borrow out of a zero byte propagates
    # upward and can set the bit of a higher byte that is neither a pair nor
    # high (window ``"aa\x60..."`` sets bit 15).  Such a false positive never
    # sits below the zero byte that caused it.
    const Ones = 0x0101010101010101'u64
    const Highs = 0x8080808080808080'u64
    while p + RepeatPairStride + 1 <= n:
      var v, u: uint64
      copyMem(addr v, unsafeAddr s[p], RepeatPairStride)
      copyMem(addr u, unsafeAddr s[p + 1], RepeatPairStride)
      let x = v xor u
      let m = ((x - Ones) and not x and Highs) or (v and Highs)
      if m != 0:
        return p + (countTrailingZeroBits(m) shr 3)
      p += RepeatPairStride
  while p + 1 < n:
    let b = s[p].uint8
    if b >= 0x80'u8 or b == s[p + 1].uint8:
      return p
    inc p
  -1

var emptySubjectByte: char
  ## Target for the ``data`` pointer of an empty subject, so a ``Subject``
  ## view never holds a nil pointer.

proc toSubject(s: string): Subject {.inline.} =
  ## Borrow ``s``'s buffer.  The result must not outlive ``s``.
  if s.len > 0:
    Subject(data: cast[ptr UncheckedArray[char]](unsafeAddr s[0]), size: s.len)
  else:
    Subject(data: cast[ptr UncheckedArray[char]](addr emptySubjectByte), size: 0)

template nodeAt(ctx: MatchContext, id: NodeId): Node =
  ## The node ``id`` names, out of the regex's node table.  One extra load is
  ## the whole cost of naming a node by index; ``NoNodeId`` is slot 0, which
  ## holds ``nil``, so no branch is needed here.
  ##
  ## Only matching code may use it, and only past ``resetForRegex``, for the
  ## reason ``MatchContext.regex`` gives.
  ctx.regex[].nodes[id.int]

proc gateAt(ctx: MatchContext, id: NodeId): ptr LeafGate {.inline.} =
  ## The [LeafGate] ``id`` names, out of the bound table.  Checked the way
  ## ``nodeAt``'s index is and for the same reason: an id numbered in another
  ## tree should raise, not read past the table into a silent wrong answer.
  rangeCheck id.int > 0 and id.int < ctx.gatesLen
  addr ctx.gates[id.int]

template len(s: Subject): int =
  s.size

template `[]`(s: Subject, i: int): char =
  s.data[i]

template oa(s: Subject): untyped =
  ## The view as an ``openArray[char]``, for the Unicode helpers.
  toOpenArray(s.data, 0, s.size - 1)

template oaTo(s: Subject, limit: int): untyped =
  ## The view up to ``limit`` as an ``openArray[char]``.
  toOpenArray(s.data, 0, limit - 1)

const NoLookLimit = int.high ## ``lookLimit`` outside a look-behind body.

template subjectEnd(ctx: MatchContext): int =
  ## How far the matcher may *consume*. Consumption reads this; zero-width
  ## shapes read the real subject, apart from ``\b`` at position 0
  ## ([matchWordBoundary]). Derived, not stored.
  min(ctx.absentEnd, ctx.lookLimit)

proc decodeCharUpTo(
    ctx: MatchContext, p, limit: int, code: var int32, next: var int
): bool {.inline.} =
  ## Decode char at ``p`` against a subject that ends at ``limit``; false if
  ## truncated there.
  decodeAt(ctx.subject.oaTo(limit), p, code, next)

proc decodeChar(
    ctx: MatchContext, p: int, code: var int32, next: var int
): bool {.inline.} =
  ## Decode char at ``p``; false if truncated (nothing consumes it).
  decodeCharUpTo(ctx, p, ctx.subjectEnd, code, next)

proc nextScanPos*(s: string, p: int): int {.inline.} =
  ## Next scan start after ``p`` via the lead byte's *declared* length, as
  ## ``onig_search`` steps: a sequence truncated by the end of ``s`` is one
  ## character to [nextCharAt] but a full step here, so the scan can step over
  ## a tail the matcher would accept. Clamped to the end, so ``p == s.len``
  ## stays put.  The clamp is not Oniguruma's rule: a step past a truncated
  ## last character leaves no start there, not even the end, and the search
  ## loop's own step ([searchScan]) breaks instead.  The clamp stays for
  ## [advanceChainTo]'s callers, which never try the end it lands on: each
  ## tests the byte at the landing position first, or (``fcLineStart``) needs
  ## ``^``, which never holds at the end.  Exported for the tests that walk
  ## the chain; one that sweeps the starts a search tries must break past a
  ## truncated last character as [searchScan] does, not take the clamped end.
  if p >= s.len:
    return s.len
  min(p + encLen(s[p].uint8), s.len)

proc leftAdjustCharHead(s: string | Subject, p: int): int {.inline.} =
  ## Walk back to the nearest non-continuation byte (Oniguruma
  ## ``utf8_left_adjust_char_head``). Used by all backward walks.
  var q = p
  while q > 0 and (s[q].uint8 and 0xC0'u8) == 0x80'u8:
    dec q
  q

proc prevCharHead(s: string, p: int): int {.inline.} =
  ## Head of the char before ``p`` (backward scan step).
  if p <= 0:
    0
  else:
    leftAdjustCharHead(s, p - 1)

proc isLeadByte(b: uint8): bool {.inline.} =
  ## Whether ``b`` is at or above 0xC0, the boundary the chain walk has no
  ## choice below: ``encLen`` answers 1 for every byte under it -- ASCII, but
  ## stray continuation bytes too -- which is why it is not 0x80. A superset
  ## of the true multi-byte leads: 0xF5..0xFF answer true here yet have
  ## ``encLen`` 1, which only costs them the slow branch.
  (b and 0xC0'u8) == 0xC0'u8

proc firstLeadByte(s: string, first, last: int): int {.noinline.} =
  ## Index of the first byte at or above 0xC0 in ``[first, last)``, or ``last``
  ## when there is none. That index need not start a multi-byte character --
  ## see ``isLeadByte``. A machine word at a time: shifting left by one lines
  ## each byte's 0x40 bit up with its 0x80 bit, so a byte survives the mask
  ## exactly when both are set. ``noinline`` is measured: inlined it shifts
  ## gcc's inlining budget for the module and costs two items that never call
  ## it +0.70% and +0.17% ``Ir``.
  const HighBits = 0x8080808080808080'u64
  var i = first
  while i + 8 <= last:
    var w: uint64
    copyMem(addr w, unsafeAddr s[i], 8)
    if (w and (w shl 1) and HighBits) != 0'u64:
      break
    i += 8
  while i < last:
    if isLeadByte(s[i].uint8):
      return i
    inc i
  last

proc advanceChainTo*(s: string, start, target: int, byteScan: bool): int {.inline.} =
  ## First scan position at/after ``target`` reachable from ``start``. Byte
  ## scans jump directly; char scans walk the ``encLen`` chain, but skip the
  ## stretches where it has no choice -- see ``isLeadByte`` -- because there
  ## the walk lands on the stretch's end exactly. Malformed UTF-8 is untouched
  ## -- a truncated or overlong sequence steps by its declared length, past
  ## ``target`` if that is where it lands, and is still stepped one character
  ## at a time. Exported so the equivalence probe and the internals test drive
  ## this walk rather than a copy of it.
  if byteScan:
    return clamp(target, start, s.len)
  result = start
  let stop = min(target, s.len)
  while result < stop:
    # A lead byte is its own answer; skipping only pays where ASCII runs, and
    # calling out for it on every character costs a dense non-ASCII subject.
    if isLeadByte(s[result].uint8):
      result = nextScanPos(s, result)
      continue
    let h = firstLeadByte(s, result, stop)
    if h >= stop:
      return stop
    result = nextScanPos(s, h)

proc scanData(s: string): ptr UncheckedArray[char] {.inline.} =
  ## ``s``'s bytes, for a helper that reads them by pointer.  Never on an
  ## empty ``s``.
  cast[ptr UncheckedArray[char]](unsafeAddr s[0])

proc foldData(s: string): ptr UncheckedArray[char] {.inline.} =
  ## [scanData] for [findRegionFold], which reads nothing of an empty ``s``.
  cast[ptr UncheckedArray[char]](cstring(s))

proc regionStopHolds(s: string, l: int, prefix: set[uint8]): bool {.inline.} =
  ## Whether walk-back stop ``l`` holds. False inside a character or on a
  ## consumed multi-byte tail; always true on well-formed UTF-8.
  let lo = max(0, l - MaxCharByteLen)
  for i in countdown(l - 1, lo):
    let n = encLen(s[i].uint8)
    if n == 1:
      continue
    if i + n > l:
      return false # inside a character
    if i + n == l and i < l - 1:
      # Test the non-ASCII family; the decode skips checks and misreads overlongs.
      if 0x80'u8 in prefix:
        return false # a match consumes the character ending at ``l``
  true

proc lbHolds(s: string, p, offset: int, byte: uint8): bool {.inline.} =
  ## Whether ``p`` is a start the leading look-behind allows.
  p >= offset and s[p - offset].uint8 == byte

proc charHeadAt(s: string, p: int): bool {.inline.} =
  ## Whether the character walk can land on ``p``. On malformed input it may
  ## refuse a position the forward chain reaches, so a refusal stands the
  ## skip down rather than moving it.
  let lo = max(0, p - MaxCharByteLen)
  for i in countdown(p - 1, lo):
    let n = encLen(s[i].uint8)
    if n > 1 and i + n > p:
      return false
  true

proc semiEndScanStart(s: string, regex: Regex, start: int): int =
  ## Forward-scan start for ``\Z``- and ``\z``-anchored patterns
  ## (Oniguruma window: ``min_semi_end - dmax``, adjusted to a char head).
  let dmax = regex.semiEndDMax
  if dmax < 0:
    return start # Unbounded match length: no position can be ruled out.
  let preEnd = prevCharHead(s, s.len)
  let minSemiEnd =
    if regex.semiEndBuf:
      # ``\z``: ``min_semi_end = max_semi_end = end``.
      s.len
    elif s[preEnd] == '\n':
      # Oniguruma only jumps when the newline leaves room to its left.
      if preEnd == 0 or start > preEnd:
        return start
      preEnd
    else:
      s.len
  if minSemiEnd - start <= dmax:
    return start
  result = minSemiEnd - dmax
  if result < s.len:
    # ``onigenc_get_right_adjust_char_head``, unclamped: a lead whose
    # declared length runs past the end puts the start past it, and
    # ``onig_search`` gives up (``start > range``).  The scan does too.
    let q = leftAdjustCharHead(s, result)
    if q < result:
      result = q + encLen(s[q].uint8)

const TrueCont*: ContId = -1'i32 ## Sentinel "no further continuation, succeed".

proc enterLookaroundBody(ctx: MatchContext, limit: int) {.inline.} =
  ## Set the window a lookaround body runs under -- the general path's only
  ## move of ``lookLimit`` during a match, which a leaf look-behind
  ## ([leafWaysEndAt]) makes through here as well ([leafBodyMatchesHere] lifts
  ## it in place for a leaf look-ahead):
  ##
  ## * ``lkAhead`` / ``lkNegAhead`` (and the ``(?(...)...)`` test): no window
  ##   (``NoLookLimit``). A look-ahead reads forward, outside the enclosing
  ##   body's span.
  ## * ``lkBehind`` / ``lkNegBehind``: ``limit`` when [bodyWindow] grants one,
  ##   else the running window untouched. A nested look-behind only narrows,
  ##   since its end sits inside the enclosing clip.
  ##
  ## Anchors are untouched; callers restore the window via ``save`` or by hand.
  ctx.lookLimit = limit

# Counters in this region are bounded by ``stepLimit`` / ``MaxStackBytes`` / the
# subject length, and ``lengthBounds`` guards overflow
# explicitly, so the checks would only cost the hot path instructions.
{.push overflowChecks: off.}

const CapSavesKeep = 4096 ## ``capSaves`` entries kept between searches (~64 KB).

const FramesKeep = 1600 ## ``frames`` entries kept between searches (~64 KB).

const ChoicesKeep = 768 ## ``choices`` entries kept between searches (~66 KB).

const CapUndosKeep = 2048
  ## ``capUndos`` entries kept between searches (~48 KB). One entry per group
  ## a kept body wrote, so it fills far more slowly than ``capSaves``.

const RepPositionsKeep = 8192
  ## ``repPositions`` entries kept between searches (64 KB). Higher since one
  ## ``int`` per char of ``a*`` fills this buffer.

const ScratchQuietRuns = 16
  ## Small searches in a row before oversized buffers are released.

const TrackCallDepth = compileOption("stacktrace")
  ## Whether to also guard frame count. Debug builds abort uncatchably at
  ## ``nimCallDepthLimit`` calls, so bytes alone would let them overrun first.

const MaxNativeDepth = NimCallDepthLimit - 100
  ## Frame ceiling for ``TrackCallDepth``: 6 per ``runMachine`` entry plus
  ## ``chainDepth``. Over-approximates so Nim's abort never fires first.

template stackUsed(ctx: MatchContext): int =
  ## Stack bytes consumed since ``ctx.stackBase``.
  stackUsedFrom(ctx.stackBase)

template checkNativeDepth(ctx: MatchContext) =
  ## Raise ``RegexLimitError`` before Nim's uncatchable call-depth abort.
  ## Over-approximates held depth; checked at each entry and chain link.
  when TrackCallDepth:
    if ctx.callDepth * 6 + ctx.chainDepth > MaxNativeDepth:
      raise newException(RegexLimitError, "match call depth exceeded")

# Forward declarations
proc matchWithCont(ctx: MatchContext, node: Node, cont: ContId): bool {.gcsafe.}
proc matchNodeRecursive(ctx: MatchContext, node: Node, cont: ContId): bool {.gcsafe.}
proc matchSeqCont(
  ctx: MatchContext, parent: Node, idx: int, cont: ContId
): bool {.gcsafe.}

proc runContFromMachine(ctx: MatchContext, cont: ContId): bool {.gcsafe.}
proc findAbsentPos(
  ctx: MatchContext,
  absentBody: Node,
  fromPos: int,
  loopLeaf: Node = nil,
  loopHi: int32 = -1,
): int {.gcsafe.}

proc runCont(ctx: MatchContext, cont: ContId): bool {.gcsafe.}

template absentSuppressed(ctx: MatchContext): bool =
  ## Whether an absent operator here must refuse: it runs on the path of an
  ## enclosing absent's scan. See ``absentScan``.
  ctx.absentScan > 0

proc matchDiscardedBody(ctx: MatchContext, body: Node, cont: ContId): bool {.inline.} =
  ## Run a body whose backtracking the caller discards on success -- a
  ## lookaround, an atomic group, one possessive iteration. An absent
  ## operator inside one is unreachable by unwinding, so it runs unsuppressed.
  let saved = ctx.absentScan
  ctx.absentScan = 0
  result = matchWithCont(ctx, body, cont)
  ctx.absentScan = saved

proc pushCapUndo(ctx: MatchContext, idx: int32, span: Span) {.inline.} =
  ## Record one group's pre-image, growing only when full.
  if ctx.capUndosLen >= ctx.capUndos.len:
    # Half again rather than double: a run is retained for as long as its
    # entry lives, so the slack is paid for at the peak, not just held.
    ctx.capUndos.setLen(max(16, ctx.capUndos.len + ctx.capUndos.len div 2))
  ctx.capUndos[ctx.capUndosLen] = CapUndo(cuIdx: idx, cuSpan: span)
  inc ctx.capUndosLen
  if ctx.capUndosLen > ctx.capUndosPeak:
    ctx.capUndosPeak = ctx.capUndosLen

proc pushRepPos(ctx: MatchContext, p: int) {.inline.} =
  ## Record one repetition end; popping is a length store.
  if ctx.repLen >= ctx.repPositions.len:
    ctx.repPositions.setLen(max(16, ctx.repPositions.len * 2))
  ctx.repPositions[ctx.repLen] = p
  inc ctx.repLen
  if ctx.repLen > ctx.repPeak:
    ctx.repPeak = ctx.repLen

template checkCont(ctx: MatchContext, id: ContId) =
  ## Bounds check for the explicit-length ``frames`` buffer. Dropped under danger.
  assert id < ctx.framesLen, "continuation outlives its frame"

macro requireBitwiseCopyable(t: typedesc): untyped =
  ## Assert at compile time that every field of ``t`` owns nothing, so the
  ## whole object survives a bitwise copy.  Walks the variant, so branch
  ## fields are covered too, and the base objects, so an inherited field
  ## cannot slip past unchecked.
  ##
  ## A ``{.cursor.}`` borrow is *not* exempt, though ORC would make the field
  ## copyable: ``refc`` implements no ``{.cursor.}``, so such a field
  ## reinstates exactly the corruption ``storeSlot`` below describes.
  # ``checks`` is assigned to ``result`` at the end, not aliased to it here:
  # Nim 2.4 moves ``result`` into the closure ``walk`` captures it through
  # when that alias is ``result``'s last use, and the macro then returns nil.
  let
    checks = newStmtList()
    tname = t.getTypeInst[1].strVal
  proc walk(n: NimNode) =
    case n.kind
    of nnkRecList, nnkRecCase, nnkRecWhen:
      for c in n:
        walk(c)
    of nnkOfBranch, nnkElifBranch, nnkElse:
      walk(n[^1])
    of nnkIdentDefs:
      # ``a, b: T`` declares every name but the last two nodes, which are the
      # type and the default value.
      let typ = parseExpr(n[^2].repr)
      for i in 0 ..< n.len - 2:
        var name = n[i]
        if name.kind == nnkPragmaExpr:
          # ``field {.pragma.}: T`` -- the pragma wraps the identifier.  No
          # pragma exempts a field from the check, so only the name matters.
          name = name[0]
        if name.kind == nnkPostfix:
          # ``payload*: T`` -- the export marker wraps the identifier, and
          # ``name.strVal`` would abort the macro instead of checking the field.
          name = name[1]
        checks.add nnkStaticStmt.newTree(
          newCall(
            # ``doAssert``, not ``assert``: ``--assertions:off`` (implied by
            # ``-d:danger``, a build mode the benchmarks use) erases the
            # latter even inside ``static``, dropping the guard exactly where
            # the ``copyMem`` below would turn into silent corruption.
            bindSym"doAssert",
            newCall(bindSym"supportsCopyMem", typ.copyNimTree),
            newLit(tname & "." & name.strVal & " is not bitwise-copyable"),
          )
        )
    else:
      discard

  proc walkObject(sym: NimNode) =
    ## Walk one object's own fields, then its base's.  Reaching for the
    ## typedef's ``RecList`` directly would silently skip everything inherited,
    ## and an owning inherited field would then pass the guard.
    let impl = sym.getImpl
    if impl.kind != nnkTypeDef or impl[2].kind != nnkObjectTy:
      error(
        tname & " is not a plain object: the bitwise-copy guard does not " &
          "know how to walk it",
        sym,
      )
    walk(impl[2][2])
    if impl[2][1].kind == nnkOfInherit:
      walkObject(impl[2][1][0])

  walkObject(t.getTypeInst[1])
  result = checks

template storeSlot(dst, src: untyped) =
  ## Move ``src`` into the popped buffer slot ``dst``.
  ##
  ## A ``copyMem``, under every memory management: assignment would call the
  ## ``=sink`` Nim gives every variant object, which zeroes the destination's
  ## old branch -- dead work on a popped slot that owns nothing -- before
  ## copying the new one in field by field.  A slot holds plain values only,
  ## which ``requireBitwiseCopyable`` keeps true, so the whole store is one
  ## ``sizeof(dst)`` move.
  ##
  ## Naming a node by [NodeId] is what lets this be unconditional.  While the
  ## slots held a ``Node``, ``refc``'s marker visited that field in every
  ## slot, stale ones included, so a raw store wrote the pointer without the
  ## matching increment and the marker's later decrement freed a live node.
  # Both ends are sized from ``dst``, so a ``src`` of a different type would
  # be overread.  This is what keeps that from happening.
  static:
    doAssert typeof(dst) is typeof(src),
      "storeSlot: " & $typeof(src) & " does not fit a " & $typeof(dst) & " slot"
  copyMem(addr dst, addr src, sizeof(dst))

# The precondition for ``pushFrame``'s ``copyMem`` store below.  An owning
# field added to the variant (a ``seq``, say) would otherwise compile silently
# and then leak the overwritten slot and double-free the pushed temporary.
requireBitwiseCopyable(Frame)

proc assignByField[T](dst: var T, src: T) {.inline.} =
  ## ``dst = src`` for a field [emplaceInto] writes; the overloads below
  ## spell out the snapshot objects.
  dst = src

proc assignByField(dst: var ScalarState, src: ScalarState) {.inline.} =
  ## Field by field: a whole-object assignment had gcc lay ``src`` out on
  ## the stack again from the registers holding it, then read it back in
  ## 16-byte loads that store-to-load forwarding cannot serve.  ``fields``
  ## unrolls at compile time, so a field added to the object is copied too.
  for d, s in fields(dst, src):
    assignByField(d, s)

proc assignByField(dst: var SavedState, src: SavedState) {.inline.} =
  ## As the [ScalarState] overload.
  for d, s in fields(dst, src):
    assignByField(d, s)

proc branchFields(typ: NimNode, kind: string): seq[string] =
  ## The fields an object constructor of variant type ``typ`` with
  ## ``kind: <kind>`` holds: those outside the ``case``, then those of the
  ## branch ``kind`` selects.  A field under a ``when`` is listed whichever
  ## arm it sits in; [emplaceInto] writes it only where it compiles.
  proc fieldName(n: NimNode): string =
    case n.kind
    of nnkPostfix:
      fieldName(n[1])
    of nnkPragmaExpr:
      fieldName(n[0])
    else:
      n.strVal

  proc collect(n: NimNode, into: var seq[string]) =
    case n.kind
    of nnkRecList, nnkElifBranch, nnkElse, nnkRecWhen:
      for c in n:
        collect(c, into)
    of nnkIdentDefs:
      for i in 0 ..< n.len - 2:
        into.add fieldName(n[i])
    else:
      discard

  let impl = typ.getImpl
  for n in impl[2][2]:
    case n.kind
    of nnkIdentDefs:
      collect(n, result)
    of nnkRecCase:
      var found = false
      for i in 1 ..< n.len:
        let br = n[i]
        if br.kind == nnkOfBranch:
          for j in 0 ..< br.len - 1:
            if eqIdent(br[j], kind):
              collect(br[^1], result)
              found = true
      if not found:
        error(kind & " names no branch of " & typ.strVal, typ)
    else:
      discard

proc emplaceInto(
    typ, buf, slot, ctor: NimNode, discr: string, prelude: var NimNode
): NimNode =
  ## Statements writing the variant constructor ``ctor`` into ``slot`` field
  ## by field, the discriminator first; ``prelude`` gets the field values,
  ## evaluated in the order written, before ``slot`` is taken.  ``buf`` is
  ## the buffer ``slot`` lies in, read for its element type only.
  ##
  ## What a constructor built in a temporary and moved into a buffer slot
  ## costs: gcc copied the 96-byte ``Choice`` with ``rep movsl``, and read the
  ## temporary back in 16-byte loads over the narrower stores that had just
  ## built it, which store-to-load forwarding cannot serve.  On the
  ## TypeScript grammar's function-call pattern those copies were 59% of the
  ## search.  A field the constructor leaves out is zeroed, as the
  ## constructor zeroes it.
  result = newStmtList()
  var kindVal: NimNode = nil
  var given: seq[string]
  var writes = newStmtList()
  for i in 1 ..< ctor.len:
    let f = ctor[i]
    f.expectKind nnkExprColonExpr
    let name = $f[0]
    if eqIdent(name, discr):
      kindVal = f[1]
      continue
    let tmp = genSym(nskLet, name)
    # Typed as the field, so a literal converts as the constructor would
    # convert it.
    prelude.add nnkLetSection.newTree(
      nnkIdentDefs.newTree(
        tmp,
        newCall(
          bindSym"typeof",
          newDotExpr(nnkBracketExpr.newTree(buf, newLit(0)), ident(name)),
        ),
        f[1],
      )
    )
    given.add name
    writes.add newCall(ident"assignByField", newDotExpr(slot, ident(name)), tmp)
  if kindVal != nil and kindVal.kind in {nnkOpenSymChoice, nnkClosedSymChoice}:
    kindVal = ident(kindVal[0].strVal)
  if kindVal == nil or kindVal.kind notin {nnkIdent, nnkSym}:
    error("emplaceInto: the " & discr & " must be a literal enum value", ctor)
  result.add nnkPragmaBlock.newTree(
    nnkPragma.newTree(nnkCast.newTree(newEmptyNode(), ident"uncheckedAssign")),
    newStmtList(newAssignment(newDotExpr(slot, ident(discr)), kindVal)),
  )
  result.add writes
  for name in branchFields(typ, kindVal.strVal):
    # Compared as Nim compares identifiers, so a constructor spelling a
    # field ``aFrameslen`` is not taken for one leaving ``aFramesLen`` out.
    var isGiven = eqIdent(name, discr)
    for g in given:
      isGiven = isGiven or eqIdent(g, name)
    if not isGiven:
      let lhs = newDotExpr(slot, ident(name))
      result.add nnkWhenStmt.newTree(
        nnkElifBranch.newTree(
          newCall(bindSym"compiles", lhs),
          newAssignment(lhs, newCall(bindSym"default", newCall(bindSym"typeof", lhs))),
        )
      )

macro pushFrame(ctx: MatchContext, frame: untyped): ContId =
  ## Push a frame and return its index.  The pusher must pop it
  ## (``ctx.framesLen = fid``) before returning to its caller.
  ##
  ## A ``Frame(kind: ..., ...)`` constructor is written into its slot field
  ## by field ([emplaceInto]); anything else goes through [pushFrameSlot].
  if frame.kind != nnkObjConstr:
    return newCall(ident"pushFrameSlot", ctx, frame)
  var prelude = newStmtList()
  let c = genSym(nskLet, "ctx")
  let f = genSym(nskLet, "f")
  let writes = emplaceInto(
    bindSym"Frame", newDotExpr(ctx, ident"frames"), f, frame, "kind", prelude
  )
  result = quote:
    block:
      `prelude`
      let `c` = `ctx`
      if `c`.framesLen >= `c`.frames.len:
        `c`.frames.setLen(max(16, `c`.frames.len * 2))
      let `f` = addr `c`.frames[`c`.framesLen]
      `writes`
      inc `c`.framesLen
      ContId(`c`.framesLen - 1)

proc pushFrameSlot(ctx: MatchContext, frame: sink Frame): ContId {.inline.} =
  ## [pushFrame] for a frame that is not spelled as a constructor at the
  ## call, such as one a proc returns.
  ##
  ## ``sink`` keeps the parameter callee-owned: an lvalue argument -- say
  ## ``pushFrame(ctx, ctx.frames[i])`` -- is materialised into a temporary, so
  ## the growth below cannot reallocate the buffer out from under the store's
  ## source.  The temporary costs nothing to discard for the same reason the
  ## store below is a plain move.
  ##
  ## ``storeSlot`` above explains the store.
  if ctx.framesLen >= ctx.frames.len:
    ctx.frames.setLen(max(16, ctx.frames.len * 2))
  result = ctx.framesLen.int32
  storeSlot(ctx.frames[ctx.framesLen], frame)
  inc ctx.framesLen

proc pushSeqFrame(
    ctx: MatchContext, parent: ContId, node: NodeId, idx: int32
): ContId {.inline.} =
  ## [pushFrame] for a ``ckSeqContinue``, the frame the machine pushes most,
  ## written field by field into its slot.  A ``Frame`` built first and then
  ## stored whole by [storeSlot] is read back in 16-byte loads from the
  ## narrower stores that just built it, which the store-to-load forwarding
  ## cannot serve: on TypeScript's grammar the 16 bytes measured 3-4% of the
  ## whole scan.  ``uncheckedAssign``: the slot is popped, so it owns
  ## nothing, and no other branch's fields are read before they are written.
  if ctx.framesLen >= ctx.frames.len:
    ctx.frames.setLen(max(16, ctx.frames.len * 2))
  result = ctx.framesLen.int32
  let f = addr ctx.frames[ctx.framesLen]
  {.cast(uncheckedAssign).}:
    f.kind = ckSeqContinue
  f.parent = parent
  f.sNode = node
  f.sIdx = idx
  inc ctx.framesLen

# The same precondition, for ``pushChoice``'s store below.  ``Choice`` has more
# branches than ``Frame``, so an owning field is that much likelier to land in
# one of them.
requireBitwiseCopyable(Choice)

proc pushChoiceSlot(ctx: MatchContext, choice: sink Choice) {.inline.} =
  ## [pushChoice] for an entry that is not spelled as a constructor at the
  ## call.
  ##
  ## ``sink`` and ``storeSlot`` for the reasons ``pushFrame`` above gives;
  ## like ``Frame``, ``Choice`` holds plain values only.
  if ctx.choicesLen >= ctx.choices.len:
    ctx.choices.setLen(max(16, ctx.choices.len * 2))
  storeSlot(ctx.choices[ctx.choicesLen], choice)
  inc ctx.choicesLen
  if ctx.choicesLen > ctx.choicesPeak:
    ctx.choicesPeak = ctx.choicesLen

macro pushChoice(ctx: MatchContext, choice: untyped): untyped =
  ## Push a backtrack entry, growing only when full.
  ##
  ## A ``Choice(kind: ..., ...)`` constructor is written into its slot field
  ## by field ([emplaceInto]); anything else goes through [pushChoiceSlot].
  if choice.kind != nnkObjConstr:
    return newCall(ident"pushChoiceSlot", ctx, choice)
  var prelude = newStmtList()
  let c = genSym(nskLet, "ctx")
  let p = genSym(nskLet, "p")
  let writes = emplaceInto(
    bindSym"Choice", newDotExpr(ctx, ident"choices"), p, choice, "kind", prelude
  )
  result = quote:
    block:
      `prelude`
      let `c` = `ctx`
      if `c`.choicesLen >= `c`.choices.len:
        `c`.choices.setLen(max(16, `c`.choices.len * 2))
      let `p` = addr `c`.choices[`c`.choicesLen]
      `writes`
      inc `c`.choicesLen
      if `c`.choicesLen > `c`.choicesPeak:
        `c`.choicesPeak = `c`.choicesLen

template noteCapWrite(ctx: MatchContext, slot: int) =
  ## Record that ``captures[slot]`` was written, for ``resetForPosition`` to
  ## put back.  Past ``CapDirtyMax`` writes it stops recording and clears all.
  let k = ctx.capDirtyLen
  if k < CapDirtyMax:
    ctx.capDirty[k] = int32(slot)
    ctx.capDirtyLen = k + 1
  else:
    ctx.capDirtyLen = CapDirtyAll

const BulkCaptureSlots = 8
  ## Past this many slots a capture vector is copied or cleared as one block
  ## (``copyMem``, ``memset``) rather than a slot at a time: below it the
  ## call costs more than the loop.

proc cMemset(
  p: pointer, c: cint, n: csize_t
): pointer {.importc: "memset", header: "<string.h>".}

template copyCaptures(dst, src, n: untyped) =
  ## ``Span`` is a plain two-int value, so a snapshot moves in one block.
  ## A template so the ``addr`` operands are only taken when ``n > 0``.
  if n > 0:
    copyMem(addr dst, addr src, n * sizeof(Span))

proc `==`(a, b: CapOff): bool {.borrow.}
proc `<`(a, b: CapOff): bool {.borrow.}

const NoCapOff = CapOff(-1)
  ## "This snapshot pushed no slot."  The ``doAssert``s below catch a use of
  ## one; the bounds check cannot, since ``-d:danger`` removes it and a
  ## ``copyMem`` from ``capSaves[-1]`` then corrupts the heap silently.

proc capMark(ctx: MatchContext): CapOff {.inline.} =
  ## The current top of ``capSaves``, for trimming back to later.
  CapOff(ctx.capSavesLen)

template checkSlot(ctx: MatchContext, off: CapOff) =
  ## Bounds check for a slot of the explicit-length ``capSaves`` buffer: the
  ## seq itself is never shrunk, so its own check cannot see a released slot.
  ## Dropped under danger.
  assert int(off) + ctx.captures.len <= ctx.capSavesLen, "read a released capture slot"

proc releaseTo(ctx: MatchContext, off: CapOff) {.inline.} =
  ## Release ``off``'s slot and everything above it.
  doAssert off != NoCapOff, "released a snapshot that pushed no slot"
  ctx.capSavesLen = int(off)

proc retainSlot(ctx: MatchContext, off: CapOff) {.inline.} =
  ## Release everything above ``off``'s slot but keep the slot itself, so a
  ## later rollback can still read it.  The one place that knows a slot is
  ## ``captures.len`` elements wide rather than one.
  doAssert off != NoCapOff, "retained a snapshot that pushed no slot"
  ctx.capSavesLen = int(off) + ctx.captures.len

proc capturesBackTo(ctx: MatchContext, off: CapOff) {.inline.} =
  ## Copy the slot at ``off`` back into ``ctx.captures``, leaving it in place.
  doAssert off != NoCapOff, "restored a snapshot that pushed no slot"
  ctx.checkSlot off
  copyCaptures(ctx.captures[0], ctx.capSaves[int(off)], ctx.captures.len)

proc pushCaptures(ctx: MatchContext): CapOff {.inline.} =
  ## Copy ``ctx.captures`` onto the side stack and return its slot offset.
  result = capMark(ctx)
  let n = ctx.captures.len
  let top = int(result) + n
  if top > ctx.capSaves.len:
    ctx.capSaves.setLen(max(top, max(64, ctx.capSaves.len * 2)))
  copyCaptures(ctx.capSaves[int(result)], ctx.captures[0], n)
  ctx.capSavesLen = top
  if top > ctx.capSavesPeak:
    ctx.capSavesPeak = top

proc popCapturesTo(ctx: MatchContext, off: CapOff) {.inline.} =
  ## Copy the slot at ``off`` back into ``ctx.captures`` and release it.
  capturesBackTo(ctx, off)
  releaseTo(ctx, off)

template altCheckPush(ctx: MatchContext) =
  ## Debug builds only: snapshot the captures for the alternation choice just
  ## pushed.  An alternation takes no snapshot of its own, since every capture
  ## written after its choice point carries an undo popped first; the debug
  ## pops assert that, so a writer that leaves none fails the suites rather
  ## than an answer.
  when not defined(release):
    ctx.choices[ctx.choicesLen - 1].aCapCheck = pushCaptures(ctx)

template altCheckPop(ctx: MatchContext, top: int) =
  ## Debug builds only: the captures are what [altCheckPush] saw.
  when not defined(release):
    let off = int(ctx.choices[top].aCapCheck)
    for i in 0 ..< ctx.captures.len:
      doAssert ctx.capSaves[off + i] == ctx.captures[i],
        "a capture written after an alternation left no undo"

template altCheckDrop(ctx: MatchContext, top: int) =
  ## Debug builds only: release [altCheckPush]'s slot with its choice.
  when not defined(release):
    releaseTo(ctx, ctx.choices[top].aCapCheck)

proc saveScalars(ctx: MatchContext): ScalarState {.inline.} =
  ## Snapshot everything but the capture vector.  Nothing is pushed onto
  ## ``capSaves``, so the result rolls back with ``restoreScalars`` only.
  ScalarState(
    pos: ctx.pos,
    flags: ctx.flags,
    keepStart: ctx.keepStart,
    absentEnd: ctx.absentEnd,
    lookLimit: ctx.lookLimit,
    graphemeMode: ctx.graphemeMode,
  )

proc save(ctx: MatchContext): SavedState =
  SavedState(scalars: saveScalars(ctx), capOff: pushCaptures(ctx))

proc pos(s: SavedState): int {.inline.} =
  s.scalars.pos

proc restoreScalars(ctx: MatchContext, s: ScalarState) {.inline.} =
  ctx.pos = s.pos
  ctx.flags = s.flags
  ctx.keepStart = s.keepStart
  ctx.absentEnd = s.absentEnd
  ctx.lookLimit = s.lookLimit
  ctx.graphemeMode = s.graphemeMode

proc restoreScalarsKeepingStart(ctx: MatchContext, s: ScalarState) {.inline.} =
  ## Roll back to ``s`` as ``restoreScalars`` does, but leave ``keepStart``
  ## where the body left it.  Oniguruma keeps a ``\K`` inside a positive
  ## lookaround the way it keeps the captures: the assertion is zero-width, yet
  ## the match start it moved survives.  The caller's rollback still carries the
  ## old ``keepStart``, so backtracking past the lookaround undoes this along
  ## with the captures.  A bare ``lkAhead`` (call depth 1, no choice below it)
  ## leaves no rollback at all and calls this directly: nothing can backtrack
  ## past it, and a failure fails the attempt.  A ``lookBodyPure`` body pushes no rollback and never
  ## comes here: the look-arounds roll it back with ``restoreScalars``, and the
  ## conditional passes ``keepKeptStart = false`` to [keepLookCaptures].  That
  ## is safe only because ``markQuantBodyPure`` calls ``akKeep`` impure.
  ##
  ## A body may run past where the outer match ends, so the kept start can sit
  ## ahead of it.  Every site that reports it clamps to the match end, the way
  ## Oniguruma's ``OP_END`` does with ``(pkeep > s) ? s : pkeep``.
  let kept = ctx.keepStart
  restoreScalars(ctx, s)
  ctx.keepStart = kept

proc restore(ctx: MatchContext, s: SavedState) {.inline.} =
  ## Roll back to ``s`` and release its slot on the side stack.
  restoreScalars(ctx, s.scalars)
  popCapturesTo(ctx, s.capOff)

proc restoreUndone(ctx: MatchContext, s: SavedState) {.inline.} =
  ## Roll back to ``s`` after a body run above it failed, and release its
  ## slot.  A failed machine pops every choice it pushed down to its base,
  ## and every capture it wrote left one that puts the group back, so the
  ## captures already hold the snapshot: copying it back, a ``Span`` per
  ## group, was most of a failed look-ahead's cost in a pattern of a hundred
  ## groups.  Debug builds compare, as [altCheckPop] does.
  restoreScalars(ctx, s.scalars)
  when not defined(release):
    ctx.checkSlot s.capOff
    let off = int(s.capOff)
    for i in 0 ..< ctx.captures.len:
      doAssert ctx.capSaves[off + i] == ctx.captures[i],
        "a failed body left a capture written"
  releaseTo(ctx, s.capOff)

proc rewind(ctx: MatchContext, s: SavedState) {.inline.} =
  ## Roll back to ``s`` but keep its slot, so it can be replayed again.
  ## The caller is responsible for releasing the stack afterwards.
  restoreScalars(ctx, s.scalars)
  capturesBackTo(ctx, s.capOff)

proc drop(ctx: MatchContext, s: SavedState) {.inline.} =
  ## Release ``s``'s slot without rolling anything back.  Only legal when the
  ## body above it wrote no captures, or a retained snapshot below ``s``
  ## already undoes them (as a ``chLookbehindAlt`` entry does).  Otherwise the
  ## caller wants ``keepCaptures``.
  releaseTo(ctx, s.capOff)

proc keptCaptureChoice(ctx: MatchContext, s: SavedState, framesLen: int32): Choice =
  ## Build the rollback a caller leaves behind for the captures a body wrote
  ## above ``s``, consuming ``s``'s slot either way.  The caller pushes the
  ## result, or writes it over an entry it already owns.  Every construct that
  ## keeps captures past its own scope needs one: the nested machine released
  ## its ``chUndoCapture`` entries on the way out, so without an entry here
  ## the captures leak past the enclosing construct.
  ##
  ## Retaining the snapshot costs a ``Span`` per group in the pattern however
  ## few the body touched; a run of changed groups costs a wider entry each
  ## but only for those.  So count first and take the cheaper one, crossing
  ## over at a third of the vector rather than the two thirds the sizes
  ## suggest, since a run lives in a buffer that grows in steps.  The two are
  ## equivalent: a write made after this entry carries its own undo, popped
  ## first, so every group outside the run already holds the snapshot's value.
  doAssert s.capOff != NoCapOff, "kept the captures of a snapshot that pushed no slot"
  ctx.checkSlot s.capOff
  let n = ctx.captures.len
  let base = int(s.capOff)
  # The run is written as the groups are compared, in one pass: at
  # ``retainAt`` changed groups the snapshot is the cheaper entry, and the
  # run written so far is dropped.  The fields compared by hand, since the
  # ``==`` Nim derives for ``Span`` is a call per group.
  let retainAt = (n * sizeof(Span) + sizeof(CapUndo) * 2 - 1) div (sizeof(CapUndo) * 2)
  let off = int32(ctx.capUndosLen)
  var changed = 0
  var retain = retainAt == 0
  if not retain:
    for i in 0 ..< n:
      let before = ctx.capSaves[base + i]
      let now = ctx.captures[i]
      if before.a != now.a or before.b != now.b:
        inc changed
        if changed >= retainAt:
          retain = true
          break
        pushCapUndo(ctx, int32(i), before)
  if retain:
    ctx.capUndosLen = int(off)
    retainSlot(ctx, s.capOff)
    return Choice(kind: chUndoState, usFramesLen: framesLen, usSaved: s)
  releaseTo(ctx, s.capOff)
  Choice(
    kind: chUndoSparse, upFramesLen: framesLen, upUndoOff: off, upScalars: s.scalars
  )

proc keepCaptures(ctx: MatchContext, s: SavedState) =
  ## Commit to captures written above ``s``, leaving ``s`` behind as their
  ## rollback in whichever shape ``keptCaptureChoice`` picks.
  ctx.pushChoice keptCaptureChoice(ctx, s, ctx.framesLen.int32)

proc keepLookCaptures(
    ctx: MatchContext, node: Node, s: SavedState, keepKeptStart = true
) =
  ## Finish a positive lookaround that matched: roll the scalars back to ``s``
  ## and keep what the (zero-width) body captured.  A lookaround commits to
  ## its first answer, so the entry only ever undoes; a divided look-behind
  ## (``lookDivided``), which does retry, keeps its own ``chLookbehindAlt``
  ## snapshot instead.
  ## ``\K`` is kept alongside the captures -- see
  ## ``restoreScalarsKeepingStart``.  The two are separate policies: a caller
  ## that wants only the captures passes ``keepKeptStart = false``, which is
  ## what a *failed* negative assertion does.
  if keepKeptStart:
    restoreScalarsKeepingStart(ctx, s.scalars)
  else:
    restoreScalars(ctx, s.scalars)
  if node.lookBodyPure:
    # Only the ``(?(?!...)...)`` condition gets here with a pure body; the
    # look-arounds proper answer one without a capture snapshot.
    releaseTo(ctx, s.capOff)
  else:
    keepCaptures(ctx, s)

proc saveStackLens(ctx: MatchContext): seq[int] =
  ## Snapshot the per-group ``captureStacks[i].len`` so a lookaround body
  ## cannot leak recursion-level capture frames.  Lengths suffice:
  ## ``matchCapture`` already restores in-place values on failure, so only
  ## growth is visible.  When the stacks are clean the snapshot is left
  ## empty — ``restoreStackLens`` then trims everything back to zero.
  if ctx.captureStacksDirty:
    result = newSeq[int](ctx.captureStacks.len)
    for i in 0 ..< ctx.captureStacks.len:
      result[i] = ctx.captureStacks[i].len

proc restoreStackLens(ctx: MatchContext, savedLens: sink seq[int]) =
  ## Trim each ``captureStacks[i]`` back to its saved length, keeping the
  ## inner ``seq`` capacity.  An empty snapshot means "trim everything"
  ## (see ``saveStackLens``).
  if savedLens.len == 0:
    if ctx.captureStacksDirty:
      for i in 0 ..< ctx.captureStacks.len:
        ctx.captureStacks[i].setLen(0)
      ctx.captureStacksDirty = false
    return
  for i in 0 ..< savedLens.len:
    if i < ctx.captureStacks.len:
      ctx.captureStacks[i].setLen(savedLens[i])
  # Recompute dirty flag: if every stack we touched is now empty AND no
  # later stack was added, captureStacks is back to a clean state.
  var stillDirty = false
  for i in 0 ..< ctx.captureStacks.len:
    if ctx.captureStacks[i].len > 0:
      stillDirty = true
      break
  ctx.captureStacksDirty = stillDirty

proc matchSeqCont(ctx: MatchContext, parent: Node, idx: int, cont: ContId): bool =
  template nodes(): untyped =
    parent.children

  # Walk consecutive absent markers iteratively so long marker runs do not
  # consume native stack where no guard observes them.  A marker's end
  # outlives the sequence (see ``runMachine``'s ``abRange`` arm), so only a
  # failed walk puts it back.
  #
  # Serves the ``runCont`` path; the loop answers markers inline.
  let base = ctx.framesLen
  let entryEnd = ctx.absentEnd
  var i = idx
  var ok: bool
  while true:
    if i >= nodes.len:
      ok = runContFromMachine(ctx, cont)
      break
    let node = nodes[i]
    # Under an enclosing scan the markers are not shortcuts but refusals, so
    # let the general path answer them; see ``absentScan``.
    if node.kind == nkAbsent and node.absentKind == abRange and not ctx.absentSuppressed:
      # (?~|absent): narrow range to exclude absent.
      ctx.absentEnd = findAbsentPos(ctx, node.absentBody, ctx.pos)
      inc i
      continue
    if node.kind == nkAbsent and node.absentKind == abClear and not ctx.absentSuppressed:
      # (?~|): clear absent range limit.
      ctx.absentEnd = ctx.subject.len
      inc i
      continue
    if i + 1 >= nodes.len:
      # Last child: its continuation *is* ``cont``, so skip the frame entirely.
      ok = matchWithCont(ctx, nodes[i], cont)
      break
    let fid = pushFrame(
      ctx,
      Frame(kind: ckSeqContinue, parent: cont, sNode: parent.id, sIdx: int32(i + 1)),
    )
    ok = matchWithCont(ctx, nodes[i], fid)
    break
  ctx.framesLen = base
  if not ok:
    ctx.absentEnd = entryEnd
  ok

proc matchEncodedBytes(ctx: MatchContext, target: Rune, p: int): int =
  ## [matchBytes] for a character of more than one byte.  Indexes the
  ## subject directly: a helper shared with ``fold_unravel.spelledAs`` over
  ## ``oaTo`` cost the lazy bench item +2.6% instructions (the view's bound
  ## checks).
  var buf: array[4, char]
  let n = utf8Encode(int32(target), buf)
  if p + n > ctx.subjectEnd:
    return -1
  for i in 0 ..< n:
    if ctx.subject[p + i] != buf[i]:
      return -1
  p + n

proc matchBytes(ctx: MatchContext, target: Rune, p: int): int {.inline.} =
  ## Compare the encoding of ``target`` against the subject at ``p``.
  ## Returns the position just past it, or -1 on mismatch.  Oniguruma holds a
  ## case-sensitive literal as the bytes it was written with and compares
  ## those, so this never decodes the subject: an overlong encoding of the
  ## same code point is a different byte string and does not match.
  if int32(target) < 0x80:
    # One byte, and no encoding to build for it.
    if p < ctx.subjectEnd and ctx.subject[p] == char(int32(target)):
      p + 1
    else:
      -1
  else:
    matchEncodedBytes(ctx, target, p)

const
  PlainWay = 1'u32
    ## A leaf's first way, its own character: bit 0 of a ways mask, as
    ## [leafWays] numbers them.
  LiteralWays = 0b11'u32
    ## Ways one literal can match: direct compare plus ``(?i)`` multi-char fold.

proc literalAdvance(ctx: MatchContext, node: Node, target: Rune, variant: int): int =
  ## End offset of the ``variant``-th way ``target``, the rune of literal
  ## ``node``, matches at ``ctx.pos``, or -1. Leaves ``ctx.pos`` alone; caller
  ## keeps untried variants.
  let start = ctx.pos
  if start >= ctx.subjectEnd:
    return -1
  if rfIgnoreCase notin ctx.flags:
    return
      if variant == 0:
        matchBytes(ctx, target, start)
      else:
        -1
  var code: int32
  var next: int
  if not decodeChar(ctx, start, code, next):
    return -1
  if variant == 0:
    # Case-insensitive compare reads through class containers, so overlong
    # ASCII encodings still fail.
    let r = Rune(code)
    if codeIsClassifiable(code, next - start) and
        (r == target or caseInsensitiveMatch(r, target, ctx.flags)):
      # Only a fold source has a plain way to check ([plainSpelled]); the
      # set test keeps every other literal off the call.
      if plainWayChecked(target, ctx.flags) and
          not plainSpelled(
            ctx.subject.oaTo(ctx.subjectEnd), node, target, start, next, code, ctx.flags
          ):
        return -1
      return next
    return -1
  if variant != 1:
    return -1
  # Multi-char fold: pattern char folds to multiple chars (e.g., ß → ss)
  literalFoldEnd(ctx.subject.oaTo(ctx.subjectEnd), node, target, start, ctx.flags)

const BulkCompareLen = 16
  ## Byte length from which a run goes through ``memcmp``; below it the call
  ## costs more than the compares it saves.

proc generalRunEnd(ctx: MatchContext, node: Node): int {.noinline.} =
  ## [stringAdvance] past its ASCII compare: a subject byte above 0x7F, a
  ## non-ASCII run, or too little subject left for one byte a character.
  ## Out of line, so the common compare keeps a short prologue.
  let runes {.cursor.} = node.runes
  if ctx.pos >= ctx.subjectEnd:
    # Most runs that get here: a start at the end, which no call need answer.
    return -1
  when not defined(release):
    # A string built after ``markFoldedRuns`` reads both marks ``false`` and
    # takes the loop below, which applies no multi-character fold: ``(?i)ss``
    # would miss ``ß``.  The compiler checks every mark on the final tree
    # too (``foldMarksHold``).
    if foldsAboveAscii(ctx.flags):
      assert node.runUneven == unevenMark(runes, node.runBehind),
        "nkString built after markFoldedRuns"
  if node.runUneven and foldsMultiChar(ctx.flags):
    # Oniguruma's windows ([foldedRunEnd]).
    return foldedRunEnd(ctx.subject.oaTo(ctx.subjectEnd), ctx.pos, runes, ctx.flags)
  # One character at a time, each compared as a class of its case variants,
  # with no multi-character fold: outside a look-behind such a string holds
  # no window and no fold source, folding stops at U+007F, or
  # ``rfSimpleCaseFold`` folds no character with several.  Inside one, and
  # under that flag, Oniguruma unravels it one character for one, and a fold
  # source no other character shares stays its own bytes; under that flag
  # every fold source does ([behindSpelled]).
  # Oniguruma also keeps a non-ASCII character with no case fold at all as
  # its bytes, inside a look-behind and out, and under ``(?I)`` every
  # non-ASCII one; this loop reads those leniently still
  # (MALFORMED_SUBJECTS).  Only a marked string can hold a fold source.
  let checkAlone = (node.runBehind or node.runUneven) and foldsAboveAscii(ctx.flags)
  var p = ctx.pos
  for target in runes:
    if p >= ctx.subjectEnd:
      return -1
    var code: int32
    var next: int
    if not decodeChar(ctx, p, code, next):
      return -1
    let r = Rune(code)
    if not codeIsClassifiable(code, next - p) or
        not (r == target or caseInsensitiveMatch(r, target, ctx.flags)):
      return -1
    if checkAlone and
        not behindSpelled(
          ctx.subject.oaTo(ctx.subjectEnd), target, p, next, code, ctx.flags
        ):
      return -1
    p = next
  p

proc stringAdvance(ctx: MatchContext, node: Node): int =
  ## End offset of ``node``'s run of literals matched at ``ctx.pos``, or -1.
  ## Single parse, no variants. Leaves ``ctx.pos`` alone.
  if rfIgnoreCase notin ctx.flags:
    # Every character has one encoding here, so comparing the run's bytes is
    # the same test as comparing it character by character.
    let n = node.bytes.len
    if n == 0:
      return -1
    if ctx.pos + n > ctx.subjectEnd:
      return -1
    if n >= BulkCompareLen:
      if not equalMem(addr ctx.subject.data[ctx.pos], unsafeAddr node.bytes[0], n):
        return -1
    else:
      for i in 0 ..< n:
        if ctx.subject[ctx.pos + i] != node.bytes[i]:
          return -1
    return ctx.pos + n

  let runes {.cursor.} = node.runes
  if node.bytes.len == runes.len and ctx.pos + runes.len <= ctx.subjectEnd:
    # One byte per character: the run is pure ASCII, and no multi-character
    # fold starts from ASCII, so while the subject stays ASCII the two line up
    # byte for character.  A high byte can still match through a fold (ſ for
    # s), so it hands the run back to the general loop instead of rejecting.
    var k = 0
    while k < runes.len:
      let sb = uint8(ctx.subject[ctx.pos + k])
      if sb >= 0x80'u8:
        break
      if asciiFoldByte(sb) != uint8(node.foldedBytes[k]):
        return -1
      inc k
    if k == runes.len:
      return ctx.pos + runes.len

  generalRunEnd(ctx, node)

proc charTypeAdvance(ctx: MatchContext, ct: CharTypeKind): int =
  ## End offset of ``ct`` matched at ``ctx.pos``, or -1. Single way only.
  ## Leaves ``ctx.pos`` alone.
  let start = ctx.pos
  if start >= ctx.subjectEnd:
    return -1
  # \X works on a byte sequence rather than a single decoded character, so it
  # runs first.  It reads a cluster, or a word under (?y{w}); ``.`` reads one
  # character under any mode, as in Oniguruma.
  if ct == ctGraphemeCluster:
    # A cluster still starts with a character, so a sequence truncated by the
    # end of the subject is no cluster either.
    var probe: int32
    var probeNext: int
    if not decodeChar(ctx, start, probe, probeNext):
      return -1
    # Resolve the cluster against the consumption window, not the subject:
    # one running past it ends at it.
    template clipped(): untyped =
      toOpenArray(ctx.subject.data, 0, ctx.subjectEnd - 1)

    let clusterEnd =
      if ctx.graphemeMode == gmWord:
        nextWordSegmentEnd(clipped(), start)
      else:
        nextGraphemeClusterEnd(clipped(), start)
    return if clusterEnd > start: clusterEnd else: -1

  # ASCII fast path.  A byte below 0x80 is a one-byte character that decodes
  # to itself and that ``codeIsClassifiable`` admits, so the type is one
  # membership test on it.  ``\R`` is the exception: "\r\n" is one match two
  # bytes wide.
  let lead = ctx.subject[start].uint8
  if lead < 0x80 and ct != ctNewlineSeq:
    if ct == ctDot and rfMultiLine in ctx.flags:
      return start + 1
    return
      if lead in AsciiCharTypeSets[ct]:
        start + 1
      else:
        -1

  var code: int32
  var next: int
  if not decodeChar(ctx, start, code, next):
    return -1
  let classifiable = codeIsClassifiable(code, next - start)

  # Newline sequence: \R matches \r\n, \r, \n, \v, \f, or a Unicode line
  # separator.  It reads as a positive class over those code points, so an
  # unclassifiable character — an overlong "\xC0\x8A", a stray 0x85 byte —
  # matches none of them.
  if ct == ctNewlineSeq:
    if not classifiable:
      return -1
    if code == 0x0D:
      var e = next
      if e < ctx.subjectEnd and ctx.subject[e] == '\n':
        inc e
      return e
    elif code in [0x0A'i32, 0x0B, 0x0C, 0x85, 0x2028, 0x2029]:
      return next
    else:
      return -1

  let r = Rune(code)
  # ``member`` is the positive class test; the negative types invert it.
  # Every type below except ``\w``/``\W`` and ``\O`` is a class, so its
  # members are only reachable by a character ``codeIsClassifiable`` admits.
  # ``\w`` and ``\W`` test the code point directly, the way Oniguruma's
  # OP_WORD does, and so also see a one-byte character above U+007F.
  let matched =
    case ct
    of ctDot:
      rfMultiLine in ctx.flags or not (classifiable and code == 0x0A)
    of ctNotNewline:
      not (classifiable and code == 0x0A)
    of ctWord:
      isWordChar(r, rfAsciiWord in ctx.flags or rfAsciiPosix in ctx.flags)
    of ctNotWord:
      not isWordChar(r, rfAsciiWord in ctx.flags or rfAsciiPosix in ctx.flags)
    of ctDigit:
      classifiable and
        isDigitChar(r, rfAsciiDigit in ctx.flags or rfAsciiPosix in ctx.flags)
    of ctNotDigit:
      not (
        classifiable and
        isDigitChar(r, rfAsciiDigit in ctx.flags or rfAsciiPosix in ctx.flags)
      )
    of ctSpace:
      classifiable and
        isSpaceChar(r, rfAsciiSpace in ctx.flags or rfAsciiPosix in ctx.flags)
    of ctNotSpace:
      not (
        classifiable and
        isSpaceChar(r, rfAsciiSpace in ctx.flags or rfAsciiPosix in ctx.flags)
      )
    of ctHexDigit:
      classifiable and isHexDigitChar(r)
    of ctNotHexDigit:
      not (classifiable and isHexDigitChar(r))
    of ctAnyChar:
      true
    of ctNewlineSeq, ctGraphemeCluster:
      false # unreachable: handled above
  if matched: next else: -1

proc anchorHolds(ctx: MatchContext, kind: AnchorKind): bool =
  ## Whether zero-width ``kind`` holds at ``ctx.pos``. Pure; ``akKeep`` effect
  ## belongs to the committing caller.  A malformed byte's cut is no line
  ## edge (``MatchContext.cutStart``, ``cutEnd``).
  case kind
  of akLineBegin:
    ctx.pos == 0 and not ctx.cutStart or
      (ctx.pos > 0 and ctx.pos < ctx.subject.len and ctx.subject[ctx.pos - 1] == '\n')
  of akLineEnd:
    if ctx.pos >= ctx.subject.len:
      not ctx.cutEnd
    else:
      ctx.subject[ctx.pos] == '\n'
  of akStringBegin:
    moNotBeginString notin ctx.matchOptions and ctx.pos == 0 and not ctx.cutStart
  of akStringEnd:
    ctx.pos >= ctx.subject.len and not ctx.cutEnd
  of akStringEndOrNewline:
    (if ctx.pos >= ctx.subject.len: not ctx.cutEnd else: false) or
      (ctx.pos == ctx.subject.len - 1 and ctx.subject[ctx.pos] == '\n')
  of akSearchBegin:
    moNotBeginPosition notin ctx.matchOptions and ctx.pos == ctx.searchStart
  of akKeep:
    true
  of akWordBoundary, akNotWordBoundary:
    false # handled in matchWithCont dispatch before reaching here
  of akWordBegin, akWordEnd:
    wordEdgeAt(
      ctx.subject.oa,
      ctx.pos,
      ctx.subjectEnd,
      kind == akWordBegin,
      rfAsciiWord in ctx.flags or rfAsciiPosix in ctx.flags,
      ctx.cutPrevWord,
      ctx.prevHead,
    )
  of akGraphemeBoundary:
    if ctx.graphemeMode == gmWord:
      isWordBoundaryUax29(ctx.subject.oa, ctx.pos)
    else:
      isGraphemeBoundary(ctx.subject.oa, ctx.pos)
  of akNotGraphemeBoundary:
    if ctx.graphemeMode == gmWord:
      not isWordBoundaryUax29(ctx.subject.oa, ctx.pos)
    else:
      not isGraphemeBoundary(ctx.subject.oa, ctx.pos)

proc progressedSince(ctx: MatchContext, snap: CapOff, groups: uint32): bool {.inline.} =
  ## Whether an iteration that ended where it began still counts as one, so
  ## the repeat goes on instead of stopping there: Oniguruma's
  ## ``STACK_EMPTY_CHECK_MEM``.  It does when a group in ``groups`` (the
  ## repeat's ``Regex.emptyStatus``) was set for the first time, or moved --
  ## unless it was empty before and is empty still, since an empty span reads
  ## the same wherever it sits.  ``snap`` holds the captures as the iteration
  ## found them; ``NoCapOff`` means a body that writes none.  No other change
  ## counts, as in Oniguruma's ``EMPTY_CHECK_END``.
  ##
  ## The copies whose empty match has to go on (``Regex.repeatCopies``, from
  ## ``checkedCopies``) never get here: see the callers.  Copies past them
  ## do, and stop the repeat like any other iteration.
  if groups == 0 or snap == NoCapOff:
    return false
  ctx.checkSlot snap
  let base = int(snap)
  # Groups 1 up to ``groupSlots`` and below 32, set bits only: a repeat
  # watches few of the pattern's groups.
  var rest = groups and not 1'u32
  if ctx.groupSlots < 32:
    rest = rest and ((1'u32 shl ctx.groupSlots) - 1)
  while rest != 0:
    let g = countTrailingZeroBits(rest)
    rest = rest and (rest - 1)
    let before = ctx.capSaves[base + g]
    let after = ctx.captures[g]
    if (after.a == before.a and after.b == before.b) or after.a < 0:
      continue
    if before.a < 0 or before.a != before.b or after.a != after.b:
      return true
  false

proc emptyPassProgressed(
    ctx: MatchContext, snap: CapOff, groups: uint32
): bool {.noinline.} =
  ## [progressedSince], out of line: the possessive repeat's empty check.
  ## A possessive repeat with copies reaches the matcher as ``(?>X+)``, or
  ## ``(?>X{lo,hi})`` for an inverted range (``markQuantBodyPure``), so every
  ## iteration here is checked.
  progressedSince(ctx, snap, groups)

proc emptyPassProgressed(ctx: MatchContext, cont: ContId): bool {.noinline.} =
  ## [progressedSince] for the iteration repeat frame ``cont`` closes.  Out
  ## of line, with the frame reads, so the rare path costs ``runMachine``
  ## nothing it would spend on the common one.  An iteration among the
  ## copies Oniguruma writes out goes on where that counts (``checkedCopies``).
  let body = ctx.frames[cont].qBody
  if ctx.frames[cont].qCount < ctx.regex[].repeatCopies(body):
    return true
  progressedSince(ctx, ctx.frames[cont].qSnap, ctx.regex[].emptyStatus(body))

proc classBitmapAnswers*(node: Node, b: uint8, flags: RegexFlags): bool {.inline.} =
  ## Whether ``node``'s precomputed ASCII bitmap settles byte ``b`` on its own.
  ## The one place this gate is written; every reader of ``asciiSet`` must ask
  ## here instead of restating it.  Below 0x80 the byte is a one-byte character
  ## that decodes to itself, and the bitmap is built without case folding, so
  ## ``rfIgnoreCase`` sends the matcher back to the atoms.
  b < 0x80 and node.asciiSetOk and rfIgnoreCase notin flags

proc classHasByte(node: Node, b: uint8, flags: RegexFlags): bool =
  ## Whether one-byte char ``b`` is in the class byte set. Below U+0080 the
  ## member test answers; above only ranges crossing the ASCII boundary reach.
  ## No bitmap read here: the only caller is [classAdvance], past its fast
  ## path, so a byte the bitmap settles never arrives.
  if b < 0x80:
    let r = Rune(int32(b))
    for atom in node.atoms:
      if node.bracketClass and matchCcAtomWithFold(r, atom, flags):
        return true
      elif not node.bracketClass and matchCcAtom(r, atom, flags):
        return true
    return false
  for atom in node.atoms:
    if atom.kind == ccRange and int32(atom.rangeFrom) < 0x80 and
        int32(b) <= int32(atom.rangeTo):
      return true
  false

proc classFoldsApply(ctx: MatchContext, node: Node): bool {.inline.} =
  ## [leafgate.classFoldsApply] under the flags in force.
  classFoldsApply(node, ctx.flags)

proc classFoldOf(ctx: MatchContext, node: Node): ptr ClassFold {.inline.} =
  ## The class's [ClassFold] when it was derived under the flags in force,
  ## else nil.
  classFoldAt(ctx.regex, node.id, ctx.flags)

proc foldSourceHeld(cf: ptr ClassFold): bool {.inline.} =
  ## Whether a class whose [ClassFold] is ``cf`` may hold a multi-character
  ## fold source: false only when ``cf`` says it holds none.  ``nil``, no
  ## [ClassFold] under the flags in force, says nothing.
  cf == nil or cf.folds != 0

proc classFoldsLive(ctx: MatchContext, node: Node): bool {.inline.} =
  ## [classFoldsApply], narrowed by the [ClassFold]: a class holding no
  ## multi-character fold source has the plain way alone, though ``(?i)``
  ## applies to it.
  classFoldsApply(ctx, node) and foldSourceHeld(classFoldOf(ctx, node))

proc atomFolds(ctx: MatchContext, node: Node, open: uint32): uint32 {.noinline.} =
  ## The folds in ``open`` whose source an atom of the class accepts under
  ## the flags in force: what ``ClassFold.folds`` holds where one was derived
  ## under them.
  var rest = open
  while rest != 0:
    let i = countTrailingZeroBits(rest)
    rest = rest and (rest - 1)
    let src = Rune(MultiCharFolds[i].source)
    for atom in node.atoms:
      if matchCcAtomWithFold(src, atom, ctx.flags):
        result = result or (1'u32 shl i)
        break

# The one check on how many folds there are: ``ClassFold.folds`` and
# ``MultiCharFoldLeadMasks`` hold a bit per fold, and a ways mask one more.
static:
  doAssert MultiCharFolds.len < 32,
    "a ways mask holds the plain way and one bit per fold"

proc classFoldWays(ctx: MatchContext, node: Node): uint32 {.noinline.} =
  ## [classWays] where [classFoldsApply] holds: the plain way, and every fold
  ## variant whose source the class holds and whose expansion the lead byte
  ## at ``ctx.pos`` and, after an ASCII lead, the byte that follows can
  ## begin.  [foldVariantEnd] compares only the expansion.  Out of line:
  ## [classWays] stands at every class ``runMachine`` and ``matchWithCont``
  ## match, where reading the [ClassFold] inline measured up to 1% more
  ## ``Ir`` on bench items without ``(?i)``.
  let cf = classFoldOf(ctx, node)
  # Most classes hold no fold source; they need not read the subject.
  if not foldSourceHeld(cf) or ctx.pos >= ctx.subjectEnd:
    return PlainWay
  let lead = ctx.subject[ctx.pos].uint8
  var open = MultiCharFoldLeadMasks[lead]
  if cf != nil:
    open = open and cf.folds
  if open != 0 and lead < 0x80:
    # An ASCII first character is one byte, so the second starts right after
    # it: at "sa", ß's "ss" is turned away here and leaves no choice behind.
    open =
      if ctx.pos + 1 < ctx.subjectEnd:
        open and MultiCharFoldNextMasks[ctx.subject[ctx.pos + 1].uint8]
      else:
        0
  if cf == nil and open != 0:
    # Without a [ClassFold] the atoms answer, last since they take a walk
    # per fold still open.  A fold whose source the class lacks would leave
    # a choice that can only fail.
    open = atomFolds(ctx, node, open)
  PlainWay or (open shl 1)

proc classWays(ctx: MatchContext, node: Node): uint32 {.inline.} =
  ## The ways [classAdvance] may match ``node`` by at ``ctx.pos``: bit 0 the
  ## plain match, bit ``i + 1`` the expansion of ``MultiCharFolds[i]``.  The
  ## plain match is tried first, as Oniguruma tries a class before its
  ## multi-character folds: ``(?i)[sß]`` takes one ``s`` of ``"ss"``, and
  ## only backtracking reaches ``ß``.
  if classFoldsApply(ctx, node):
    classFoldWays(ctx, node)
  else:
    PlainWay

proc foldVariantEnd(ctx: MatchContext, node: Node, fold: int): int {.noinline.} =
  ## End offset of the expansion of ``MultiCharFolds[fold]`` from
  ## ``ctx.pos``, or -1, for a way [classWays] left open: the flags and the
  ## class's members have let the fold through, so only the expansion is
  ## left to compare.  Out of line: only ``(?i)`` reaches it, and inline it
  ## kept [classAdvance] twice the size, which measured 0.3-0.8% more ``Ir``
  ## on class bench items without ``(?i)``.  The start is not an argument:
  ## passing it measured 2.5-4.3% more on ``(?i)`` classes.
  when not defined(release):
    # Debug builds only: a release build reads no [ClassFold] here.
    let cf = classFoldOf(ctx, node)
    let bit = 1'u32 shl fold
    doAssert classFoldsApply(ctx, node) and
      (if cf != nil: cf.folds and bit else: atomFolds(ctx, node, bit)) != 0,
      "a fold way the class cannot take"
  let (_, expCP, expLen) = MultiCharFolds[fold]
  # Check if the expansion matches at the current position (case-insensitively)
  var p = ctx.pos
  for i in 0 ..< expLen:
    if p >= ctx.subjectEnd:
      return -1
    var subjRune: Rune
    nextCharAt(ctx.subject.oa, p, subjRune)
    let expRune = Rune(expCP[i])
    if subjRune != expRune and simpleFold(subjRune) != simpleFold(expRune):
      return -1
  p

proc classAdvance(ctx: MatchContext, node: Node, variant: int): int =
  ## End offset of the ``variant``-th way ``node`` matches, or -1: 0 is the
  ## plain match, ``i + 1`` the expansion of ``MultiCharFolds[i]``, which
  ## only a way [classWays] left open may ask for.  Leaves ``ctx.pos`` alone.
  let start = ctx.pos
  if start >= ctx.subjectEnd:
    return -1

  if variant != 0:
    # Multi-character fold expansion, e.g. (?i:[ß]) matching "ss", which
    # [classWays] has asked the flags and the class about.
    return foldVariantEnd(ctx, node, variant - 1)

  # ASCII fast path: one bit test on an exact bitmap, the same answer
  # [classHasByte] gives but without the decode, negation applied here.
  let lead = ctx.subject[start].uint8
  if classBitmapAnswers(node, lead, ctx.flags):
    return
      if (lead in node.asciiSet) != node.negated:
        start + 1
      else:
        -1

  if lead < 0x80:
    # Under ``(?i)`` the plain bitmap is out, but the folded one may answer.
    let cf = classFoldOf(ctx, node)
    if cf != nil:
      return
        if (lead in cf.ascii) != node.negated:
          start + 1
        else:
          -1

  var code: int32
  var next: int
  if not decodeChar(ctx, start, code, next):
    return -1

  # Classes split members by encoded length: one byte looks in the byte set,
  # longer ones in code-point ranges (nothing below U+0080). Overlong
  # encodings match nothing; negation applies after lookup.
  var anyMatch = false
  if next - start == 1:
    anyMatch = classHasByte(node, uint8(code), ctx.flags)
  elif code >= 0x80:
    let r = Rune(code)
    if node.solePropOk:
      # One property and nothing else; ``ccNegUnicodeProp`` is the same lookup
      # read the other way round.
      anyMatch =
        matchUnicodeProp(r, node.atoms[0].prop, ctx.flags) ==
        (node.atoms[0].kind == ccUnicodeProp)
    else:
      for atom in node.atoms:
        if node.bracketClass and matchCcAtomWithFold(r, atom, ctx.flags):
          anyMatch = true
          break
        elif not node.bracketClass and matchCcAtom(r, atom, ctx.flags):
          anyMatch = true
          break

  let matched =
    if node.negated:
      not anyMatch
    else:
      anyMatch
  if matched: next else: -1

proc solePropCharEnd(ctx: MatchContext, node: Node): int {.inline.} =
  ## [classAdvance] of a bare ``\p{...}`` class at a byte past ASCII before
  ## ``ctx.subjectEnd``: the same answer without the paths such a lead byte
  ## never takes.  A stray byte or an overlong form goes the long way.
  let start = ctx.pos
  var code: int32
  var next: int
  if not decodeChar(ctx, start, code, next):
    return -1
  if code < 0x80 or next - start == 1:
    return classAdvance(ctx, node, 0)
  let hit =
    matchUnicodeProp(Rune(code), node.atoms[0].prop, ctx.flags) ==
    (node.atoms[0].kind == ccUnicodeProp)
  if hit: next else: -1

template isSingleWayLeaf(ctx: MatchContext, node: Node): bool =
  ## Whether ``node`` matches at most one way here; see [LeafGate].
  if ctx.gates != nil and ctx.flags == ctx.boundFlags:
    ctx.gateAt(node.id).singleWay
  else:
    singleWayLeaf(node, ctx.flags)

proc leafRunAccepts(
    ctx: MatchContext, node: Node, accept: var set[uint8]
): bool {.inline.} =
  ## The ASCII bytes ``node`` accepts here, or false when no byte set decides
  ## it; see [LeafGate].
  if ctx.gates != nil and ctx.flags == ctx.boundFlags:
    let gate = ctx.gateAt(node.id)
    if not gate.runnable:
      return false
    accept = gate.accept
    return true
  leafRunAccepts(node, ctx.flags, accept)

proc leafRunEnd(ctx: MatchContext, accept: set[uint8], limit: int): int {.inline.} =
  ## End of the run of bytes ``accept`` admits from ``ctx.pos``, stopping at
  ## ``limit``. A byte outside the set ends the run, not the repeat: the
  ## caller's per-repetition loop carries on from here.
  var p = ctx.pos
  while p < limit:
    if ctx.subject[p].uint8 notin accept:
      break
    inc p
  p

template leafRunLimit(ctx: MatchContext, qmax: int): int =
  ## Where a leaf's ASCII run from ``ctx.pos`` must stop: ``qmax``
  ## repetitions (``qmax < 0`` is unbounded), the subject end, or one byte
  ## past what the step budget can pay for, so the limit bounds the work and
  ## not only the verdict.  One exception: a greedy run [concatAnswer] hands
  ## repetitions back from is read again for their ends ([concatRepEnds])
  ## when it went past one byte a repetition, so an attempt may do up to
  ## twice the work its steps show.  Shared by [leafRunSpan],
  ## [leafRepeatRun], [runPastAscii] and [lazyScanAdvance], whose step
  ## charges must raise at the same count.
  block:
    var limit =
      if qmax < 0:
        ctx.subjectEnd
      else:
        min(ctx.subjectEnd, ctx.pos + qmax)
    # ``ctx.steps <= ctx.stepLimit`` on entry, so the budget is
    # non-negative; comparing it against the room left keeps an unlimited
    # limit from overflowing.
    let budget = ctx.stepLimit - ctx.steps
    if budget < limit - ctx.pos:
      limit = ctx.pos + budget + 1
    limit

template leafRunSpan(ctx: MatchContext, node: Node, qmax: int): int =
  ## Bytes of ``node``'s ASCII run from ``ctx.pos``, capped at ``qmax``
  ## repetitions (``qmax < 0`` is unbounded), or 0 when no byte set decides
  ## ``node``. ``ctx.pos`` is left to the caller; the steps are not -- one is
  ## charged per repetition, as ``matchWithCont`` charges them, so the same
  ## count raises on the same inputs.  [leafRepeatRun], [runPastAscii]
  ## and [lazyScanAdvance] charge the same way; keep the four in step.
  ##
  ## A template, not a proc: both repeat arms go through here on the hot path,
  ## where a call costs more than a short run saves.
  block:
    var accept: set[uint8]
    var span = 0
    if leafRunAccepts(ctx, node, accept):
      span = leafRunEnd(ctx, accept, ctx.leafRunLimit(qmax)) - ctx.pos
      if span > 0:
        ctx.steps += span
        if ctx.steps > ctx.stepLimit:
          raise newException(RegexLimitError, "match step limit exceeded")
    span

proc leafVariantAdvance(ctx: MatchContext, node: Node, variant: int): int {.inline.} =
  ## ``literalAdvance`` / ``classAdvance`` behind one signature, so a caller
  ## enumerating a leaf's ways does not have to branch on the node kind first.
  case node.kind
  of nkLiteral:
    literalAdvance(ctx, node, node.rune, variant)
  of nkEscapedLiteral:
    literalAdvance(ctx, node, node.escapedRune, variant)
  of nkCharClass:
    classAdvance(ctx, node, variant)
  else:
    -1

proc leafWays(ctx: MatchContext, node: Node): uint32 {.inline.} =
  ## The ways [leafVariantAdvance] may match literal or class ``node`` by at
  ## ``ctx.pos``, bit ``v`` for its variant ``v``.
  if node.kind == nkCharClass:
    classWays(ctx, node)
  else:
    LiteralWays

template firstWayEnd(ways: var uint32, advance: untyped): int =
  ## End offset of the lowest way in ``ways`` that fits, or -1, clearing it
  ## and every way below it.  ``advance`` is the end of way ``v``, or -1.
  var e = -1
  while ways != 0:
    let v {.inject.} = countTrailingZeroBits(ways)
    ways = ways and (ways - 1)
    e = advance
    if e >= 0:
      break
  e

const LeadLeafTrial = 32'i32 ## Positions answered before reading the refusal rate.

const LeadLeafPayoff = 8'i32
  ## Minimum refusal rate to stay on: one in eight. A refusal saves a whole
  ## attempt, worth well over eight character tests.

const LeadLeafSpare = 8'i32
  ## Starts the byte before must refuse per one the lead prefilter tests for
  ## it to stay on whatever it refuses.

const RegionTrial = 32 ## Occurrences answered before a useless region stands down.

const RegionPayoff = 4 ## Average skipped bytes per occurrence for the region to pay off.

const LeadLeafRetry = 4096'i32 ## Positions an off prefilter sits out before retry.

const LeadChainTrial = 64'i16
  ## ``leadChainWaste`` the chain's ``minRun`` read is turned off at.

const LeadChainWide: array[bool, int16] = [16'i16, 8]
  ## What a start on a byte past ASCII that the chain lets through adds to
  ## ``leadChainWaste``, by whether the run is one whose characters are
  ## counted (``MinRunCount``).  Where not, the bytes never decide it
  ## (``minRunStart``'s ``wide``), and it adds twice what a refusal takes
  ## off: with as much, the read stayed on where the two alternate, and
  ## ``\S{5,}`` over ``a 日本 b 日本`` took 1.5x.  Where counted, a start let
  ## through mostly has its run, and 16 lost ``\b\w{8,}\b`` over Japanese
  ## the 0.6x it takes with 8.

const LeadChainRetry = 1024'i16 ## Starts an off ``minRun`` read sits out before retry.

static:
  # ``leadLeafRest`` turns the chain back on with the prefilter.
  doAssert LeadLeafRetry >= LeadChainRetry

const LeadLeafCapacity = 256'i32
  ## Counter ceiling: the counters halve here, keeping the recent ratios
  ## without reaching the int32 limit.

const LeadLeafSparedCap = LeadLeafCapacity * LeadLeafSpare
  ## What ``leadLeafSpared`` stops at, so that a long refused stretch keeps
  ## the prefilter on for no more than ``LeadLeafCapacity`` tests.

proc leadWideEnd(ctx: MatchContext, node: Node): int {.gcsafe, noinline.}

proc leadLeafEnd(ctx: MatchContext, node: Node): int {.inline.} =
  ## End offset of the leaf matched at ``ctx.pos``, or -1. One character test,
  ## no writes. ``nkString`` tests the whole run; only the lazy scan reaches it.
  ## A literal or class here is single-way ([isSingleWayLeaf]), as the search
  ## pins for its lead leaf and the lazy scan and [absentLoopStep] check
  ## before they run, so its plain way is its only one.
  case node.kind
  of nkLiteral, nkEscapedLiteral, nkCharClass:
    when not defined(release):
      # Debug builds only: the gate read costs a release build at every start.
      doAssert isSingleWayLeaf(ctx, node), "a lead leaf with a second way"
    leafVariantAdvance(ctx, node, 0)
  of nkCharType:
    charTypeAdvance(ctx, node.charType)
  of nkString:
    stringAdvance(ctx, node)
  else:
    raiseAssert "leadLeaf is not a leaf kind"

proc leadLeafMatches(ctx: MatchContext, node: Node): bool {.inline.} =
  ## Whether the leaf matches at ``ctx.pos``: [leadLeafEnd], but a class at a
  ## byte past ASCII asks its [WideMemo] ([leadWideEnd]).  For the search's
  ## lead leaf; the lazy scan calls [leadLeafEnd] itself, as the class arm in
  ## its case cost ``".*?"`` +1.2% ``Ir``.  The same arms as [leadLeafEnd]'s,
  ## the class split out: a test in front of a call to it instead cost
  ## ``\w++\s`` and ``(?:\w+\s+){3,}`` +1.1..+1.3%.  A debug build checks
  ## each answer against [leadLeafEnd]'s, so the two cannot drift apart.
  let e =
    case node.kind
    of nkLiteral, nkEscapedLiteral:
      when not defined(release):
        doAssert isSingleWayLeaf(ctx, node), "a lead leaf with a second way"
      leafVariantAdvance(ctx, node, 0)
    of nkCharClass:
      when not defined(release):
        doAssert isSingleWayLeaf(ctx, node), "a lead leaf with a second way"
      if ctx.pos < ctx.subjectEnd and ctx.subject[ctx.pos].uint8 >= 0xC0'u8:
        leadWideEnd(ctx, node)
      else:
        classAdvance(ctx, node, 0)
    of nkCharType:
      charTypeAdvance(ctx, node.charType)
    of nkString:
      stringAdvance(ctx, node)
    else:
      raiseAssert "leadLeaf is not a leaf kind"
  when not defined(release):
    doAssert e == leadLeafEnd(ctx, node), "leadLeafMatches left leadLeafEnd"
  e >= 0

proc leadRepeatHolds(ctx: MatchContext, node: Node): bool {.inline.} =
  ## Whether the leaf at ``ctx.pos`` is followed by the same bytes
  ## (``(leaf)\1``). Byte comparison only; folding is excluded by the compiler.
  let e = leadLeafEnd(ctx, node)
  if e < 0:
    return false
  let w = e - ctx.pos
  if e + w > ctx.subjectEnd:
    return false
  equalMem(addr ctx.subject.data[ctx.pos], addr ctx.subject.data[e], w)

template leafAnswer(ctx: MatchContext, node: Node): bool =
  ## ``matchWithCont`` for a leaf under ``TrueCont``: one step, then the leaf's
  ## first way.  A template so [leafRepeatRun] and [lazyScanAdvance] repeat a
  ## leaf without calling back into ``matchWithCont``, whose steps they must
  ## charge: the recursion lost gcc's split of that proc,
  ## +3% Ir on the ``".*?"`` bench item.
  block:
    inc ctx.steps
    if ctx.steps > ctx.stepLimit:
      raise newException(RegexLimitError, "match step limit exceeded")
    var e = -1
    case node.kind
    of nkString:
      e = stringAdvance(ctx, node)
    of nkCharType:
      e = charTypeAdvance(ctx, node.charType)
    else:
      var ways = leafWays(ctx, node)
      e = firstWayEnd(ways, leafVariantAdvance(ctx, node, v))
    if e >= 0:
      ctx.pos = e
    e >= 0

proc lazyScanAdvance(
    ctx: MatchContext, body, nextLeaf: Node, count: var int, maxRep: int
): bool {.noinline.} =
  ## Step the lazy repeat's single-way ``body`` forward to the first
  ## position ``nextLeaf`` matches at, one repetition a step.  The machine's
  ## lazy arm and [concatAnswer] share it; both rule out a fold, then and
  ## now.  Where a byte set decides ``body`` and the ASCII bytes ``nextLeaf``
  ## can start with are known (a string or a literal past ASCII will do), the
  ## ASCII bytes ``body`` takes and ``nextLeaf`` cannot start with go as one
  ## run, charged as [leafRepeatRun] charges its run: each was a repetition,
  ## and ``nextLeaf`` fails before each.  ``ctx.pos`` and ``count`` are left at
  ## what the walk reached; the caller restores them on a false.
  ##
  ## The first position is tested before the run sets are built: where
  ## ``nextLeaf`` matches at most positions the scan ends here, and the sets
  ## cost ``\A(?:z|.*?[a-z]!)`` +10% ``Ir``.  A class or a type whose gate
  ## decides the byte is answered from it, and both sets are read where they
  ## lie: the call and the copies cost ``a(.*?)[,;]z`` +9% ``Ir``.
  when not defined(release):
    doAssert not foldsCase(ctx.flags)
  var refused = true # ``nextLeaf`` is known to fail at ``ctx.pos``
  var runSet: set[uint8]
  var sets: bool
  block first:
    if nextLeaf.kind in {nkCharClass, nkCharType} and ctx.gates != nil and
        ctx.flags == ctx.boundFlags and ctx.pos < ctx.subjectEnd:
      let b = ctx.subject[ctx.pos].uint8
      let next = ctx.gateAt(nextLeaf.id)
      if b < 0x80 and next.runnable:
        when not defined(release):
          doAssert (b in next.accept) == (leadLeafEnd(ctx, nextLeaf) >= 0),
            "a gate that left its leaf"
        if b in next.accept:
          return true
        let own = ctx.gateAt(body.id)
        sets = own.runnable
        if sets:
          runSet = own.accept - next.accept
        break first
    # With no fold an ASCII literal is its byte and a string begins with its
    # first: tested here without the call, which cost ``".*?"`` +3% ``Ir``
    # where nearly every entry refuses.
    if nextLeaf.kind == nkLiteral and int(nextLeaf.rune) < 0x80 and
        ctx.pos < ctx.subjectEnd:
      if ctx.subject[ctx.pos] == char(nextLeaf.rune):
        return true
      sets = leafRunAccepts(ctx, body, runSet)
      if sets:
        runSet.excl uint8(nextLeaf.rune)
      break first
    if nextLeaf.kind == nkString and nextLeaf.bytes.len > 0 and ctx.pos < ctx.subjectEnd and
        ctx.subject[ctx.pos] != nextLeaf.bytes[0]:
      sets = leafRunAccepts(ctx, body, runSet)
      if sets:
        runSet.excl nextLeaf.bytes[0].uint8
      break first
    if ctx.pos < ctx.subjectEnd and leadLeafEnd(ctx, nextLeaf) >= 0:
      return true
    # The set is cut down in place: a one-byte set built apart and subtracted
    # is read back wider than it was written, a stall no ``Ir`` count shows.
    sets = leafRunAccepts(ctx, body, runSet)
    if not sets:
      break first
    case nextLeaf.kind
    of nkLiteral, nkEscapedLiteral:
      # A literal's gate is never runnable, but with no fold an ASCII one
      # answers an ASCII byte by itself, and one past ASCII, compared by its
      # encoded bytes, begins at no ASCII byte: nothing to take out.
      let r = if nextLeaf.kind == nkLiteral: nextLeaf.rune else: nextLeaf.escapedRune
      if int(r) < 0x80:
        runSet.excl uint8(r)
    of nkString:
      # Not a one-byte leaf, so no gate set; with no fold it can begin only
      # at its first byte, so the run stops there and nowhere else.  A byte
      # past ASCII is outside every run set anyway.
      if nextLeaf.bytes.len > 0:
        runSet.excl nextLeaf.bytes[0].uint8
      else:
        sets = false
    else:
      var nextAcc: set[uint8]
      sets = leafRunAccepts(ctx, nextLeaf, nextAcc)
      runSet = runSet - nextAcc
  while true:
    # Only where the run takes a byte: setting up an empty one cost Japanese
    # and Cyrillic text, whose bytes are in no run set, up to +24% ``Ir``, and
    # ``(.*?) \{`` over an indentation, each space a possible start of the
    # string, +14%.
    if sets and ctx.pos < ctx.subjectEnd and ctx.subject[ctx.pos].uint8 in runSet:
      let limit = ctx.leafRunLimit(
        if maxRep < 0:
          maxRep
        else:
          maxRep - count
      )
      let e = leafRunEnd(ctx, runSet, limit)
      let span = e - ctx.pos
      ctx.steps += span
      count += span
      ctx.pos = e
      if ctx.steps > ctx.stepLimit:
        raise newException(RegexLimitError, "match step limit exceeded")
      refused = false
    if not refused and ctx.pos < ctx.subjectEnd and leadLeafEnd(ctx, nextLeaf) >= 0:
      return true
    refused = false
    if maxRep >= 0 and count >= maxRep:
      return false
    let before = ctx.pos
    if not leafAnswer(ctx, body):
      return false
    if ctx.pos == before:
      return false # zero-width: a single-way leaf cannot vary, so stop
    inc count

const LeafKinds = {nkString, nkLiteral, nkEscapedLiteral, nkCharClass, nkCharType}
  ## The nodes that are one leaf: the matcher answers one by advancing over the
  ## subject, by one of its ways, and writes nothing else.

proc isLeafBody(node: Node): bool {.inline.} =
  ## Whether a look-around body is a single leaf, and so answerable in place:
  ## by [leafBodyMatchesHere] for a look-ahead, and by [leafBodyEndsAt] at
  ## each start a look-behind tries.  A class or a type is one character of
  ## one to four bytes, so it usually has no fixed width, and the
  ## variable-length scans ask at every start they reach.
  node != nil and node.kind in LeafKinds

proc leafWaysEndAt(
    ctx: MatchContext, body: Node, targetEnd: int, window: bool
): bool {.noinline.} =
  ## [leafBodyEndsAt]'s answer from ``ctx.pos`` by every way of the leaf, for
  ## any leaf under a window.  A class or a type always comes with one:
  ## [lengthBounds] gives neither a fixed width, so [bodyWindow] grants it.
  ## Out of line, so the fixed-width string or literal stays a short call.
  let savedLimit = ctx.lookLimit
  if window:
    ctx.enterLookaroundBody(targetEnd)
  case body.kind
  of nkString:
    result = stringAdvance(ctx, body) == targetEnd
  of nkCharType:
    result = charTypeAdvance(ctx, body.charType) == targetEnd
  else:
    var ways = leafWays(ctx, body)
    result = false
    while ways != 0:
      if firstWayEnd(ways, leafVariantAdvance(ctx, body, v)) == targetEnd:
        result = true
        break
  ctx.lookLimit = savedLimit

proc leafBodyEndsAt(
    ctx: MatchContext, body: Node, st, targetEnd: int, window: bool
): bool =
  ## Whether leaf ``body`` matches from ``st`` and ends exactly at
  ## ``targetEnd``: [lookbehindBodyEndsAt]'s answer, by any of the leaf's
  ## ways, as the matcher would backtrack through them.
  ##
  ## The general path's frame, matcher re-entry and save/restore roll back
  ## what a leaf never writes: ``ctx.pos`` and the window are all of it,
  ## restored here.  The caller must have checked [isLeafBody].
  if st < 0:
    return false
  inc ctx.steps
  if ctx.steps > ctx.stepLimit:
    raise newException(RegexLimitError, "match step limit exceeded")
  let entryPos = ctx.pos
  ctx.pos = st
  result =
    if window or body.kind in {nkCharClass, nkCharType}:
      leafWaysEndAt(ctx, body, targetEnd, window)
    elif body.kind == nkString:
      stringAdvance(ctx, body) == targetEnd
    else:
      # Without a window the body has a fixed width ([bodyWindow]), and a
      # literal's second way is the multi-character fold, which carries none.
      leafVariantAdvance(ctx, body, 0) == targetEnd
  ctx.pos = entryPos

proc leafBodyMatchesHere(ctx: MatchContext, body: Node): bool =
  ## Whether leaf ``body`` matches at ``ctx.pos``.  The general path's frame,
  ## re-entry and save/restore roll back what a leaf never writes: it holds no
  ## capture, no ``\K``, no flag group and no absent operator -- the whole of
  ## what ``markQuantBodyPure`` reads -- and the advances leave ``ctx.pos``
  ## alone.  The caller must have checked [isLeafBody].
  inc ctx.steps
  if ctx.steps > ctx.stepLimit:
    raise newException(RegexLimitError, "match step limit exceeded")
  # Lift the look-behind window as ``enterLookaroundBody`` does for the general
  # path: ``subjectEnd`` reads it back through ``lookLimit``.
  let savedLimit = ctx.lookLimit
  ctx.lookLimit = NoLookLimit
  case body.kind
  of nkString:
    result = stringAdvance(ctx, body) >= 0
  of nkCharType:
    result = charTypeAdvance(ctx, body.charType) >= 0
  else:
    # Every way, not just the first, as [leafWaysEndAt] tries them: under
    # ``(?i)``, ``(?=ß)`` has to reach "ss" by the multi-character fold.  Only
    # [leafBodyEndsAt]'s fixed-width literal stops at the first, since a fold
    # carries no fixed width.
    var ways = leafWays(ctx, body)
    result = firstWayEnd(ways, leafVariantAdvance(ctx, body, v)) >= 0
  ctx.lookLimit = savedLimit

proc pureLookaheadMatches(ctx: MatchContext, body: Node): bool =
  ## Whether a look-ahead body that is ``lookBodyPure`` matches at ``ctx.pos``.
  ## Restores ``ctx`` either way, from the scalars alone: such a body writes
  ## no capture, and the nested machine trims every stack it grew before it
  ## returns (see [lookbehindBodyMatches]).
  let scalars = saveScalars(ctx)
  # A look-ahead reads forward, outside the enclosing body's span, so a
  # running look-behind window does not bound it.
  ctx.enterLookaroundBody(NoLookLimit)
  result = matchDiscardedBody(ctx, body, TrueCont)
  restoreScalars(ctx, scalars)

proc altBranchPossible(node: Node, i: int, b: uint8, hasByte: bool): bool {.inline.} =
  ## Whether alternative ``i`` can start on the byte in front of the matcher.
  ## ``altFirst`` is a superset of the bytes the branch can begin with, so a
  ## miss here is a branch that provably cannot match at this position; an
  ## alternative the analysis could not read carries ``fcNone`` and is always
  ## tried.  ``hasByte`` is false at the end of the subject, where a branch
  ## that must consume a byte cannot match either, but a zero-width one still
  ## can -- and a zero-width branch never yields a byte hint.
  case node.altFirst[i].kind
  of fcByte:
    hasByte and node.altFirst[i].byte == b
  of fcByteSet:
    hasByte and b in node.altFirst[i].bytes
  else:
    true

proc maskedAltBranch(
    ctx: MatchContext, mask: AltMask, start: int, b: uint8, hasByte: bool
): int {.noinline.} =
  ## [nextAltBranch] for an alternation with an [AltMask], out of line:
  ## inlined at its two call sites, the walk made ``runMachine`` run 4.7%
  ## more instructions on a five-branch alternation that has no mask
  ## (rebar ``sherlock-casei-en``, 2026-12-13).
  # One row of bits per byte: mask off the branches before ``start`` and
  # take the lowest bit left, a word at a time.
  let words = mask.words
  var w = start shr 6
  if w >= words:
    return -1
  let row = (if hasByte: int(b) else: 256) * words
  if mask.second.len != 0 and b < 0x80'u8 and hasByte and ctx.pos + 1 < ctx.subjectEnd:
    # The byte after an ASCII one rules out more ([AltMask.second]).
    let row2 = int(uint8(ctx.subject[ctx.pos + 1])) * words
    var bits =
      mask.bits[row + w] and mask.second[row2 + w] and (not 0'u64 shl (start and 63))
    while bits == 0:
      inc w
      if w >= words:
        return -1
      bits = mask.bits[row + w] and mask.second[row2 + w]
    return w * 64 + countTrailingZeroBits(bits)
  var bits = mask.bits[row + w] and (not 0'u64 shl (start and 63))
  while bits == 0:
    inc w
    if w >= words:
      return -1
    bits = mask.bits[row + w]
  return w * 64 + countTrailingZeroBits(bits)

proc nextAltBranch(
    ctx: MatchContext, node: Node, start: int, b: uint8, hasByte: bool
): int {.inline.} =
  ## First alternative at or after ``start`` that ``altBranchPossible``
  ## admits, or -1.  Callers hold the next *untried* index and run this again
  ## when they backtrack, instead of storing its answer at the push.  The
  ## answer is the same either way -- backtracking undoes every change to
  ## ``subjectEnd`` made after the push, ``(?~|)``'s included -- so the second
  ## run is put off until a backtrack needs it.
  let mask {.cursor.} = node.altMask
  if mask != nil:
    return maskedAltBranch(ctx, mask, start, b, hasByte)
  var i = start
  while i < node.alternatives.len:
    if altBranchPossible(node, i, b, hasByte):
      return i
    inc i
  -1

proc nextTrieBranch(
    ctx: MatchContext, trie: AltTrie, start: int32
): tuple[idx: int32, endPos: int] =
  ## Lowest-numbered alternative at or after ``start`` whose literal the
  ## subject spells at ``ctx.pos``, and the offset just past it.  ``idx`` is
  ## -1 when none does.  One walk answers the whole alternation: the caller
  ## never compares those bytes again.
  ##
  ## The order is the alternation's own, not the trie's -- two branches can
  ## both match here (``int`` and ``int8`` at ``int8``) -- which is why the
  ## terminals carry their index.
  ##
  ## Walked again on each backtrack rather than at the push, as
  ## [nextAltBranch] is run again.
  result = (idx: -1'i32, endPos: 0)
  var p = ctx.pos
  if p >= ctx.subjectEnd or uint8(ctx.subject[p]) notin trie.firstBytes:
    # Nothing the root can step on, and ``buildAltTrie`` refuses an empty
    # branch, so there is no root terminal either.
    return
  var state = 0'i32
  while true:
    let st = trie.states[state]
    for k in st.termOff ..< st.termOff + st.termLen:
      let ti = trie.terms[k]
      if ti < start:
        continue
      if result.idx < 0 or ti < result.idx:
        result.idx = ti
        result.endPos = ctx.pos + int(st.depth)
      else:
        # The run is ascending, so nothing further in it can beat ``idx``.
        break
    if result.idx == start:
      # ``start`` is the floor the caller asked from, so nothing deeper can
      # be admitted earlier.  Stopping here keeps ``(a|aaaaaaaa...)`` from
      # spelling out the long branch at every position and every backtrack.
      return
    if p >= ctx.subjectEnd:
      return
    let b = uint8(ctx.subject[p])
    # A wide state steps from its row in one load; a narrow one walks its
    # ascending edges, which gives up in a compare or two.
    var nxt = -1'i32
    if st.rowOff >= 0:
      nxt = trie.rows[st.rowOff + int32(b)]
    else:
      for e in st.edgeOff ..< st.edgeOff + st.edgeLen:
        if trie.edges[e].label == b:
          nxt = trie.edges[e].next
          break
        if trie.edges[e].label > b:
          break
    if nxt < 0:
      return
    state = nxt
    inc p

proc matchWordBoundary(ctx: MatchContext): bool =
  let asciiOnly = rfAsciiWord in ctx.flags or rfAsciiPosix in ctx.flags
  # ``\b`` is zero-width, so it reads the real next character: an absent
  # range and a look-behind window bound only consumption.  The start of the
  # subject is the exception, as in Oniguruma (``DATA_ENSURE(1)`` in
  # ``WORD_BOUNDARY``): an empty range there is an empty string, which has no
  # boundary.  Fixed-length look-behind bodies take no window (see
  # tuneLookBehinds) and still hold at 0.  A start that a malformed byte cuts
  # is not the subject's; a cut end alone leaves the start what it is.
  if ctx.pos == 0 and ctx.subjectEnd == 0 and not ctx.cutStart:
    return false
  let prevIsWord =
    if ctx.pos > 0:
      # UTF-8 is self-synchronising: a byte below 0x80 is a whole character
      # that [isWordChar] answers from the ASCII table whatever
      # ``asciiOnly`` says. The same answer, without the backward walk.
      let prev = ctx.subject[ctx.pos - 1].uint8
      if prev < 0x80:
        asciiHas(int32(prev), acWord)
      else:
        # Read as Oniguruma reads it ([onigPrevCode]): on malformed input
        # not always the character [prevCharAt] finds.
        isWordChar(Rune(onigPrevCode(ctx.subject.oa, ctx.pos, ctx.prevHead)), asciiOnly)
    else:
      # Nothing precedes the view, or in line mode what rg reads before a cut.
      ctx.cutPrevWord and not asciiOnly
  let nextIsWord =
    if ctx.pos < ctx.subject.len:
      let lead = ctx.subject[ctx.pos].uint8
      if lead < 0x80:
        # As above, and a one-byte decode cannot be truncated.
        asciiHas(int32(lead), acWord)
      else:
        # ``\b`` reads the code point directly, like ``\w``: no class
        # containers are involved, so a one-byte character above U+007F
        # counts.  A sequence the end truncates is one too ([onigCodeAt]).
        isWordChar(Rune(onigCodeAt(ctx.subject.oa, ctx.pos)), asciiOnly)
    else:
      false
  prevIsWord xor nextIsWord

proc atCut(ctx: MatchContext): bool {.noinline.} =
  ## Line mode: whether ``ctx.pos`` is an edge of the view that a malformed
  ## byte cuts (``MatchContext.cut``).  ``\B`` does not hold there, as rg's
  ## does not beside a byte that is not UTF-8, unless at a cut start a
  ## character decodes before the view (``cutPrevValid``).  Under ``(?W)``
  ## or ``(?P)`` a cut is no exception, rg's ASCII ``\B`` being ``\b``
  ## negated, a malformed byte being a non-word one.  The matcher's check:
  ## the prefilter (``leadAnchorsHold``) does not make it, so it admits a
  ## ``\B`` the matcher refuses, and refuses nothing more.
  if rfAsciiWord in ctx.flags or rfAsciiPosix in ctx.flags:
    return false
  ctx.pos == 0 and ctx.cutStart and not ctx.cutPrevValid or
    ctx.pos >= ctx.subject.len and ctx.cutEnd

proc leadAnchorsHold(ctx: MatchContext): bool {.inline.} =
  ## Whether every leading assertion holds at ``ctx.pos``.
  for i in 0 ..< ctx.leadAnchorsLen:
    let a = ctx.leadAnchors[i]
    let holds =
      case a
      of akWordBoundary:
        matchWordBoundary(ctx)
      of akNotWordBoundary:
        not matchWordBoundary(ctx)
      else:
        anchorHolds(ctx, a)
    if not holds:
      return false
  true

proc openSpan(held: Span): Span {.inline.} =
  ## The slot of a set group ``Regex.opensUnset`` names while the group is
  ## open: unset to every reader that tests ``a >= 0`` -- a plain reference,
  ## a conditional -- yet still holding ``held``, the span the group last
  ## closed with, for a reference with a level ([lastClosed]).  In the slot
  ## itself, so every snapshot and rollback carries it along.
  Span(a: -2 - held.a, b: held.b)

proc lastClosed(s: Span): Span {.inline.} =
  ## What a reference with a level reads in a capture slot: the span, or for
  ## an open group the one [openSpan] holds.  Oniguruma's
  ## ``BACKREF_WITH_LEVEL`` walks its stack for the last span the group
  ## closed, so the open group does not hide it there.  It counts call depth
  ## on that walk and this does not; see ``backrefLeveled``.
  if s.a <= -2:
    Span(a: -2 - s.a, b: s.b)
  else:
    s

proc openedSlot(ctx: MatchContext, capIdx: int): int {.inline.} =
  ## Where ``trackOpenOrder`` keeps when group ``capIdx``'s span opened: in
  ## ``captures`` past the groups, so every snapshot and rollback carries it
  ## along with the span.  ``a`` holds the [openStamp], or -1 while the group
  ## has closed no span.  A subtraction (see ``Regex.openedLast``): a table
  ## of slots measured 5% dearer on ``(?:(?<n>a)|(?<n>\w))\k<n+0>``.
  int(ctx.openedBase) + capIdx

proc openClockSpent(ctx: MatchContext) {.noinline.} =
  ## [openStamp]'s clock is at ``int32.high``.  Under ``trackOpenOrder`` a
  ## wrapped stamp would lose the order, or read 0 and record no close, so
  ## the attempt raises; without it nothing compares the stamps, and the
  ## clock starts over.  Out of line, so the test adds no raise to the loop.
  if ctx.trackOpenOrder:
    raise newException(RegexLimitError, "match group entry limit exceeded")
  ctx.openClock = 0

proc openStamp(ctx: MatchContext): int32 {.inline.} =
  ## The stamp of a group something reads, entered now ([clearOnOpen]):
  ## later than every stamp before it in the attempt.  Only
  ## ``trackOpenOrder`` reads it, but testing the flag here measured dearer
  ## than the increment.  With no ``stepLimit`` to stop it, an attempt can
  ## enter groups 2^31 times and run the clock out ([openClockSpent]); an
  ## ``int`` stamp measured dearer than the test, up to 1.9% on items with
  ## no reference.
  if ctx.openClock == high(int32):
    ctx.openClockSpent()
  inc ctx.openClock
  ctx.openClock

proc recordOpened(ctx: MatchContext, capIdx: int, opened: int32): Span {.inline.} =
  ## Note that group ``capIdx`` closed a span its entry stamped ``opened``,
  ## and return the slot's old value for the caller's undo.
  let slot = ctx.openedSlot(capIdx)
  result = ctx.captures[slot]
  ctx.captures[slot] = Span(a: opened, b: opened)
  ctx.noteCapWrite(slot)

proc resolveCapture(ctx: MatchContext, capIdx: int, level: int, leveled: bool): Span =
  ## Resolve a capture, optionally using recursion-level stack.
  ## level > 0: access the level-th entry (1-based) in the capture stack for this group.
  ## level 0: use the current capture value.
  ## ``leveled``: the reference was written with a level (``backrefLeveled``).
  if level > 0 and capIdx > 0 and capIdx - 1 < ctx.captureStacks.len:
    let stack = ctx.captureStacks[capIdx - 1] # captureStacks is 0-based by group
    if level <= stack.len:
      return stack[level - 1] # 1-based: level 1 = first entry
    return UnsetSpan
  if capIdx >= ctx.groupSlots:
    return UnsetSpan
  if leveled:
    lastClosed(ctx.captures[capIdx])
  else:
    ctx.captures[capIdx]

proc foldedBackrefEnd(ctx: MatchContext, cap: Span, windowEnd: int): int =
  ## [backrefEnd] under ``(?i)``: Oniguruma's ``string_cmp_ic``.  The subject
  ## must hold as many bytes as the group before ``windowEnd``, and its first
  ## that many are the window the comparison reads.  Each character of the
  ## group and the character at the same place in the window fold
  ## ([caseFoldBytesAt]) to the same bytes, one for one: ``ß`` does not match
  ## ``ss``, since ``ß`` folds to ``ss`` and the ``s`` at its place to ``s``.
  ##
  ## So the window can run out before the group does, which fails, and the
  ## match can end short of it: ``(?i)(ſ)\1`` takes the one byte of ``s``
  ## from ``"ſsx"``, and finds nothing in ``"ſs"``.  A character the window
  ## ends inside folds as [caseFoldBytesAt] reads a cut one, and is taken
  ## whole: ``(?i)(sã)\1`` matches ``"sãſã"``, its window ending on the
  ## ``\xC3`` of ``ã``.
  ##
  ## ``windowEnd`` is ``subjectEnd``, Oniguruma's ``right_range``, apart from
  ## a reference written with a level, which Oniguruma measures against the
  ## end of the subject (``backref_match_at_nested_level``).  The match, and
  ## the character the window ends inside, still end by ``subjectEnd``, as a
  ## case-sensitive leveled one does; only on a malformed subject does that
  ## fail where Oniguruma goes on past it.
  let n = cap.b - cap.a
  if n == 0:
    return ctx.pos
  let e = ctx.pos + n
  if e > windowEnd:
    return -1
  let asciiOnly = rfIgnoreCaseAscii in ctx.flags
  var s1 = cap.a
  var s2 = ctx.pos
  var f1, f2: FoldBytes
  while s1 < cap.b:
    let c1 = ctx.subject[s1]
    let c2 = ctx.subject[s2]
    if c1 < '\x80' and c2 < '\x80':
      if c1 != c2 and asciiFoldByte(uint8(c1)) != asciiFoldByte(uint8(c2)):
        return -1
      inc s1
      inc s2
    else:
      block folded:
        let n = encLen(c1.uint8)
        if c1 == c2 and s1 + n <= cap.b and s2 + n <= e:
          # The same whole character folds the same.
          var i = 1
          while i < n and ctx.subject[s1 + i] == ctx.subject[s2 + i]:
            inc i
          if i == n:
            s1 += n
            s2 += n
            break folded
        let n1 = caseFoldBytesAt(ctx.subject.oa, s1, cap.b, asciiOnly, f1)
        let n2 = caseFoldBytesAt(ctx.subject.oa, s2, e, asciiOnly, f2)
        if n1 < 0 or n1 != n2 or not equalMem(addr f1[0], addr f2[0], n1):
          return -1
    if s2 >= e:
      if s1 < cap.b:
        return -1
      break
  if s2 > ctx.subjectEnd:
    return -1
  s2

proc backrefEnd(ctx: MatchContext, capIdx: int, level: int, leveled: bool): int =
  ## End position if capture `capIdx` matches here, else -1. Pure predicate
  ## shared by the loop and the recursive fallback.
  let cap = resolveCapture(ctx, capIdx, level, leveled)
  if cap.a < 0:
    return -1 # unset capture
  if rfIgnoreCase in ctx.flags:
    return foldedBackrefEnd(ctx, cap, if leveled: ctx.subject.len else: ctx.subjectEnd)
  else:
    let capLen = cap.b - cap.a
    if ctx.pos + capLen > ctx.subjectEnd:
      return -1
    for i in 0 ..< capLen:
      if ctx.subject[cap.a + i] != ctx.subject[ctx.pos + i]:
        return -1
    return ctx.pos + capLen

proc leveledBackrefEnd(ctx: MatchContext, node: Node): int =
  ## [namedBackrefEnd] for a ``\k<name>`` written with a level.
  let level = node.namedBackrefLevel
  if level != 0:
    for i in ctx.regex[].nameRefsOf(node.backrefRefs):
      let e = backrefEnd(ctx, int(i) + 1, level, true)
      if e >= 0:
        return e
    return -1
  if not ctx.trackOpenOrder:
    # No ``\k<name+0>`` here reads a name two groups declare, so this one
    # reads one group, or none; its only span is the last.
    # ``markGroupReads`` asserts it at compile time: here the assert measured
    # 2% on ``(?<n>\w)\k<n+0>``.
    let first = ctx.regex[].nameRefFirst(node.backrefRefs)
    if first < 0:
      return -1
    return backrefEnd(ctx, int(first) + 1, 0, true)
  var last = -1
  var lastOpened = 0
  for i in ctx.regex[].nameRefsOf(node.backrefRefs):
    let capIdx = int(i) + 1 # captures are 1-indexed in boundaries
    if lastClosed(ctx.captures[capIdx]).a >= 0:
      let opened = ctx.captures[ctx.openedSlot(capIdx)].a
      # The reference marks every group of the name read, and each close of
      # a read group records its stamp; a set group without one would drop
      # out of the comparison unseen.
      assert opened > 0, "a set group with no open stamp"
      if opened > lastOpened:
        last = capIdx
        lastOpened = opened
  if last < 0:
    return -1
  backrefEnd(ctx, last, 0, true)

proc namedBackrefEnd(ctx: MatchContext, node: Node): int {.inline.} =
  ## End position if the ``\k<name>`` ``node`` matches here, else -1.  Pure
  ## predicate shared by the loop and the recursive fallback.  A name that
  ## several groups declare reads one of them, and a continuation that fails
  ## does not try another.  Which one, as Oniguruma 6.9.10 picks it:
  ##
  ## - Without a level (``BACKREF_MULTI``): the last-declared group that is
  ##   set and whose text matches here ([nameRefsBackward]).
  ## - With level 0, ``\k<name+0>`` (``BACKREF_WITH_LEVEL``): the closed span
  ##   opened last, whether its text matches or not.
  ##   ``backref_match_at_nested_level`` walks the stack down to the first
  ##   group start with a group end above it: the inner group when two nest,
  ##   and a group a look-around entered before one entered after it, though
  ##   it starts ahead of that one.  ``Regex.openedGroups`` keep each span's
  ##   stamp for this ([openedSlot]).
  ##
  ## Level 0 counts no calls, as no leveled read here does ([lastClosed]),
  ## where Oniguruma's walk keeps to the reference's own call level and
  ## enters a level for a called group even where it is written.  So a span a
  ## deeper ``\g`` call closed can be the one opened last:
  ## ``(?<r>(?<n>a)|b(?<n>b?)\g<r>\k<n+0>)`` on "bab" reads the "a" the call
  ## matched and matches 1..2; Oniguruma reads the empty ``n`` and matches
  ## 0..2.
  ##
  ## With any other level reni reads a group its own way ([resolveCapture]),
  ## not by that walk, so no order here would be Oniguruma's.  This one takes
  ## the first group in declaration order whose text matches.
  ##
  ## Inline for the common form, without a level, which the loop answers at
  ## every step; [leveledBackrefEnd] takes the rest.
  if node.namedBackrefLeveled:
    return leveledBackrefEnd(ctx, node)
  for i in ctx.regex[].nameRefsBackward(node.backrefRefs):
    let e = backrefEnd(ctx, int(i) + 1, node.namedBackrefLevel, false)
    if e >= 0:
      return e
  -1

proc matchBackref(ctx: MatchContext, e: int, cont: ContId): bool =
  ## Recursive fallback only; the loop answers backrefs itself.  Runs
  ## ``cont`` from ``e``, the end [backrefEnd] or [namedBackrefEnd] found,
  ## or fails when there is none.
  if e < 0:
    return false
  let savedPos = ctx.pos
  ctx.pos = e
  if runCont(ctx, cont):
    return true
  ctx.pos = savedPos
  false

proc clearOnOpen(
    ctx: MatchContext, capIdx: int, leavesUndo: static bool = true
): int32 {.inline.} =
  ## Oniguruma's ``MEM_START_PUSH``, for a group ``Regex.opensUnset`` names:
  ## until the group closes again it reads as unset, but to a reference with
  ## a level ([openSpan]).  The span it held comes back on backtracking,
  ## through the undo a close leaves too.  The loop's entries leave that
  ## undo here; [matchCapture], the recursive fallback, passes
  ## ``leavesUndo = false`` and puts the span back itself.
  ##
  ## Returns the group's [openStamp] for its frame, or 0 for a group nothing
  ## reads: nothing compares when it opened, so its close records no stamp.
  if ctx.regex[].opensUnset(capIdx):
    if ctx.captures[capIdx].a >= 0:
      when leavesUndo:
        ctx.pushChoice Choice(
          kind: chUndoCapture,
          ucCapIdx: int32(capIdx),
          ucIndex: int32(capIdx - 1),
          ucMyDepth: -1,
          ucSavedCap: ctx.captures[capIdx],
          ucSavedStackEntry: UnsetSpan,
          ucFlags: ctx.flags,
        )
      ctx.captures[capIdx] = openSpan(ctx.captures[capIdx])
      ctx.noteCapWrite(capIdx)
    result = ctx.openStamp()

proc matchCapture(ctx: MatchContext, index: int, body: Node, cont: ContId): bool =
  let capIdx = index + 1 # boundaries[0] = overall match
  let startPos = ctx.pos
  let savedFlags = ctx.flags
  # Capture recursion depth at entry time (before continuations modify it)
  let myDepth =
    if index < ctx.groupRecursionDepth.len:
      ctx.groupRecursionDepth[index]
    else:
      -1
  # The stamp and the clear a loop entry takes; the clear is undone here on
  # the way out.
  let held = ctx.captures[capIdx]
  let opened = ctx.clearOnOpen(capIdx, leavesUndo = false)
  let clears = ctx.captures[capIdx] != held
  let fid = pushFrame(
    ctx,
    Frame(
      kind: ckCapture,
      parent: cont,
      cCapIdx: int32(capIdx),
      cIndex: int32(index),
      cMyDepth: int32(myDepth),
      cOpened: opened,
      cStartPos: startPos,
      cSavedFlags: savedFlags,
    ),
  )
  let ok = matchWithCont(ctx, body, fid)
  ctx.framesLen = fid
  if not ok and clears:
    ctx.captures[capIdx] = held
  ok

proc runCapture(ctx: MatchContext, contId: ContId): bool =
  ## Continuation for ``matchCapture``: write the capture span, chain to
  ## the parent continuation, and on failure restore the previous span.
  ctx.checkCont contId
  let capIdx = int(ctx.frames[contId].cCapIdx)
  let index = int(ctx.frames[contId].cIndex)
  let myDepth = int(ctx.frames[contId].cMyDepth)
  let startPos = ctx.frames[contId].cStartPos
  let savedFlags = ctx.frames[contId].cSavedFlags
  let parent = ctx.frames[contId].parent
  let endPos = ctx.pos
  let savedCap = ctx.captures[capIdx]
  ctx.captures[capIdx] = span(startPos, endPos)
  ctx.noteCapWrite(capIdx)
  let opened = ctx.frames[contId].cOpened
  let recordsOpened = ctx.trackOpenOrder and opened != 0
  var savedOpened: Span
  if recordsOpened:
    savedOpened = ctx.recordOpened(capIdx, opened)
  var savedStackEntry = UnsetSpan
  let trackStacks = ctx.trackCaptureStacks and myDepth >= 0
  if trackStacks:
    if index >= ctx.captureStacks.len:
      ctx.captureStacks.setLen(index + 1)
    if myDepth >= ctx.captureStacks[index].len:
      ctx.captureStacks[index].setLen(myDepth + 1)
    savedStackEntry = ctx.captureStacks[index][myDepth]
    ctx.captureStacks[index][myDepth] = span(startPos, endPos)
    ctx.captureStacksDirty = true
  let modFlags = ctx.flags
  ctx.flags = savedFlags # restore flags at group boundary
  let ok = runCont(ctx, parent)
  if not ok:
    ctx.captures[capIdx] = savedCap
    ctx.flags = modFlags
    if trackStacks:
      ctx.captureStacks[index][myDepth] = savedStackEntry
    if recordsOpened:
      ctx.captures[ctx.openedSlot(capIdx)] = savedOpened
  ok

proc undoCloseRecords(ctx: MatchContext, top: int) {.noinline.} =
  ## The rare half of popping the ``chUndoCapture`` at ``top``: put back the
  ## history entry (``ucMyDepth >= 0``) or the [openedSlot] (``-2``) the
  ## close wrote beside the span.  Out of line, as inline it measured up to
  ## 0.7% dearer on items that write neither.
  let myDepth = int(ctx.choices[top].ucMyDepth)
  if myDepth >= 0:
    ctx.captureStacks[int(ctx.choices[top].ucIndex)][myDepth] =
      ctx.choices[top].ucSavedStackEntry
  else:
    ctx.captures[ctx.openedSlot(int(ctx.choices[top].ucCapIdx))] =
      ctx.choices[top].ucSavedStackEntry

proc endCheckFrame(targetPos: int): Frame {.inline.} =
  Frame(kind: ckEndCheckPos, parent: TrueCont, ecpTargetPos: targetPos)

proc boundsUsable(ctx: MatchContext, node: Node): bool {.inline.} =
  ## Whether ``node`` bounds were compiled under the current flags.  The
  ## matcher reaches a look-around under the ones written around it: a call
  ## takes its group's flags.  Grapheme mode changes no bound
  ## ([lengthBounds]).
  node.lookBoundsValid and node.lookBoundsFlags == ctx.flags

proc bodyBounds(ctx: MatchContext, node: Node): LenBounds {.inline.} =
  ## The bounds of look-behind ``node``'s body under the flags in force here.
  ## Look-behinds only: the fallback measures the body as one (``behind``).
  ## Not derived from ``lookKind`` in release builds, where that test moved
  ## the matcher's ``Ir`` on bench items that hold no look-behind (code
  ## layout, 2026-11-04).
  when not defined(release):
    assert node.lookKind in {lkBehind, lkNegBehind}
  if ctx.boundsUsable(node):
    node.lookBounds
  else:
    lengthBounds(node.lookBody, ctx.flags, behind = true)

proc altBounds(ctx: MatchContext, node: Node, i: int, alt: Node): LenBounds {.inline.} =
  ## [bodyBounds] for branch ``i`` (``alt``) of a look-behind's alternation.
  when not defined(release):
    assert node.lookKind in {lkBehind, lkNegBehind}
  if ctx.boundsUsable(node) and i < node.lookAlts.len:
    node.lookAlts[i].bounds
  else:
    lengthBounds(alt, ctx.flags, behind = true)

proc bodyWindow(ctx: MatchContext, node: Node): bool {.inline.} =
  ## Whether this look-behind body runs under a window; see
  ## [lookbehindBodyEndsAt].  Oniguruma asks one question here -- is the body
  ## fixed-length? -- and compiles the two cases differently
  ## (``compile_anchor_look_behind_node``): a fixed one steps back a known
  ## amount and runs against the real subject, anything else runs clipped to
  ## the position it has to end at.  A fixed-length body that backtracks must
  ## not get a window, so the test is not "may as well clip".  A body fixed
  ## in characters alone runs as [charsBackStart] says, before this is asked.
  ##
  ## ``(?~)`` is the absent function with an empty pattern.  It consumes
  ## nothing, yet does not count as fixed-length (see ``nkAbsent`` in
  ## [lengthBounds]), so a body holding one is clipped: ``(?<=(?~)\b)``
  ## never holds at 0, where ``(?<=\b)`` holds before a word character.
  ctx.bodyBounds(node).fixedLen < 0

proc altWindow(ctx: MatchContext, node: Node, i: int, alt: Node): bool {.inline.} =
  ## As [bodyWindow] for one alternative; each answers on its own.
  ctx.altBounds(node, i, alt).fixedLen < 0

proc charsBackStart(ctx: MatchContext, targetEnd, chars: int): int {.noinline.} =
  ## Where a look-behind body or branch that ``tuneLookBehinds`` marked
  ## (``lookUnclipped``, ``LookAlt.unclipped``) starts: ``chars`` characters
  ## before ``targetEnd``, or -1 when fewer lie before it.  It runs from
  ## there once, with no window, as Oniguruma runs a body of a fixed length
  ## in characters: it steps back that far (``STEP_BACK_START``) and matches
  ## against the subject.
  ##
  ## Each step is ``onigenc_step_back``'s, back over continuation bytes to
  ## the nearest byte that is not one ([leftAdjustCharHead]), not
  ## [prevCharStart], which also asks that the character found end where the
  ## step began.  On malformed bytes the two land apart: two characters back
  ## from the end of ``"\xC3\xE1\xBE"`` is 0 for Oniguruma and 1 for
  ## [prevCharStart], so only the first holds ``(..)(?<=\1)`` there.
  ##
  ## [lengthBounds] counts bytes, where a backreference or a call has no
  ## fixed width, so the scan would run a body holding one from every start
  ## under a window.  The window shows: a backreference reads past where it
  ## ends ([foldedBackrefEnd]), and either may match empty, as
  ## ``()(?<=\g<1>\b)a`` does on ``"a"``, where a window at 0 holds no word
  ## boundary.  So do the starts, once the window is gone: from one nearer
  ## than the body's length, a call runs on to the position and into the
  ## same look-behind again, without end, as ``(k(?<=\wbb|\g<1>\b[ak]))``
  ## does on ``"kk"``.  In any other body fixed in characters and not in
  ## bytes, the scan and the step back answer the same on well-formed text.
  ##
  ## Out of line: only a marked piece comes here, and the four look-behind
  ## paths that ask need not carry the loop.
  result = targetEnd
  for _ in 0 ..< chars:
    if result == 0:
      return -1
    result = leftAdjustCharHead(ctx.subject, result - 1)

proc bodyChars(ctx: MatchContext, node: Node): int {.inline.} =
  ## ``lookChars`` when the body is marked to run from [charsBackStart], else
  ## -1.  The mark is measured under the flags ``lookBounds`` records, so it
  ## counts only under those, as the bounds do.
  if node.lookUnclipped and ctx.boundsUsable(node):
    int(node.lookChars)
  else:
    -1

proc altChars(ctx: MatchContext, node: Node, i: int): int {.inline.} =
  ## As [bodyChars] for alternative ``i``.
  if ctx.boundsUsable(node) and i < node.lookAlts.len and node.lookAlts[i].unclipped:
    int(node.lookAlts[i].chars)
  else:
    -1

proc altTails(ctx: MatchContext, node: Node, alts: Node): bool {.inline.} =
  ## Whether the branches of look-behind ``node``'s alternation ``alts`` may
  ## be passed over by their ``LookAlt.tail`` ([tailMisses]): the tails were
  ## read under the flags ``lookBounds`` records, so they count only under
  ## those, as the bounds do.
  ctx.boundsUsable(node) and node.lookAlts.len == alts.alternatives.len

proc tailMisses(ctx: MatchContext, tail: string, targetEnd: int): bool {.inline.} =
  ## Whether the subject before ``targetEnd`` does not end with ``tail``, a
  ## look-behind branch's ``LookAlt.tail``: then no start matches the branch,
  ## which has to end at ``targetEnd`` with those bytes.  An empty ``tail``
  ## names nothing and never misses.
  let n = tail.len
  if n == 0:
    return false
  if targetEnd < n:
    return true
  let base = targetEnd - n
  for i in 0 ..< n:
    if ctx.subject[base + i] != tail[i]:
      return true
  false

proc fixedStart(ctx: MatchContext, targetEnd, fixedLen, chars: int): int {.inline.} =
  ## The one start of a look-behind body or branch of a fixed length:
  ## ``fixedLen`` bytes back, or failing that ``chars`` characters back
  ## ([charsBackStart]).  It runs from there with no window.
  if fixedLen >= 0:
    targetEnd - fixedLen
  else:
    ctx.charsBackStart(targetEnd, chars)

proc lookbehindBodyEndsAt(
    ctx: MatchContext, body: Node, startPos, targetEnd: int, window: bool
): bool =
  ## Whether ``body`` matches from ``startPos`` and ends exactly at ``targetEnd``.
  ## With ``window``, consumption is clipped to ``[0, targetEnd)`` while
  ## zero-width shapes still read the real subject -- apart from ``\b`` and
  ## ``\B`` at position 0 when ``targetEnd`` is 0: that window is an empty
  ## string, which has no word boundary ([matchWordBoundary]). Restores the
  ## window on exit.
  let savedLimit = ctx.lookLimit
  ctx.pos = startPos
  if window:
    ctx.enterLookaroundBody(targetEnd)
  let fid = pushFrame(ctx, endCheckFrame(targetEnd))
  result = matchDiscardedBody(ctx, body, fid)
  ctx.framesLen = fid
  ctx.lookLimit = savedLimit

proc lookbehindBodyMatches(
    ctx: MatchContext, body: Node, st, targetEnd: int, window, pure: bool
): bool =
  ## Whether ``body`` matches from ``st`` and ends exactly at ``targetEnd``.
  ## Restores ``ctx`` either way.
  ##
  ## ``pure`` is the look-behind's ``lookBodyPure``: the body writes no
  ## capture, no ``\K``, no flag and no absent range.  The nested machine
  ## trims every stack it grew before it returns, so the scalars are all such
  ## a body leaves to roll back, and the capture vector is not copied.
  if isLeafBody(body):
    return leafBodyEndsAt(ctx, body, st, targetEnd, window)
  if st < 0:
    return false
  if pure:
    let scalars = saveScalars(ctx)
    result = lookbehindBodyEndsAt(ctx, body, st, targetEnd, window)
    restoreScalars(ctx, scalars)
    return
  let stackSnap = saveStackLens(ctx)
  let saved = save(ctx)
  let matched = lookbehindBodyEndsAt(ctx, body, st, targetEnd, window)
  restore(ctx, saved)
  restoreStackLens(ctx, stackSnap)
  matched

proc oneCharLeaf(ctx: MatchContext, body: Node): bool =
  ## Whether leaf ``body`` ([isLeafBody]) matches one character and only one
  ## way, however many bytes the character takes.  Not a class whose
  ## multi-character folds apply, a literal with a multi-character fold,
  ## ``\X`` or ``\R`` (``"\r\n"`` is two).  A string never reaches a scan as
  ## one.
  case body.kind
  of nkCharClass:
    not classFoldsLive(ctx, body)
  of nkLiteral, nkEscapedLiteral:
    singleWayLeaf(body, ctx.flags)
  of nkCharType:
    body.charType notin {ctGraphemeCluster, ctNewlineSeq}
  else:
    false

proc leafScanHolds(
    ctx: MatchContext, body: Node, targetEnd, minPos: int, window: bool
): bool {.noinline.} =
  ## Whether leaf ``body`` matches ending at ``targetEnd`` from a start at or
  ## after ``minPos``: the shortest-first scan of a variable-length
  ## look-behind, for a body of one leaf.  A leaf consumes a character, so
  ## the scan opens one character back, not at ``targetEnd``.
  ##
  ## A leaf of one character ([oneCharLeaf]) read from ``st`` ends at
  ## ``st + encLen`` of the byte there, window or not, so a start whose lead
  ## byte declares another length is passed over without running the leaf,
  ## none lies more than [MaxCharByteLen] back, and the walk stops once no
  ## byte below declares the length.  On well-formed text that leaves the one
  ## start a character back; a start further back reaches ``targetEnd`` only
  ## over malformed bytes (``"\xC3-"`` read as one character), and is still
  ## tried, so every answer stays the full scan's.  Over the TextMate grammar
  ## corpus this took 1.1% off the instructions; the full scan ran 2.5 leaf
  ## tests a scan.
  ##
  ## Out of line, as the four scans' leaf branch: inline, the first-start
  ## step alone measured up to 0.9% more ``Ir`` on bench items with no
  ## look-behind, as gcc spent its inlining budget differently in
  ## ``runMachine``.
  if targetEnd == 0:
    return false
  var st = prevCharStart(ctx.subject.oa, targetEnd)
  if oneCharLeaf(ctx, body):
    let floor = max(minPos, targetEnd - MaxCharByteLen)
    while st >= floor:
      if st + encLen(ctx.subject[st].uint8) == targetEnd and
          leafBodyEndsAt(ctx, body, st, targetEnd, window):
        return true
      # Walk on only while some byte below declares the length to
      # ``targetEnd``: a byte read is cheaper than a step back.
      var p = st - 1
      while p >= floor and p + encLen(ctx.subject[p].uint8) != targetEnd:
        dec p
      if p < floor:
        return false
      st = prevCharStart(ctx.subject.oa, st)
    return false
  while st >= minPos:
    if leafBodyEndsAt(ctx, body, st, targetEnd, window):
      return true
    if st == 0:
      break
    st = prevCharStart(ctx.subject.oa, st)
  false

proc lookbehindVarHolds(ctx: MatchContext, node: Node, bodyLen: LenBounds): bool =
  ## Whether variable-length positive lookbehind matches ending at ``ctx.pos``.
  ## Scans shortest-first, commits to first match, takes no continuation.  A
  ## body fixed in characters has the one start [charsBackStart] gives.
  let targetEnd = ctx.pos
  let body {.cursor.} = node.lookBody
  let chars = ctx.bodyChars(node)
  var window = ctx.bodyWindow(node)
  let mbl = bodyLen.maxLen
  var minPos =
    if mbl >= 0:
      max(0, targetEnd - mbl)
    else:
      0
  var startTry = targetEnd
  if chars >= 0:
    startTry = ctx.charsBackStart(targetEnd, chars)
    if startTry < 0:
      return false
    minPos = startTry
    window = false
  elif isLeafBody(body):
    return leafScanHolds(ctx, body, targetEnd, minPos, window)
  let pure = node.lookBodyPure
  while startTry >= minPos:
    if pure:
      # A pure body keeps nothing, so a match needs no rollback entry either.
      if lookbehindBodyMatches(ctx, body, startTry, targetEnd, window, true):
        return true
    else:
      let stackSnap = saveStackLens(ctx)
      let saved = save(ctx)
      let bodyMatch = lookbehindBodyEndsAt(ctx, body, startTry, targetEnd, window)
      if bodyMatch:
        keepLookCaptures(ctx, node, saved)
        restoreStackLens(ctx, stackSnap)
        return true
      restore(ctx, saved)
      restoreStackLens(ctx, stackSnap)
    if startTry == 0:
      break
    startTry = prevCharStart(ctx.subject.oa, startTry)
  false

proc negLookbehindHolds(ctx: MatchContext, node: Node): bool =
  ## Whether negative lookbehind succeeds (body matches nowhere ending here).
  ## Takes no continuation; restores ``ctx`` either way.
  let targetEnd = ctx.pos
  let body = peelBareGroups(node.lookBody)
  if body != nil and body.kind == nkAlternation:
    # Try each alternative independently — if ANY matches, negative fails
    let tails = ctx.altTails(node, body)
    for i, alt in body.alternatives.view:
      if tails and ctx.tailMisses(node.lookAlts[i].tail, targetEnd):
        continue
      let altLen = ctx.altBounds(node, i, alt)
      let altFbl = altLen.fixedLen
      let chars = ctx.altChars(node, i)
      if altFbl >= 0 or chars >= 0:
        if lookbehindBodyMatches(
          ctx,
          alt,
          ctx.fixedStart(targetEnd, altFbl, chars),
          targetEnd,
          false,
          node.lookBodyPure,
        ):
          return false
      else:
        let window = ctx.altWindow(node, i, alt)
        let altMbl = altLen.maxLen
        let altMinPos =
          if altMbl >= 0:
            max(0, targetEnd - altMbl)
          else:
            0
        if isLeafBody(alt):
          if leafScanHolds(ctx, alt, targetEnd, altMinPos, window):
            return false
          continue
        var startTry = targetEnd
        while startTry >= altMinPos:
          if lookbehindBodyMatches(
            ctx, alt, startTry, targetEnd, window, node.lookBodyPure
          ):
            return false
          if startTry == 0:
            break
          startTry = prevCharStart(ctx.subject.oa, startTry)
    return true
  let bodyLen = ctx.bodyBounds(node)
  let chars = ctx.bodyChars(node)
  if bodyLen.fixedLen >= 0 or chars >= 0:
    # One starting position ([fixedStart]), so one attempt decides it.
    return not lookbehindBodyMatches(
      ctx,
      body,
      ctx.fixedStart(targetEnd, bodyLen.fixedLen, chars),
      targetEnd,
      false,
      node.lookBodyPure,
    )
  # Variable-length (non-alternation): scan from right to left
  let negMbl = bodyLen.maxLen
  let negMinPos =
    if negMbl >= 0:
      max(0, targetEnd - negMbl)
    else:
      0
  let window = ctx.bodyWindow(node)
  if isLeafBody(body):
    return not leafScanHolds(ctx, body, targetEnd, negMinPos, window)
  var startTry = targetEnd
  while startTry >= negMinPos:
    if lookbehindBodyMatches(ctx, body, startTry, targetEnd, window, node.lookBodyPure):
      return false
    if startTry == 0:
      break
    startTry = prevCharStart(ctx.subject.oa, startTry)
  true

proc lookbehindAltNext(ctx: MatchContext, top: int): bool =
  ## Try the branches of a divided look-behind ([lookDivided]) from `lbaNext`
  ## on, each as a look-behind of its own: a fixed-length one at its single
  ## start, any other shortest-first, and either one committing to its first
  ## match.  A match keeps the entry, so the next branch is tried once the
  ## continuation fails; exhaustion restores the entry state and pops it.
  let node {.cursor.} = ctx.nodeAt(ctx.choices[top].lbaNode)
  let targetEnd = ctx.choices[top].lbaTarget
  let alts = peelBareGroups(node.lookBody)
  var k = int(ctx.choices[top].lbaNext)
  if k > 0 and k < alts.alternatives.len:
    # Re-entered for the next alternative.  The one before it kept its
    # captures on this entry's snapshot, and nothing else undoes them, so roll
    # back before another alternative writes over them.  With no alternative
    # left the exhaustion tail below does the same, so skip it here.
    rewind(ctx, ctx.choices[top].lbaSaved)
    restoreStackLens(ctx, @(ctx.stackLensSaves[int(ctx.choices[top].lbaLensOff)]))
  let tails = ctx.altTails(node, alts)
  while k < alts.alternatives.len:
    if tails and ctx.tailMisses(node.lookAlts[k].tail, targetEnd):
      inc k
      continue
    let alt {.cursor.} = alts.alternatives[k]
    let altLen = ctx.altBounds(node, k, alt)
    let altFbl = altLen.fixedLen
    let chars = ctx.altChars(node, k)
    # A branch of a fixed length has one start ([fixedStart]); any other is
    # scanned from the shortest start back.
    let one = altFbl >= 0 or chars >= 0
    let altMinPos =
      if one:
        ctx.fixedStart(targetEnd, altFbl, chars)
      elif altLen.maxLen >= 0:
        max(0, targetEnd - altLen.maxLen)
      else:
        0
    let window = not one and ctx.altWindow(node, k, alt)
    if not one and isLeafBody(alt):
      if leafScanHolds(ctx, alt, targetEnd, altMinPos, window):
        ctx.choices[top].lbaNext = int32(k + 1)
        return true
      inc k
      continue
    # A leaf branch is pure whatever its siblings write.
    let pure = node.lookBodyPure or isLeafBody(alt)
    var startTry = if one: altMinPos else: targetEnd
    while startTry >= max(altMinPos, 0):
      if pure:
        # Nothing written for the entry snapshot to undo.
        if lookbehindBodyMatches(ctx, alt, startTry, targetEnd, window, true):
          ctx.choices[top].lbaNext = int32(k + 1)
          return true
      else:
        let stackSnap = saveStackLens(ctx)
        let saved = save(ctx)
        let bodyMatch = lookbehindBodyEndsAt(ctx, alt, startTry, targetEnd, window)
        if bodyMatch:
          # Keep captures (and ``\K``); retry replays the entry snapshot.
          restoreScalarsKeepingStart(ctx, saved.scalars)
          restoreStackLens(ctx, stackSnap)
          drop(ctx, saved)
          ctx.choices[top].lbaNext = int32(k + 1)
          return true
        restore(ctx, saved)
        restoreStackLens(ctx, stackSnap)
      if startTry == 0:
        break
      startTry = prevCharStart(ctx.subject.oa, startTry)
    inc k
  # Exhausted: restore entry state and release slots.
  rewind(ctx, ctx.choices[top].lbaSaved)
  restoreStackLens(ctx, @(ctx.stackLensSaves[int(ctx.choices[top].lbaLensOff)]))
  releaseTo(ctx, ctx.choices[top].lbaSaved.capOff)
  ctx.stackLensSaves.setLen(int(ctx.choices[top].lbaLensOff))
  ctx.choicesLen = top
  false

proc absentBodyMatches(ctx: MatchContext, absentBody: Node): bool {.inline.} =
  ## Whether the absent pattern matches at ``ctx.pos`` by a path that may
  ## narrow. An empty match counts; a path through an absent operator of its
  ## own does not (see ``absentScan``).
  inc ctx.absentScan
  result = matchWithCont(ctx, absentBody, TrueCont)
  dec ctx.absentScan

proc absentFuncEnd(
    ctx: MatchContext, absentBody: Node, startPos: int, clean: var bool
): int {.noinline.} =
  ## Longest end for ``(?~absent)`` entered at ``startPos``: the first place
  ## the absent pattern matches, else where the scan stops.  Oniguruma runs
  ## the function as ``(?:(?!absent)\O)*`` (``make_absent_engine``), and
  ## ``\O`` steps the lead byte's *declared* length, so the ends it can stop
  ## at are that chain, and a sequence truncated by the subject end leaves no
  ## end inside it, nor past it.  ``clean`` is set when every chain step is a
  ## whole sequence the backward walk of [absentFuncPrevEnd] finds again.
  clean = true
  var checkPos = startPos
  while checkPos < ctx.subjectEnd:
    let saved = save(ctx)
    ctx.pos = checkPos
    let bodyMatch = ctx.absentBodyMatches(absentBody)
    restore(ctx, saved)
    if bodyMatch:
      return checkPos
    let b = ctx.subject[checkPos].uint8
    let next = checkPos + encLen(b)
    if next > ctx.subjectEnd:
      return checkPos
    if clean:
      if checkPos > startPos and (b and 0xC0'u8) == 0x80'u8:
        clean = false
      else:
        for q in checkPos + 1 ..< next:
          if (ctx.subject[q].uint8 and 0xC0'u8) != 0x80'u8:
            clean = false
    checkPos = next
  ctx.subjectEnd

proc absentFuncPrevEnd(
    ctx: MatchContext, startPos, tried: int, clean: bool
): int {.noinline.} =
  ## The chain end of [absentFuncEnd] just before ``tried``, or ``-1`` when
  ## ``tried`` is ``startPos``.  On a ``clean`` chain that is the nearest
  ## lead byte back; otherwise the chain is walked again from ``startPos``,
  ## which only malformed subjects pay for.  The loop's ``chAbsentFunc``
  ## retry spells this out: a returning call there cost the bench +0.29% Ir
  ## with no absent pattern in it, ``{.inline.}`` or not.
  if tried <= startPos:
    return -1
  if clean:
    result = tried - 1
    while result > startPos and (ctx.subject[result].uint8 and 0xC0'u8) == 0x80'u8:
      dec result
  else:
    result = startPos
    while true:
      let next = result + encLen(ctx.subject[result].uint8)
      if next >= tried:
        break
      result = next

static:
  # [absentLoopStep] rests on this: no character folds both like a
  # multi-character fold's source and like its expansion's first character,
  # so a literal's plain way and its fold way never both fit at one place.
  for f in MultiCharFolds:
    doAssert simpleFold(Rune(f.source)) != simpleFold(Rune(f.expansion[0])),
      "a fold source folds like its expansion's first character"

proc absentLoopStep(ctx: MatchContext, leaf: Node, oneWay: bool): int =
  ## End of the repetition of ``leaf`` from ``ctx.pos``, or -1 where it
  ## refuses the character.  ``oneWay`` carries [isSingleWayLeaf]'s answer.
  ## A literal with a multi-character fold steps by the way that fits:
  ## ``(?i)ﬁ`` takes ``ﬁ`` or ``fi``, never both at one place, so its
  ## repetitions still start at one place each.  A class has its plain way
  ## alone here, since the parser leaves one holding a fold source out of the
  ## loop, and a type or a string always has one way.
  if oneWay:
    return leadLeafEnd(ctx, leaf)
  when not defined(release):
    doAssert leaf.kind in {nkLiteral, nkEscapedLiteral, nkCharClass},
      "a loop leaf with a second way that is no literal or class"
  result = -1
  var ways = leafWays(ctx, leaf)
  while ways != 0:
    let v = countTrailingZeroBits(ways)
    ways = ways and (ways - 1)
    let e = leafVariantAdvance(ctx, leaf, v)
    if e >= 0:
      when not defined(release):
        doAssert result < 0 or e == result, "two ways of a loop leaf end apart"
      result = e

proc findAbsentPos(
    ctx: MatchContext,
    absentBody: Node,
    fromPos: int,
    loopLeaf: Node = nil,
    loopHi: int32 = -1,
): int =
  ## First pos at/after `fromPos` where `absentBody` matches, else
  ## `absentEnd`. Closed sub-matches only; restores `pos`. Measured against
  ## ``absentEnd``: a look-behind window must not narrow an absent range.
  ##
  ## Every character is a start, unless ``loopLeaf`` repeats in the loop
  ## around the pattern (``absentLoopsOnExpr``): Oniguruma then tries the
  ## pattern where each repetition starts and nowhere else, at no more than
  ## ``loopHi`` starts (-1 for no bound) and none past the first character
  ## the leaf refuses.  Past those E cannot reach, so the scan stops there.
  result = ctx.absentEnd
  let entryPos = ctx.pos
  let savedLimit = ctx.lookLimit
  let oneWay = loopLeaf != nil and isSingleWayLeaf(ctx, loopLeaf)
  var startsLeft =
    if loopLeaf == nil:
      -1
    else:
      int(loopHi)
  var checkPos = fromPos
  while checkPos < ctx.absentEnd and startsLeft != 0:
    let saved = save(ctx)
    ctx.pos = checkPos
    if ctx.absentBodyMatches(absentBody):
      result = checkPos
      restore(ctx, saved)
      break
    restore(ctx, saved)
    if loopLeaf != nil:
      # Step as E does, but measured against ``absentEnd`` as above.
      ctx.pos = checkPos
      ctx.lookLimit = NoLookLimit
      let next = absentLoopStep(ctx, loopLeaf, oneWay)
      ctx.lookLimit = savedLimit
      if next <= checkPos:
        break
      checkPos = next
      if startsLeft > 0:
        dec startsLeft
    else:
      var r: Rune
      nextCharAt(ctx.subject.oa, checkPos, r)
  ctx.pos = entryPos

proc findExprAbsentPos(ctx: MatchContext, node: Node, fromPos: int): int =
  ## [findAbsentPos] for ``(?~|X|E)`` entered at ``fromPos``.  When E is the
  ## loop around X (``absentLoopsOnExpr``), X runs only where E's
  ## repetitions start, and never under ``{0}``; any other E has no
  ## ``absentLoopLeaf``, and X runs at every character.
  findAbsentPos(ctx, node.absentBody, fromPos, node.absentLoopLeaf, node.absentLoopHi)

proc matchAbsent(ctx: MatchContext, node: Node, cont: ContId): bool =
  ## Recursive fallback only; the loop answers absent shapes itself.
  if ctx.absentSuppressed:
    return false
  case node.absentKind
  of abClear:
    # (?~|) - always matches empty, widens ``absentEnd`` to the subject end
    let savedEnd = ctx.absentEnd
    ctx.absentEnd = ctx.subject.len
    let ok = runCont(ctx, cont)
    if not ok:
      ctx.absentEnd = savedEnd
    return ok
  of abFunction:
    if node.isEmptyAbsentFunc:
      # (?~), (?~a*) - match empty and nothing else ([isEmptyAbsentFunc]).
      return runCont(ctx, cont)
    # (?~pattern) - match longest text not containing pattern (see
    # ``absentBodyMatches`` for what counts as containing).
    let startPos = ctx.pos
    var clean: bool
    var tryPos = absentFuncEnd(ctx, node.absentBody, startPos, clean)
    while tryPos >= 0:
      ctx.pos = tryPos
      if runCont(ctx, cont):
        return true
      tryPos = absentFuncPrevEnd(ctx, startPos, tryPos, clean)
    ctx.pos = startPos
    false
  of abExpression:
    # (?~|absent|expr) - match expr, limiting range to exclude absent
    let startPos = ctx.pos
    let absentPos = findExprAbsentPos(ctx, node, startPos)
    # Limit matching range to [startPos, absentPos)
    let savedEnd = ctx.absentEnd
    ctx.pos = startPos
    ctx.absentEnd = absentPos
    let fid = pushFrame(
      ctx,
      Frame(
        kind: ckRestoreAbsentEnd,
        parent: cont,
        reSavedEnd: savedEnd,
        reAbsentPos: absentPos,
      ),
    )
    let ok = matchWithCont(ctx, node.absentExpr, fid)
    ctx.framesLen = fid
    ctx.absentEnd = savedEnd
    return ok
  of abRange:
    # (?~|absent) - range marker: zero-width, narrows ``absentEnd``
    let absentBody {.cursor.} = node.absentBody
    var absentPos = ctx.absentEnd
    block findAbsent:
      var checkPos = ctx.pos
      while checkPos < ctx.absentEnd:
        let saved = save(ctx)
        ctx.pos = checkPos
        if ctx.absentBodyMatches(absentBody):
          absentPos = checkPos
          restore(ctx, saved)
          break findAbsent
        restore(ctx, saved)
        if checkPos >= ctx.absentEnd:
          break
        var r: Rune
        nextCharAt(ctx.subject.oa, checkPos, r)
    let savedEnd = ctx.absentEnd
    ctx.absentEnd = absentPos
    let ok = runCont(ctx, cont)
    if not ok:
      ctx.absentEnd = savedEnd # restore only on failure
    return ok

proc condHolds(ctx: MatchContext, node: Node): bool =
  ## Whether the conditional holds here. Closed sub-matches only.
  case node.condKind
  of ckBackref:
    let capIdx = node.condRefIndex # 1-indexed capture
    if capIdx >= 0 and capIdx < ctx.groupSlots:
      return ctx.captures[capIdx].a >= 0
    return false
  of ckNamedRef:
    # Holds if any group of that name captured; the name resolved to them
    # at compile time (see ``resolveNameRefs``).
    for i in ctx.regex[].nameRefsOf(node.condRefs):
      let capIdx = int(i) + 1
      if capIdx < ctx.groupSlots and ctx.captures[capIdx].a >= 0:
        return true
    return false
  of ckAlwaysFalse:
    return false
  of ckAlwaysTrue:
    return true
  of ckRegexCond:
    # Match the condition regex at current position (consuming)
    if node.condBody != nil:
      if node.condBody.kind == nkLookaround and node.condBody.lookKind == lkNegAhead:
        # For negative lookaround conditions, evaluate the body directly.
        # When the body matches (negative lookaround fails -> condition
        # false), still preserve captures from the body match.
        let stackSnap = saveStackLens(ctx)
        let saved = save(ctx)
        ctx.enterLookaroundBody(NoLookLimit) # as ``lkNegAhead`` proper
        let bodyMatch = matchDiscardedBody(ctx, node.condBody.lookBody, TrueCont)
        if bodyMatch:
          result = false # negative lookaround failed, preserve captures
          # Captures only: the assertion did not hold, so a ``\K`` its body
          # ran over keeps nothing, the way ``lkNegAhead`` proper restores.
          keepLookCaptures(ctx, node.condBody, saved, keepKeptStart = false)
        else:
          result = true # negative lookaround succeeded
          restore(ctx, saved)
        restoreStackLens(ctx, stackSnap)
      else:
        # Only the failure path trims the capture stacks: a consuming
        # condition that holds is part of the match proper, so the levels it
        # pushed stay readable through ``\k<n+1>``.  The zero-width shapes
        # above restore unconditionally, since nothing of theirs survives.
        let stackSnap = saveStackLens(ctx)
        let saved = save(ctx)
        if matchDiscardedBody(ctx, node.condBody, TrueCont):
          # Matched: ``pos`` stays advanced past the condition and what the
          # body captured is kept, so those captures need a rollback of their
          # own, as a lookaround's do.
          result = true
          if node.condBodyPure:
            # Nothing written, so the snapshot only gives its slot back.
            drop(ctx, saved)
          else:
            keepCaptures(ctx, saved)
        else:
          result = false
          restore(ctx, saved)
          restoreStackLens(ctx, stackSnap)

proc matchNodeRecursive(ctx: MatchContext, node: Node, cont: ContId): bool =
  ## Recursive fallback only; the loop answers every node itself. Each arm
  ## takes the real continuation, so it holds a native frame until the match
  ## resolves. Guarded in ``runMachine``, the single native re-entry point.
  inc ctx.steps
  if ctx.steps > ctx.stepLimit:
    raise newException(RegexLimitError, "match step limit exceeded")
  case node.kind
  of nkBackreference:
    # Loop answers these itself.
    matchBackref(
      ctx,
      backrefEnd(ctx, node.backrefIndex, node.backrefLevel, node.backrefLeveled),
      cont,
    )
  of nkNamedBackref:
    # Loop answers these itself.
    matchBackref(ctx, namedBackrefEnd(ctx, node), cont)
  of nkSubexpCall:
    # Loop answers these itself.
    var body: Node = nil
    var captureIdx = -1 # 0-based index for matchCapture
    if node.callIndex == 0:
      # \g<0> = entire pattern recursion
      body = ctx.regex[].ast
    elif node.callIndex > 0:
      let idx = node.callIndex - 1 # 0-based in groupBodies
      if idx < ctx.regex[].groupBodies.len:
        body = ctx.regex[].groupBodies[idx]
      captureIdx = idx
    elif node.callName.len > 0:
      let i = int(ctx.regex[].nameRefFirst(node.callRefs))
      if i >= 0:
        if i < ctx.regex[].groupBodies.len:
          body = ctx.regex[].groupBodies[i]
        captureIdx = i
    if body == nil:
      return false
    inc ctx.recursionDepth
    if ctx.recursionDepth > ctx.maxRecursionDepth:
      dec ctx.recursionDepth
      return false # too deep recursion — treat as no match
    # Increment per-group recursion depth for recursion-level backrefs
    if captureIdx >= 0:
      if captureIdx >= ctx.groupRecursionDepth.len:
        ctx.groupRecursionDepth.setLen(captureIdx + 1)
      inc ctx.groupRecursionDepth[captureIdx]
      ctx.groupDepthDirty = true
    # Apply the flags that were active when the group was defined
    let savedFlags = ctx.flags
    if captureIdx >= 0 and captureIdx < ctx.regex[].groupFlags.len:
      ctx.flags = ctx.regex[].groupFlags[captureIdx]
    var ok: bool
    if captureIdx >= 0 and captureIdx + 1 < ctx.groupSlots:
      ok = matchCapture(ctx, captureIdx, body, cont)
    else:
      ok = matchWithCont(ctx, body, cont)
    if not ok:
      ctx.flags = savedFlags
    # Decrement per-group recursion depth
    if captureIdx >= 0 and captureIdx < ctx.groupRecursionDepth.len:
      dec ctx.groupRecursionDepth[captureIdx]
    dec ctx.recursionDepth
    ok
  of nkConditional:
    # Loop answers these itself.
    let condMet = condHolds(ctx, node)
    if condMet:
      matchWithCont(ctx, node.condYes, cont)
    elif node.condNo != nil:
      matchWithCont(ctx, node.condNo, cont)
    elif node.condKind in {ckBackref, ckNamedRef} and (
      node.condYes == nil or
      (node.condYes.kind == nkConcat and node.condYes.children.len == 0)
    ):
      # Oniguruma: false backref cond with empty yes-branch fails.
      false
    else:
      # Other false conds without else-branch are skipped.
      runCont(ctx, cont)
  of nkAbsent:
    matchAbsent(ctx, node, cont)
  of nkCalloutMax, nkCalloutCount, nkCalloutCmp:
    # Fallback only: the loop answers these itself (see the `mMatch` arms),
    # so this proc no longer receives them from `runMachine`. Kept so a
    # direct caller still gets the old recursive semantics instead of the
    # `raiseAssert` below.
    case node.kind
    of nkCalloutMax:
      let tag = node.maxTag
      let cur = ctx.calloutCounters.getOrDefault(tag, 0)
      if cur >= node.maxCount:
        return false
      ctx.calloutCounters[tag] = cur + 1
      ctx.calloutsDirty = true
      let ok = runCont(ctx, cont)
      if not ok:
        ctx.calloutCounters[tag] = cur # backtrack
      ok
    of nkCalloutCount:
      let tag = node.countTag
      let cur = ctx.calloutCounters.getOrDefault(tag, 0)
      ctx.calloutCounters[tag] = cur + 1
      ctx.calloutsDirty = true
      let ok = runCont(ctx, cont)
      if not ok:
        ctx.calloutCounters[tag] = cur # backtrack
      ok
    else:
      let left = ctx.calloutCounters.getOrDefault(node.cmpLeft, 0)
      let right = ctx.calloutCounters.getOrDefault(node.cmpRight, 0)
      let cmpResult =
        case node.cmpOp
        of "<":
          left < right
        of ">":
          left > right
        of "==":
          left == right
        of "!=":
          left != right
        of "<=":
          left <= right
        of ">=":
          left >= right
        else:
          false
      if cmpResult:
        return runCont(ctx, cont)
      false
  else:
    raiseAssert "runMachine drives this node kind itself: " & $node.kind

proc soleRunAnswer(ctx: MatchContext, node: Node): bool {.noinline, gcsafe.}
proc concatAnswer(ctx: MatchContext, node: Node): bool {.noinline, gcsafe.}
proc concatAnswerWrapped(ctx: MatchContext, node: Node): bool {.noinline, gcsafe.}

proc matchNode(ctx: MatchContext, node: Node): bool {.inline.} =
  # A whole pattern that is one greedy repeat of a single-way leaf is answered
  # without the machine, and so is a sequence ``markConcatAnswer`` marked
  # ([concatAnswer]).  Here and not in
  # ``matchWithCont``; see [soleRunAnswer] for what the arm cost there.
  if node.kind == nkQuantifier and node.quantKind == qkGreedy and
      ctx.isSingleWayLeaf(node.quantBody):
    return soleRunAnswer(ctx, node)
  if node.kind == nkConcat and node.concatAnswer:
    if node.concatWrapped:
      return concatAnswerWrapped(ctx, node)
    return concatAnswer(ctx, node)
  matchWithCont(ctx, node, TrueCont)

proc writeFoundCopy(
  m: var Match, captures: seq[Span], n, startChar: int
) {.inline, gcsafe.}

proc runCont(ctx: MatchContext, cont: ContId): bool =
  ## Walk the continuation chain starting at ``cont``: each ``Frame``
  ## holds one step of post-match work plus a ``parent`` link.
  ## ``TrueCont`` (-1) means "no further work, succeed".
  if cont < 0:
    return true
  ctx.checkCont cont
  case ctx.frames[cont].kind
  of ckSeqContinue:
    let parentNode {.cursor.} = ctx.nodeAt(ctx.frames[cont].sNode)
    let idx = int(ctx.frames[cont].sIdx)
    let parent = ctx.frames[cont].parent
    matchSeqCont(ctx, parentNode, idx, parent)
  of ckCapture:
    # Two frames: ``runCapture`` plus its inner ``runCont``; exact count.
    inc ctx.chainDepth, 2
    checkNativeDepth(ctx)
    let capOk = runCapture(ctx, cont)
    dec ctx.chainDepth, 2
    capOk
  of ckGroup:
    let savedFlags = ctx.frames[cont].grpSavedFlags
    let parent = ctx.frames[cont].parent
    let modFlags = ctx.flags
    ctx.flags = savedFlags
    inc ctx.chainDepth
    checkNativeDepth(ctx)
    let ok = runCont(ctx, parent)
    dec ctx.chainDepth
    if not ok:
      ctx.flags = modFlags
    ok
  of ckFlagGroup:
    let savedFlags = ctx.frames[cont].fgSavedFlags
    let savedGM = ctx.frames[cont].fgSavedGM
    let parent = ctx.frames[cont].parent
    let modFlags = ctx.flags
    let modGM = ctx.graphemeMode
    ctx.flags = savedFlags
    ctx.graphemeMode = savedGM
    inc ctx.chainDepth
    checkNativeDepth(ctx)
    let ok = runCont(ctx, parent)
    dec ctx.chainDepth
    if not ok:
      ctx.flags = modFlags
      ctx.graphemeMode = modGM
    ok
  of ckQuantGreedyMore, ckQuantLazyMore, ckCallReturn:
    # Repetitions and the way out of a call leave choices behind, which belong
    # to the loop; hand the chain back instead of recursing.
    runContFromMachine(ctx, cont)
  of ckRestoreAbsentEnd:
    let savedEnd = ctx.frames[cont].reSavedEnd
    let absentPos = ctx.frames[cont].reAbsentPos
    let parent = ctx.frames[cont].parent
    ctx.absentEnd = savedEnd
    inc ctx.chainDepth
    checkNativeDepth(ctx)
    let ok = runCont(ctx, parent)
    dec ctx.chainDepth
    if not ok:
      ctx.absentEnd = absentPos
    ok
  of ckEndCheckPos:
    ctx.pos == ctx.frames[cont].ecpTargetPos
  of ckFindLongestRec:
    let sp = ctx.frames[cont].flStartPos
    let mLen = ctx.pos - sp
    if mLen > ctx.flBestLen:
      ctx.flBestLen = mLen
      writeFoundCopy(ctx.flBestMatch, ctx.captures, ctx.groupSlots, sp)
      ctx.flBestMatch.boundaries[0] = span(sp, ctx.pos)
      if ctx.keepStart != sp:
        ctx.flBestMatch.boundaries[0].a = min(ctx.keepStart, ctx.pos)
    false # force backtracking for more alternatives

type MachineMode = enum
  ## What the matcher loop does on its next turn.
  mMatch ## match ``node`` against the subject, then run ``cont``
  mSeq ## resume an ``nkConcat`` at ``seqIdx``
  mCont ## run the continuation chain from ``cont``
  mFail ## backtrack into the most recent choice

template storedCount(count: int): int32 =
  ## ``count`` as ``lsCount`` holds it.  A bounded repeat's count never passes
  ## its ``int32`` bound; an unbounded one's may, over a subject past 2 GiB,
  ## but is compared with nothing, so it stops at the top instead of raising.
  int32(min(count, int(int32.high)))

proc lazyScanResume(ctx: MatchContext, top: int): bool {.noinline.} =
  ## Resume the scan at ``ctx.choices[top]`` with one more rep, then scan on.
  ## Out of line to keep ``runMachine``'s switch small enough for ``pushChoice``
  ## to stay inlined.
  restoreScalars(ctx, ctx.choices[top].lsScalars)
  ctx.framesLen = ctx.choices[top].lsFramesLen
  ctx.pos = ctx.choices[top].lsPos
  let body {.cursor.} = ctx.nodeAt(ctx.choices[top].lsBody)
  let nextLeaf {.cursor.} = ctx.nodeAt(ctx.choices[top].lsNext)
  let maxRep = ctx.choices[top].lsMaxRep
  var count = int(ctx.choices[top].lsCount)
  if maxRep < 0 or count < maxRep:
    let before = ctx.pos
    if leafAnswer(ctx, body) and ctx.pos != before:
      inc count
      if lazyScanAdvance(ctx, body, nextLeaf, count, int(maxRep)):
        ctx.choices[top].lsCount = storedCount(count)
        ctx.choices[top].lsPos = ctx.pos
        return true
    else:
      ctx.pos = before
  restoreScalars(ctx, ctx.choices[top].lsScalars)
  false

proc retreatToFollowSet(ctx: MatchContext, top: int, back, minRep: int32): int32 =
  ## [retreatToFollowByte] for an ``srFollow`` naming a [FollowSet]: the
  ## byte at the position handed must be in it.  A pattern holding no such
  ## set (one the follow was not derived for) skips nothing.
  let fs = followSetAt(ctx.regex, ctx.choices[top].srFollow)
  if fs == nil:
    return back
  let runCount = ctx.choices[top].srRunCount
  let posOff = int(ctx.choices[top].srPosOff)
  let start = ctx.pos
  result = back
  while result > runCount and result >= minRep:
    let p = ctx.repPositions[posOff + int(result - runCount) - 1]
    if uint8(ctx.subject[p]) in fs.bytes:
      return
    dec result
  if result >= minRep:
    let q = rfindAnyByte(
      ctx.subject.data, start + int(minRep), start + int(result) + 1, fs.bytes, fs.scan
    )
    result = (if q < 0: minRep - 1 else: int32(q - start))

proc retreatToFollowByte(
    ctx: MatchContext, top: int, back, minRep: int32
): int32 {.noinline.} =
  ## Last give-back at or below ``back`` the ``chSimpleRepeat`` continuation
  ## can use.  It requires ``srFollow`` at the position it is handed, so every
  ## other position fails at its first leaf and is skipped rather than
  ## dispatched.  ``ctx.pos`` is the repeat's start, which ``restoreScalars``
  ## has just put back.  An ``srFollow`` from ``FollowSetBase`` up names a
  ## byte set instead ([retreatToFollowSet]).
  ##
  ## The caller passes ``back = count - 1``, so every position read below ends
  ## a repetition the repeat already took and is inside the subject; the
  ## position past the run, where the continuation would have nothing to
  ## consume, is never a candidate.
  ##
  ## Out of line for the same reason [lazyScanResume] is: only an annotated
  ## repeat calls it, and the arm stays the size the other items pay for.
  if ctx.choices[top].srFollow >= FollowSetBase:
    return retreatToFollowSet(ctx, top, back, minRep)
  let want = char(ctx.choices[top].srFollow)
  let runCount = ctx.choices[top].srRunCount
  let posOff = int(ctx.choices[top].srPosOff)
  let start = ctx.pos
  result = back
  # The tail stores one position per repetition; a position past the run may
  # be multibyte, and a multibyte lead never equals an ASCII ``want``.
  while result > runCount and result >= minRep:
    if ctx.subject[ctx.repPositions[posOff + int(result - runCount) - 1]] == want:
      return
    dec result
  # The run is contiguous bytes, so this is a backward scan over one stretch.
  if result >= minRep:
    let q =
      rfindByte(ctx.subject.data, start + int(minRep), start + int(result) + 1, want)
    result = (if q < 0: minRep - 1 else: int32(q - start))

proc ensureRepCap(ctx: MatchContext, n: int) {.inline.} =
  ## Room for ``n`` entries in ``repPositions``.
  if n > ctx.repPositions.len:
    ctx.repPositions.setLen(max(16, max(n, ctx.repPositions.len * 2)))
  if n > ctx.repPeak:
    ctx.repPeak = n

proc seqRunLoad(ctx: MatchContext, node: Node): int {.inline.} =
  ## ``node``'s elements and accept sets, in the context's one slot.  The
  ## capture comes back through [seqRunShape]: any other lookup here moved
  ## the code gcc makes for ``seqRunAdvance``'s loop, +1.2% to +3.5%
  ## instructions on ``(?:\w+\s+){3,}``.
  if ctx.seqCacheNode != node.id:
    ctx.seqCacheK = int32(seqRunShape(node, ctx.seqCacheElems, ctx.seqCacheCap))
    # A shape of none would spin: ``j == k`` advances nothing.
    doAssert ctx.seqCacheK >= 2, "quantSeqOk on a body of fewer than two leaf runs"
    ctx.seqCacheUnion = {}
    for j in 0 ..< int(ctx.seqCacheK):
      ctx.seqCacheAccept[j] = ctx.gateAt(ctx.seqCacheElems[j].leaf).accept
      ctx.seqCacheUnion = ctx.seqCacheUnion + ctx.seqCacheAccept[j]
    ctx.seqCacheNode = node.id
  int(ctx.seqCacheK)

proc seqRunCaptureRefused(ctx: MatchContext): bool {.noinline.} =
  ## Whether the group ``ctx.seqCacheCap`` names asks for more than its span:
  ## a clear on entry ([clearOnOpen]) or a close record (history, open
  ## order).  The general path then runs the repeat.  The close record is
  ## needed: without it ``(\w+\s+){2}\k<1+1>`` on "aa bb bb " finds no match
  ## and ``(?<n>x)?(?<n>\w+\s+){2}\k<n+0>`` meets a set group with no open
  ## stamp.  For the clear on entry no row was found where lifting it
  ## changes an answer.
  ctx.trackCloses or ctx.regex[].opensUnset(int(ctx.seqCacheCap))

proc seqRunWriteCapture(ctx: MatchContext, start, posOff, iters: int) {.noinline.} =
  ## Write group ``ctx.seqCacheCap`` as a ``chSeqRun`` state of ``iters``
  ## iterations from ``start`` leaves it: the last iteration, from the end
  ## of the one before.  Each write of a span leaves an undo; the write for
  ## no iterations leaves none (see below).
  let capIdx = int(ctx.seqCacheCap)
  if iters == 0:
    # Only a later state has none (a first one of none has no later one), so
    # the first state's undo lies just under the ``chSeqRun`` on top: put
    # back the span from before the repeat.  Nothing follows this state.
    # Every other capture write leaves an undo; this one needs none, as it
    # writes exactly what that undo restores when the ``chSeqRun`` goes.
    # Writing anything else here would need one.
    when not defined(release):
      let u = ctx.choicesLen - 2
      doAssert u >= 0 and ctx.choices[u].kind == chUndoCapture and
        int(ctx.choices[u].ucCapIdx) == capIdx, "first seqRun capture undo moved"
    ctx.captures[capIdx] = ctx.choices[ctx.choicesLen - 2].ucSavedCap
    ctx.noteCapWrite(capIdx)
    return
  let a =
    if iters == 1:
      start
    else:
      ctx.repPositions[posOff + (iters - 1) * int(ctx.seqCacheK) - 1]
  # ``pushChoice`` spelled out: one more call to it in this module, cold as
  # it is, moved gcc's inlining in ``runMachine`` (+0.3% instructions on
  # ``\w++\s``, which has no such repeat).
  if ctx.choicesLen >= ctx.choices.len:
    ctx.choices.setLen(max(16, ctx.choices.len * 2))
  let undo = Choice(
    kind: chUndoCapture,
    ucCapIdx: int32(capIdx),
    ucIndex: int32(capIdx - 1),
    ucMyDepth: -1,
    ucSavedCap: ctx.captures[capIdx],
    ucSavedStackEntry: UnsetSpan,
    ucFlags: ctx.flags,
  )
  storeSlot(ctx.choices[ctx.choicesLen], undo)
  inc ctx.choicesLen
  if ctx.choicesLen > ctx.choicesPeak:
    ctx.choicesPeak = ctx.choicesLen
  ctx.captures[capIdx] = span(a, ctx.pos)
  ctx.noteCapWrite(capIdx)

proc seqRunRegion(ctx: MatchContext, node: Node): int {.noinline.} =
  ## First position at or after ``ctx.pos`` that no element of ``node``
  ## accepts, or -1 when this cannot answer (non-ASCII terminator, or the
  ## step budget ended the walk).  Grows [MatchContext.seqRegionEnd]
  ## rather than rewalking; a give-back reuses the stretch on the ``Choice``.
  ## Also -1 for a capture around the body that asks for more than its span
  ## ([seqRunCaptureRefused]).
  discard ctx.seqRunLoad(node)
  if ctx.seqCacheCap != 0 and ctx.seqRunCaptureRefused:
    return -1
  let start = ctx.pos
  let stop = ctx.subjectEnd
  if ctx.seqRegionEnd < 0 or ctx.seqCacheUnion != ctx.seqRegionUnion or
      start > ctx.seqRegionEnd:
    ctx.seqRegionUnion = ctx.seqCacheUnion
    ctx.seqRegionFrom = start
    ctx.seqRegionEnd = start
    ctx.seqRegionDone = false
  elif start < ctx.seqRegionFrom:
    var p = start
    while p < ctx.seqRegionFrom and ctx.subject[p].uint8 in ctx.seqRegionUnion:
      inc p
    if p < ctx.seqRegionFrom:
      # A terminator between the two: this start reaches a shorter stretch.
      ctx.seqRegionFrom = start
      ctx.seqRegionEnd = p
      ctx.seqRegionDone = true
      ctx.seqRegionHigh = ctx.subject[p].uint8 >= 0x80'u8
    else:
      ctx.seqRegionFrom = start
  if not ctx.seqRegionDone and ctx.seqRegionEnd < stop:
    # Only as far as this attempt and the budget can pay for.  Stopping
    # early leaves the memo short, never wrong.
    var lim = stop
    let budget = ctx.stepLimit - ctx.steps
    if budget < stop - ctx.seqRegionEnd:
      lim = ctx.seqRegionEnd + budget
    var p = ctx.seqRegionEnd
    while p < lim and ctx.subject[p].uint8 in ctx.seqRegionUnion:
      inc p
    ctx.seqRegionEnd = p
    if p < lim:
      ctx.seqRegionDone = true
      ctx.seqRegionHigh = ctx.subject[p].uint8 >= 0x80'u8
    elif p < stop:
      # Budget ended the walk; the general path charges its own steps.
      return -1
  if ctx.seqRegionEnd >= stop:
    # Window ended first; stopping there is right whatever the byte.
    return stop
  if ctx.seqRegionHigh:
    return -1
  ctx.seqRegionEnd

template seqRunScan(
    ctx: MatchContext, accept: set[uint8], pos, region, emax: untyped
): int =
  ## Repetitions of one element from ``pos``, capped by ``emax`` and the
  ## region.  Charges one step each; may stop one byte past the budget, as
  ## [leafRunSpan] does.  Step counts are not the general path's: a budget
  ## bounds work, not the match, so this only ever relaxes it.
  block:
    var lim = region
    if emax >= 0 and pos + emax < lim:
      lim = pos + emax
    let budget = ctx.stepLimit - ctx.steps
    if budget < lim - pos:
      lim = pos + budget + 1
    var p = pos
    while p < lim and ctx.subject[p].uint8 in accept:
      inc p
    let n = p - pos
    if n > 0:
      ctx.steps += n
      if ctx.steps > ctx.stepLimit:
        raise newException(RegexLimitError, "match step limit exceeded")
    n

proc seqRunStep(
    ctx: MatchContext, node: Node, region, posOff: int, iters: var int, resume: bool
): bool {.inline.} =
  ## Next state of a ``quantSeqOk`` repeat, or false when none remain.
  ## ``ctx.pos`` is the repeat's start on entry (caller restored the snapshot)
  ## and the state's end on exit; ``iters`` is the iteration count both ways.
  ## ``resume`` asks for the state after the one ``iters`` holds.
  ##
  ## States match the general path's order: a depth-first walk, not an
  ## odometer.  For ``(?:A+B+){n,}`` the general stack is, bottom to top,
  ## ``Q(0) D(0,A) D(0,B) Q(1) ...``; popping from ``n`` iterations gives
  ## back inside iteration ``n-1`` (rightmost first), then ``Q(n-1)``.  A
  ## give-back re-runs everything to its right, so the next state can be
  ## longer.  Each repetition is one ASCII byte, so a give-back decrements
  ## the element end in ``repPositions`` from ``posOff``.
  let k = ctx.seqRunLoad(node)
  var emin: array[MaxSeqRunElems, int]
  var emax: array[MaxSeqRunElems, int]
  var eposs: array[MaxSeqRunElems, bool]
  for j in 0 ..< k:
    emin[j] = int(ctx.seqCacheElems[j].emin)
    emax[j] = int(ctx.seqCacheElems[j].emax)
    eposs[j] = ctx.seqCacheElems[j].eposs
  let qmin = node.quantMin
  let qmax = node.quantMax
  let start = ctx.pos
  let lead = ctx.leadRun
  var i = 0
  var j = 0
  var pos = start
  var back = resume
  if resume:
    if iters == 0:
      # Nothing under a zero-iteration state to give back.
      return false
    i = iters - 1
    j = k - 1
  else:
    iters = 0
    if qmax == 0:
      # ``{0}`` admits no iteration; filling 0 would consume one sequence.
      ctx.repLen = posOff
      return qmin <= 0
    ensureRepCap(ctx, posOff + k)
  while true:
    if back:
      if j < 0:
        # Iteration ``i`` has nothing left: stop the repeat there (``Q(i)``).
        if i >= qmin:
          iters = i
          ctx.pos =
            if i == 0:
              start
            else:
              ctx.repPositions[posOff + i * k - 1]
          ctx.repLen = posOff + i * k
          return true
        # Below the minimum, ``Q(i)`` fails and the pop continues.  On
        # ``(?:\w+\s*){2,}`` vs "aa", the second iteration exists only once
        # the first gives a byte back.
        if i == 0:
          return false
        dec i
        j = k - 1
      let idx = posOff + i * k + j
      let lo =
        if i == 0 and j == 0:
          start
        else:
          ctx.repPositions[idx - 1]
      if not eposs[j] and ctx.repPositions[idx] - lo > emin[j]:
        dec ctx.repPositions[idx]
        pos = ctx.repPositions[idx]
        inc j
        back = false
      else:
        dec j
    elif j == k:
      # Iteration complete; one element consumes, so it moved.
      inc i
      iters = i
      if qmax >= 0 and i >= qmax:
        ctx.pos = pos
        ctx.repLen = posOff + i * k
        return i >= qmin
      j = 0
      ensureRepCap(ctx, posOff + (i + 1) * k)
    else:
      let n = ctx.seqRunScan(ctx.seqCacheAccept[j], pos, region, emax[j])
      if n < emin[j]:
        # Nothing here: give back to the left, or drop the iteration.
        back = true
        dec j
      else:
        pos += n
        ctx.repPositions[posOff + i * k + j] = pos
        if i == 0 and j == 0 and ctx.leadRunEnd < 0 and ctx.seqCacheElems[0].elem == lead:
          # First visit to the leading repeat; the skip reads this end.
          ctx.leadRunEnd = pos
        inc j

proc seqRunAdvance(
    ctx: MatchContext, node: Node, region, posOff: int, iters: var int, resume: bool
): bool {.noinline.} =
  ## [seqRunStep], then the capture around the body, if any.  The first
  ## state's undo lies under the ``chSeqRun`` choice, which the machine
  ## pushes after this returns; each later state's goes on top of it.  Here
  ## rather than in the machine, where the two tests moved items with no
  ## such repeat by up to +0.9% instructions.
  let start = ctx.pos
  result = ctx.seqRunStep(node, region, posOff, iters, resume)
  if result and ctx.seqCacheCap != 0 and (iters > 0 or resume):
    ctx.seqRunWriteCapture(start, posOff, iters)

proc runMachine(
    ctx: MatchContext, startNode: Node, startCont: ContId, startMode = mMatch
): bool =
  ## Loop over an explicit backtrack stack instead of recursing. Both success
  ## (``frames``) and failure (``choices``) continuations are heap data, so
  ## native stack never grows with the subject. Every native re-entry passes
  ## through here via closed sub-matches, so the guard below bounds all
  ## matcher-owned stack. Leaf sub-matches never reach here.
  inc ctx.callDepth
  # Sample every level to depth 16, then every 16th (see ``MaxStackBytes``
  # for the overshoot margin this implies).
  if ctx.callDepth <= StackProbeInterval or
      (ctx.callDepth and (StackProbeInterval - 1)) == 0:
    if stackUsed(ctx) > MaxStackBytes:
      raise newException(RegexLimitError, "match stack budget exceeded")
  checkNativeDepth(ctx)

  let framesBase = ctx.framesLen.int32
  let capBase = capMark(ctx)
  let capUndoBase = ctx.capUndosLen
  let repBase = ctx.repLen
  let choiceBase = ctx.choicesLen
  let stackLensBase = ctx.stackLensSaves.len

  var mode = startMode
  var node {.cursor.} = startNode
  var cont = startCont
  var seqNode {.cursor.}: Node = nil
  var seqIdx = 0

  template releaseToBase(): untyped =
    ## Trim stacks to entry lengths.  ``min``: a slot below ``capBase`` is
    ## not this machine's to bring back.
    ctx.framesLen = framesBase
    ctx.capSavesLen = min(ctx.capSavesLen, int(capBase))
    ctx.capUndosLen = capUndoBase
    ctx.repLen = repBase
    ctx.choicesLen = choiceBase
    if ctx.stackLensSaves.len > stackLensBase:
      ctx.stackLensSaves.setLen(stackLensBase)

  template unwindScopesToBase(): untyped =
    ## Exit subexpression scopes without restoring flags; depths must not leak.
    ## A call entered and left in this machine has both entries, which cancel.
    for i in choiceBase ..< ctx.choicesLen:
      if ctx.choices[i].kind == chSubexpScope:
        dec ctx.recursionDepth
        let sci = int(ctx.choices[i].ssCapIdx)
        if sci >= 0 and sci < ctx.groupRecursionDepth.len:
          dec ctx.groupRecursionDepth[sci]
      elif ctx.choices[i].kind == chSubexpReturn:
        inc ctx.recursionDepth

  template succeed(): untyped =
    ## Downstream match succeeded; nothing below can be re-driven.
    unwindScopesToBase()
    releaseToBase()
    dec ctx.callDepth
    return true

  template delegate(call: untyped): untyped =
    ## Run a loop-external construct with the real continuation.
    if call:
      succeed()
    mode = mFail

  template snapshotFree(body: Node, pure: bool): bool =
    ## Whether the repetition over ``body`` needs no capture snapshot.  A
    ## body that writes captures still needs none for the rollback: every
    ## write after the repetition's choice carries its own undo, popped
    ## before the choice is reached, as an alternation already relies on.
    ## What the snapshot is for is the empty check ([progressedSince]),
    ## which reads only the groups in ``emptyStatus``; with none, copying
    ## every group per iteration is wasted work, and in a pattern of a
    ## hundred groups it is most of an attempt.  Debug builds take the
    ## snapshot anyway, so [rollBackQuant] can assert the undo did its job.
    when defined(release):
      pure or ctx.regex[].emptyStatus(body.id) == 0
    else:
      pure

  template quantSnapshot(pure: bool): SavedState =
    ## Rollback point for a repetition.  A body that writes no captures needs
    ## scalars only: continuation captures carry their own ``chUndoCapture``
    ## entries, popped before this choice is reached -- the argument
    ## ``chSimpleRepeat``'s ``srScalars`` already runs on.  ``NoCapOff`` also
    ## skips the empty check, which such a body never needs: ``markGroupReads``
    ## asserts it owns no watched group.
    if pure:
      SavedState(scalars: saveScalars(ctx), capOff: NoCapOff)
    else:
      save(ctx)

  template startGreedy(
      body: Node, minRep, maxRep, count: int32, c: ContId, pure: bool
  ): untyped =
    ## Greedy: try one more rep, leaving "stop and run cont" behind.
    let snapshot = quantSnapshot(pure)
    ctx.pushChoice Choice(
      kind: chQuantGreedy,
      qcBody: body.id,
      qcMinRep: minRep,
      qcMaxRep: maxRep,
      qcCount: count,
      qcCont: c,
      qcFramesLen: ctx.framesLen.int32,
      qcPhase: 0,
      qcPure: pure,
      qcSaved: snapshot,
    )
    if maxRep < 0 or count < maxRep:
      cont = pushFrame(
        ctx,
        Frame(
          kind: ckQuantGreedyMore,
          parent: c,
          qBody: body.id,
          qMinRep: minRep,
          qMaxRep: maxRep,
          qCount: count,
          qPure: pure,
          qSnap: snapshot.capOff,
          qSavedPos: ctx.pos,
        ),
      )
      node = body
      mode = mMatch
    else:
      mode = mFail

  template startLazy(
      body: Node, minRep, maxRep, count: int32, c: ContId, pure: bool
  ): untyped =
    ## Lazy: run cont first, leaving "repeat once more" behind.
    ctx.pushChoice Choice(
      kind: chQuantLazy,
      qcBody: body.id,
      qcMinRep: minRep,
      qcMaxRep: maxRep,
      qcCount: count,
      qcCont: c,
      qcFramesLen: ctx.framesLen.int32,
      qcPhase: 0,
      qcPure: pure,
      qcSaved: quantSnapshot(pure),
    )
    if count >= minRep:
      cont = c
      mode = mCont
    else:
      mode = mFail

  template rollBackQuant(top: int): untyped =
    ## Undo a repetition's choice entry, snapshot-kind aware.
    if ctx.choices[top].qcPure:
      restoreScalars(ctx, ctx.choices[top].qcSaved.scalars)
    else:
      when not defined(release):
        if ctx.regex[].emptyStatus(ctx.choices[top].qcBody) == 0:
          let off = int(ctx.choices[top].qcSaved.capOff)
          for i in 0 ..< ctx.captures.len:
            doAssert ctx.capSaves[off + i] == ctx.captures[i],
              "a capture written in a repetition left no undo"
      restore(ctx, ctx.choices[top].qcSaved)

  template tryLeafVariants(open: uint32, multiWay, advance: untyped): untyped =
    ## Match the leaf ``node`` by its first way in ``open`` that fits, leaving
    ## the ways above it behind as a choice unless ``multiWay`` finds the leaf
    ## single-way.  ``advance`` is the end of way ``v``, or -1.
    var ways = open
    let e = firstWayEnd(ways, advance)
    if e < 0:
      mode = mFail
    else:
      if ways != 0 and multiWay:
        ctx.pushChoice Choice(
          kind: chLeafVariant,
          lNode: node.id,
          lWays: ways,
          lCont: cont,
          lFramesLen: ctx.framesLen.int32,
          lPos: ctx.pos,
        )
      ctx.pos = e
      mode = mCont

  template chargeTrieBranch(): untyped =
    ## What running the picked branch would have cost: the old path re-entered
    ## ``mMatch`` on it and paid a step.  The walk stays inside the
    ## alternation's own step, so without this a pattern would quietly buy
    ## more real backtracking under the same ``stepLimit``.
    inc ctx.steps
    if ctx.steps > ctx.stepLimit:
      raise newException(RegexLimitError, "match step limit exceeded")

  template clearAbsentEnd(): untyped =
    ## ``(?~|)``: widen ``absentEnd`` to the subject end, leaving an undo that
    ## narrows it again on backtracking.  The undo is left out when the end is
    ## already there, and on ``ckRestoreAbsentEnd``'s terms when this machine
    ## has no choice left: failing then leaves the machine, and its caller
    ## puts the end back.
    if ctx.absentEnd != ctx.subject.len:
      if ctx.choicesLen > choiceBase:
        ctx.pushChoice Choice(kind: chUndoAbsentEnd, useAbsentPos: ctx.absentEnd)
      ctx.absentEnd = ctx.subject.len

  template narrowAbsentEnd(absentBody: Node): untyped =
    ## ``(?~|absent)``: narrow ``absentEnd`` to the first place ``absentBody``
    ## matches, leaving an undo that widens it again on backtracking.  No
    ## frame: the range outlives the group it stands in (see the ``abRange``
    ## arm).
    let absentPos = findAbsentPos(ctx, absentBody, ctx.pos)
    let savedEnd = ctx.absentEnd
    ctx.absentEnd = absentPos
    ctx.pushChoice Choice(kind: chWidenAbsentEnd, wsSavedEnd: savedEnd)

  while true:
    case mode
    of mMatch:
      inc ctx.steps
      if ctx.steps > ctx.stepLimit:
        raise newException(RegexLimitError, "match step limit exceeded")
      case node.kind
      of nkLiteral, nkEscapedLiteral:
        let r = if node.kind == nkLiteral: node.rune else: node.escapedRune
        if rfIgnoreCase notin ctx.flags:
          # A case-sensitive literal matches one way, its own bytes, so it
          # needs neither the variant walk nor ``literalAdvance``: this is
          # that proc's variant 0.
          let e = matchBytes(ctx, r, ctx.pos)
          if e < 0:
            mode = mFail
          else:
            ctx.pos = e
            mode = mCont
        else:
          # A literal without a multi-character fold has no second way.
          tryLeafVariants(
            LiteralWays, not isSingleWayLeaf(ctx, node), literalAdvance(ctx, node, r, v)
          )
      of nkCharClass:
        # Through ``leafVariantAdvance`` although the kind is known: calling
        # ``classAdvance`` directly read +0.1% ``Ir`` on the class items.  A
        # fold way left over means the class is not single-way.
        tryLeafVariants(classWays(ctx, node), true, leafVariantAdvance(ctx, node, v))
      of nkString:
        let e = stringAdvance(ctx, node)
        if e < 0:
          mode = mFail
        else:
          ctx.pos = e
          mode = mCont
      of nkCharType:
        let e = charTypeAdvance(ctx, node.charType)
        if e < 0:
          mode = mFail
        else:
          ctx.pos = e
          mode = mCont
      of nkAnchor:
        case node.anchor
        of akWordBoundary:
          mode = if matchWordBoundary(ctx): mCont else: mFail
        of akNotWordBoundary:
          mode = if matchWordBoundary(ctx) or ctx.cut and atCut(ctx): mFail else: mCont
        else:
          if anchorHolds(ctx, node.anchor):
            if node.anchor == akKeep:
              ctx.keepStart = ctx.pos
            mode = mCont
          else:
            mode = mFail
      of nkConcat:
        seqNode = node
        seqIdx = 0
        mode = mSeq
      of nkAlternation:
        if node.alternatives.len == 0:
          mode = mFail
        elif node.altTrie != nil and rfIgnoreCase notin ctx.flags:
          # Every branch is a literal, so one walk both picks the branch and
          # consumes it: no branch node is left to run, and a pick of the last
          # branch leaves no choice point.
          let trie {.cursor.} = node.altTrie
          let pick = nextTrieBranch(ctx, trie, 0'i32)
          if pick.idx < 0:
            mode = mFail
          else:
            chargeTrieBranch()
            if pick.idx + 1 < node.alternatives.len:
              # The next *untried* branch, as under the hints: the walk runs
              # again on backtrack (``nextTrieBranch``).
              ctx.pushChoice Choice(
                kind: chAltTrie,
                aNode: node.id,
                aIdx: pick.idx + 1,
                aCont: cont,
                aFramesLen: ctx.framesLen.int32,
                aPos: ctx.pos,
                aKeepStart: ctx.keepStart,
              )
              ctx.altCheckPush()
            ctx.pos = pick.endPos
            mode = mCont
        elif node.altFirst.len != node.alternatives.len:
          # No usable hints here: the untouched path, which reads no subject
          # byte and tests nothing.  ``annotateTree`` leaves ``altFirst``
          # empty both for an alternation it never reached and for one whose
          # branches share a single hint, where a test could never pass over
          # anything.
          if node.alternatives.len > 1:
            # Save pos and keepStart — but NOT flags: isolated flag groups
            # (?i) extend across alternation branches.  Nor captures: every
            # capture written after this push carries its own undo (a
            # ``chUndoCapture``, or the ``chUndoState`` / kept-capture entry of
            # a construct that cut its body's), popped before this choice, so
            # the vector is back where it was by the time the choice is.
            ctx.pushChoice Choice(
              kind: chAlt,
              aNode: node.id,
              aIdx: 1,
              aCont: cont,
              aFramesLen: ctx.framesLen.int32,
              aPos: ctx.pos,
              aKeepStart: ctx.keepStart,
            )
            ctx.altCheckPush()
          node = node.alternatives[0]
          mode = mMatch
        else:
          let hasByte = ctx.pos < ctx.subjectEnd
          let b =
            if hasByte:
              ctx.subject[ctx.pos].uint8
            else:
              0'u8
          let first = nextAltBranch(ctx, node, 0, b, hasByte)
          if first < 0:
            # Every branch was passed over, so the alternation cannot match
            # here at all -- the whole point of carrying the hints.
            mode = mFail
          else:
            if first + 1 < node.alternatives.len:
              # The stored index is the next *untried* branch, not the next
              # one the hints admit: the filter runs again on backtrack, under
              # the same end and byte (``nextAltBranch``).
              ctx.pushChoice Choice(
                kind: chAltHinted,
                aNode: node.id,
                aIdx: int32(first + 1),
                aCont: cont,
                aFramesLen: ctx.framesLen.int32,
                aPos: ctx.pos,
                aKeepStart: ctx.keepStart,
              )
              ctx.altCheckPush()
            node = node.alternatives[first]
            mode = mMatch
      of nkGroup:
        # Groups save/restore flags — isolated flag groups inside don't leak
        # out.  A body with no writer of them makes all three a no-op, so the
        # group is a pass-through (``groupBodyKeepsFlags``).
        if not node.groupBodyKeepsFlags:
          ctx.pushChoice Choice(kind: chUndoFlags, ufFlags: ctx.flags)
          cont =
            pushFrame(ctx, Frame(kind: ckGroup, parent: cont, grpSavedFlags: ctx.flags))
        node = node.groupBody
        mode = mMatch
      of nkFlagGroup:
        if node.flagBody == nil:
          ctx.flags = ctx.flags + node.flagsOn - node.flagsOff
          if node.graphemeMode != gmNone:
            ctx.graphemeMode = node.graphemeMode
          mode = mCont
        else:
          let savedFlags = ctx.flags
          let savedGM = ctx.graphemeMode
          ctx.pushChoice Choice(kind: chUndoFlagsGM, ugFlags: savedFlags, ugGM: savedGM)
          ctx.flags = ctx.flags + node.flagsOn - node.flagsOff
          if node.graphemeMode != gmNone:
            ctx.graphemeMode =
              if node.graphemeMode == gmOff: gmNone else: node.graphemeMode
          cont = pushFrame(
            ctx,
            Frame(
              kind: ckFlagGroup,
              parent: cont,
              fgSavedFlags: savedFlags,
              fgSavedGM: savedGM,
            ),
          )
          node = node.flagBody
          mode = mMatch
      of nkCapture, nkNamedCapture:
        let index =
          if node.kind == nkCapture: node.captureIndex else: node.namedCaptureIndex
        let body {.cursor.} =
          if node.kind == nkCapture: node.captureBody else: node.namedCaptureBody
        let keepsFlags =
          if node.kind == nkCapture:
            node.captureBodyKeepsFlags
          else:
            node.namedCaptureBodyKeepsFlags
        let called =
          if node.kind == nkCapture: node.captureCalled else: node.namedCaptureCalled
        if called and ctx.recursionDepth + 1 > ctx.maxRecursionDepth:
          # A group a call can run is a call where it is written too, in
          # Oniguruma, and fails at the nest limit as any call does.
          mode = mFail
        else:
          # As ``nkGroup`` above, but the frame carries the span and stays.
          if not keepsFlags:
            ctx.pushChoice Choice(kind: chUndoFlags, ufFlags: ctx.flags)
          if called:
            # One call open while the body runs, left by the frame below the
            # capture's.  The group's own depth, which levels read, stays.
            inc ctx.recursionDepth
            ctx.pushChoice Choice(kind: chSubexpScope, ssCapIdx: -1, ssFlags: ctx.flags)
            cont = pushFrame(
              ctx, Frame(kind: ckCallReturn, parent: cont, crFlags: ctx.flags)
            )
          let opened = ctx.clearOnOpen(index + 1)
          # Capture recursion depth at entry time (before continuations modify it)
          let myDepth =
            if index < ctx.groupRecursionDepth.len:
              ctx.groupRecursionDepth[index]
            else:
              -1
          cont = pushFrame(
            ctx,
            Frame(
              kind: ckCapture,
              parent: cont,
              cCapIdx: int32(index + 1),
              cIndex: int32(index),
              cMyDepth: int32(myDepth),
              cOpened: opened,
              cStartPos: ctx.pos,
              cSavedFlags: ctx.flags,
            ),
          )
          node = body
          mode = mMatch
      of nkQuantifier:
        # ``normaliseInvertedRanges`` rewrote every inverted ``{n,m}``, so the
        # bounds and the kind are read as written.  The assert is erased under
        # ``-d:danger``.
        assert not isInvertedRange(node.quantMin, node.quantMax),
          "matcher entered an inverted range the compiler did not normalise"
        let qmin = node.quantMin
        let qmax = node.quantMax
        case node.quantKind
        of qkGreedy:
          let body {.cursor.} = node.quantBody
          # Read beside the body: the two reads of one variant share the
          # kind check, which a call in between would cost the push again.
          let followByte = node.quantFollowByte
          if ctx.isSingleWayLeaf(body):
            # Single-way body: forward scan, one int per rep for backtracking.
            let scalars = saveScalars(ctx)
            let posOff = ctx.repLen.int32
            # A body that is one leaf over a byte set takes its ASCII run in
            # a loop first and stores no position for it: the run is
            # contiguous, so ``srRunCount`` alone hands back a repetition
            # inside it. The loop below picks up where the run stopped.
            let runCount = int32(ctx.leafRunSpan(body, qmax))
            ctx.pos += runCount
            var count = runCount
            while qmax < 0 or count < int32(qmax):
              let before = ctx.pos
              if not matchWithCont(ctx, body, TrueCont):
                ctx.pos = before
                break
              if ctx.pos == before:
                break # zero-width: a single-way leaf cannot vary, so stop
              ctx.pushRepPos ctx.pos
              inc count
            if ctx.leadRunEnd < 0 and node.id == ctx.leadRun:
              # First visit to the leading repeat: record its run end.
              ctx.leadRunEnd = ctx.pos
            if count < int32(qmin):
              restoreScalars(ctx, scalars)
              ctx.repLen = posOff
              mode = mFail
            else:
              ctx.pushChoice Choice(
                kind: chSimpleRepeat,
                srCont: cont,
                srFramesLen: ctx.framesLen.int32,
                srMinRep: int32(qmin),
                srCount: count,
                srPosOff: posOff,
                srRunCount: runCount,
                srFollow: followByte,
                srScalars: scalars,
              )
              mode = mCont
          else:
            # Sequence of leaf runs: one choice of byte scans.  Off when
            # flags have moved under the derivation.
            var seqTaken = false
            if node.quantSeqOk and ctx.gates != nil and ctx.flags == ctx.boundFlags:
              let region = ctx.seqRunRegion(node)
              if region >= 0:
                seqTaken = true
                let scalars = saveScalars(ctx)
                let posOff = ctx.repLen
                var iters = 0
                if ctx.seqRunAdvance(node, region, posOff, iters, false):
                  ctx.pushChoice Choice(
                    kind: chSeqRun,
                    qrNode: node.id,
                    qrCont: cont,
                    qrFramesLen: ctx.framesLen.int32,
                    qrIters: int32(iters),
                    qrPosOff: int32(posOff),
                    qrRegion: region,
                    qrScalars: scalars,
                  )
                  mode = mCont
                else:
                  restoreScalars(ctx, scalars)
                  ctx.repLen = posOff
                  mode = mFail
            if not seqTaken:
              startGreedy(
                body,
                int32(qmin),
                int32(qmax),
                0,
                cont,
                snapshotFree(body, node.quantBodyPure),
              )
        of qkLazy:
          let body {.cursor.} = node.quantBody
          let nextLeaf {.cursor.} = node.quantNextLeaf
          # Leaf test needs folding off, then and now; both leaves single-way.
          if nextLeaf != nil and not foldsCase(ctx.flags) and ctx.isSingleWayLeaf(body) and
              ctx.isSingleWayLeaf(nextLeaf):
            # Mandatory reps, then scan to the first admissible position.
            let scalars = saveScalars(ctx)
            var count = 0
            var atMin = true
            while count < qmin:
              let before = ctx.pos
              if not matchWithCont(ctx, body, TrueCont) or ctx.pos == before:
                ctx.pos = before
                atMin = false
                break
              inc count
            if atMin and lazyScanAdvance(ctx, body, nextLeaf, count, qmax):
              ctx.pushChoice Choice(
                kind: chLazyScan,
                lsBody: body.id,
                lsNext: nextLeaf.id,
                lsCont: cont,
                lsFramesLen: ctx.framesLen.int32,
                lsCount: storedCount(count),
                lsMaxRep: int32(qmax),
                lsPos: ctx.pos,
                lsScalars: scalars,
              )
              mode = mCont
            else:
              restoreScalars(ctx, scalars)
              mode = mFail
          else:
            startLazy(
              body,
              int32(qmin),
              int32(qmax),
              0,
              cont,
              snapshotFree(body, node.quantBodyPure),
            )
        of qkPossessive:
          # Possessive: greedy with no count backtracking; only a rollback for
          # continuation failure. Pure bodies need scalars only.
          let body {.cursor.} = node.quantBody
          let savedScalars = saveScalars(ctx)
          var count = 0
          # The loop never gives characters back, so it can miss a ``qmin`` only
          # a shorter split would reach.  Nothing arrives here able to:
          # ``{n,m}+`` parses as chaining, [normaliseInvertedRanges] sends
          # ``qmin >= 2`` through ``(?>X{m,n})``, and [annotateContinuations]
          # rewrites only single-leaf bodies, which split one way.
          if not node.quantBodyPure:
            # Full rollback plus one scratch slot reused in place.
            let savedCapOff = pushCaptures(ctx)
            let attemptOff = pushCaptures(ctx)
            let n = ctx.captures.len
            while qmax < 0 or count < qmax:
              # Body may still move scalars/captures on partial failure.
              let attemptScalars = saveScalars(ctx)
              copyCaptures(ctx.capSaves[int(attemptOff)], ctx.captures[0], n)
              if not matchDiscardedBody(ctx, body, TrueCont):
                restoreScalars(ctx, attemptScalars)
                capturesBackTo(ctx, attemptOff)
                break
              count += 1
              if ctx.pos == attemptScalars.pos and
                  not ctx.emptyPassProgressed(
                    attemptOff, ctx.regex[].emptyStatus(body.id)
                  ):
                break # zero-width: count as one rep, then stop
            releaseTo(ctx, attemptOff) # release the scratch slot
            if ctx.leadRunEnd < 0 and node.id == ctx.leadRun:
              # First visit to the leading repeat: record its run end.
              ctx.leadRunEnd = ctx.pos
            if count >= qmin:
              ctx.pushChoice Choice(
                kind: chUndoState,
                usFramesLen: ctx.framesLen.int32,
                usSaved: SavedState(scalars: savedScalars, capOff: savedCapOff),
              )
              mode = mCont
            else:
              # The successful repetitions kept no snapshot of their own.
              restoreScalars(ctx, savedScalars)
              popCapturesTo(ctx, savedCapOff)
              mode = mFail
          else:
            # Pure body: scalar-only rollback, no side stack.
            # Same run as above, with ``ctx.pos`` and ``count`` as the only
            # outputs. No single-way gate is needed: ``nkCharType`` always is
            # one, and [leafRunAccepts]'s class arm rules out ``(?i)``.
            let runLen = ctx.leafRunSpan(body, qmax)
            count += runLen
            ctx.pos += runLen
            while qmax < 0 or count < qmax:
              let attemptPos = ctx.pos
              if not matchDiscardedBody(ctx, body, TrueCont):
                ctx.pos = attemptPos
                break
              count += 1
              if ctx.pos == attemptPos:
                break # zero-width: count as one rep, then stop
            if ctx.leadRunEnd < 0 and node.id == ctx.leadRun:
              # First visit to the leading repeat: record its run end.
              ctx.leadRunEnd = ctx.pos
            if count >= qmin:
              ctx.pushChoice Choice(
                kind: chUndoScalars,
                uzFramesLen: ctx.framesLen.int32,
                uzScalars: savedScalars,
              )
              mode = mCont
            else:
              restoreScalars(ctx, savedScalars)
              mode = mFail
      of nkAtomicGroup:
        # Atomic commits to first match; only a rollback on continuation failure.
        let saved = save(ctx)
        if matchDiscardedBody(ctx, node.atomicBody, TrueCont):
          ctx.pushChoice Choice(
            kind: chUndoState, usFramesLen: ctx.framesLen.int32, usSaved: saved
          )
          mode = mCont
        else:
          restoreUndone(ctx, saved)
          mode = mFail
      of nkLookaround:
        # Lookarounds commit to the first answer; no choice point, no extra
        # rollback. A divided look-behind retries via ``chLookbehindAlt``.
        case node.lookKind
        of lkAhead:
          if isLeafBody(node.lookBody):
            # Leaf body: tested in place, without a frame or a re-entry.
            mode = if leafBodyMatchesHere(ctx, node.lookBody): mCont else: mFail
          elif node.lookBodyPure:
            mode = if pureLookaheadMatches(ctx, node.lookBody): mCont else: mFail
          else:
            let stackSnap = saveStackLens(ctx)
            # With no choice below, in the attempt's own machine, nothing can
            # backtrack past here: a failure fails the attempt, whose captures
            # the next ``resetForPosition`` clears (every write noted its
            # slot).  So the captures need neither a snapshot on
            # the way in nor a rollback on the way out, and in a pattern that
            # is one look-ahead over a hundred groups (TypeScript's
            # function-call test) those two were a copy and a compare of every
            # group per attempt.
            let bare = ctx.callDepth == 1 and ctx.choicesLen == 0
            let saved =
              if bare:
                SavedState(scalars: saveScalars(ctx), capOff: NoCapOff)
              else:
                save(ctx)
            # A look-ahead reads forward, outside the enclosing body's span, so
            # a running look-behind window does not bound it. ``saved`` carries
            # the window back on both exits.
            ctx.enterLookaroundBody(NoLookLimit)
            if matchDiscardedBody(ctx, node.lookBody, TrueCont):
              # Keep the captures the lookahead body made, and the absent
              # range it moved (see the ``abRange`` arm).  The rollback
              # ``keepLookCaptures`` leaves restores the range with the
              # other scalars.  A bare look-ahead leaves none: nothing can
              # backtrack past it to need one.
              let bodyEnd = ctx.absentEnd
              if bare:
                restoreScalarsKeepingStart(ctx, saved.scalars)
              else:
                keepLookCaptures(ctx, node, saved)
              ctx.absentEnd = bodyEnd
              restoreStackLens(ctx, stackSnap)
              mode = mCont
            else:
              if bare:
                restoreScalars(ctx, saved.scalars)
              else:
                restoreUndone(ctx, saved)
              restoreStackLens(ctx, stackSnap)
              mode = mFail
        of lkNegAhead:
          if isLeafBody(node.lookBody):
            mode = if leafBodyMatchesHere(ctx, node.lookBody): mFail else: mCont
          elif node.lookBodyPure:
            mode = if pureLookaheadMatches(ctx, node.lookBody): mFail else: mCont
          else:
            let stackSnap = saveStackLens(ctx)
            let saved = save(ctx)
            ctx.enterLookaroundBody(NoLookLimit) # as ``lkAhead``
            let bodyMatch = matchDiscardedBody(ctx, node.lookBody, TrueCont)
            if bodyMatch:
              restore(ctx, saved)
            else:
              restoreUndone(ctx, saved)
            restoreStackLens(ctx, stackSnap)
            mode = if bodyMatch: mFail else: mCont
        of lkBehind:
          # A divided look-behind ([lookDivided]) retries its later branches
          # via heap entry; any other commits to the first match, an
          # alternation included.
          if node.lookDivided:
            let entrySaved = save(ctx)
            let entryLensOff = ctx.stackLensSaves.len
            ctx.stackLensSaves.add(saveStackLens(ctx))
            ctx.pushChoice Choice(
              kind: chLookbehindAlt,
              lbaNode: node.id,
              lbaNext: 0,
              lbaCont: cont,
              lbaFramesLen: ctx.framesLen.int32,
              lbaTarget: ctx.pos,
              lbaSaved: entrySaved,
              lbaLensOff: int32(entryLensOff),
            )
            mode = if lookbehindAltNext(ctx, ctx.choicesLen - 1): mCont else: mFail
          else:
            let bodyLen = ctx.bodyBounds(node)
            let fbl = bodyLen.fixedLen
            if fbl < 0:
              mode = if lookbehindVarHolds(ctx, node, bodyLen): mCont else: mFail
            elif isLeafBody(node.lookBody):
              # Leaf body: tested in place, without a frame or a re-entry.
              mode =
                if leafBodyEndsAt(ctx, node.lookBody, ctx.pos - fbl, ctx.pos, false):
                  mCont
                else:
                  mFail
            elif node.lookBodyPure:
              # Nothing to keep: one call answers and rolls back.  A fixed
              # width runs without a window ([bodyWindow]).
              mode =
                if lookbehindBodyMatches(
                  ctx, node.lookBody, ctx.pos - fbl, ctx.pos, false, true
                ): mCont else: mFail
            elif ctx.pos - fbl < 0:
              mode = mFail
            else:
              # Fixed-length lookbehind: only one starting position to try.
              let targetEnd = ctx.pos
              let stackSnap = saveStackLens(ctx)
              let saved = save(ctx)
              let bodyMatch = lookbehindBodyEndsAt(
                ctx, node.lookBody, targetEnd - fbl, targetEnd, ctx.bodyWindow(node)
              )
              if bodyMatch:
                keepLookCaptures(ctx, node, saved)
                restoreStackLens(ctx, stackSnap)
                mode = mCont
              else:
                restoreUndone(ctx, saved)
                restoreStackLens(ctx, stackSnap)
                mode = mFail
        of lkNegBehind:
          # Negative lookbehind keeps nothing; single predicate.
          mode = if negLookbehindHolds(ctx, node): mCont else: mFail
      of nkCalloutMax:
        # Zero-width counter gate; undo entry rolls back the increment.
        let cur = ctx.calloutCounters.getOrDefault(node.maxTag, 0)
        if cur >= node.maxCount:
          mode = mFail
        else:
          ctx.pushChoice Choice(
            kind: chUndoCallout,
            ucoNode: node.id,
            ucoPrev: cur,
            ucoExisted: ctx.calloutCounters.hasKey(node.maxTag),
          )
          ctx.calloutCounters[node.maxTag] = cur + 1
          ctx.calloutsDirty = true
          mode = mCont
      of nkCalloutCount:
        # Same as MAX without the limit.
        let cur = ctx.calloutCounters.getOrDefault(node.countTag, 0)
        ctx.pushChoice Choice(
          kind: chUndoCallout,
          ucoNode: node.id,
          ucoPrev: cur,
          ucoExisted: ctx.calloutCounters.hasKey(node.countTag),
        )
        ctx.calloutCounters[node.countTag] = cur + 1
        ctx.calloutsDirty = true
        mode = mCont
      of nkCalloutCmp:
        # Pure counter predicate; no state or frame.
        let left = ctx.calloutCounters.getOrDefault(node.cmpLeft, 0)
        let right = ctx.calloutCounters.getOrDefault(node.cmpRight, 0)
        let holds =
          case node.cmpOp
          of "<":
            left < right
          of ">":
            left > right
          of "==":
            left == right
          of "!=":
            left != right
          of "<=":
            left <= right
          of ">=":
            left >= right
          else:
            false
        mode = if holds: mCont else: mFail
      of nkConditional:
        # Evaluate cond via closed sub-matches, then run the taken branch.
        let condMet = condHolds(ctx, node)
        if condMet:
          node = node.condYes
          mode = mMatch
        elif node.condNo != nil:
          node = node.condNo
          mode = mMatch
        elif node.condKind in {ckBackref, ckNamedRef} and (
          node.condYes == nil or
          (node.condYes.kind == nkConcat and node.condYes.children.len == 0)
        ):
          # False backref cond with empty yes-branch fails (Oniguruma rule).
          mode = mFail
        else:
          # Other false conds without else-branch are skipped.
          mode = mCont
      of nkAbsent:
        # Absent scans run as closed sub-matches; heap entries mirror tails.
        if ctx.absentSuppressed:
          mode = mFail
          continue
        case node.absentKind
        of abClear:
          # (?~|): always empty; widen, narrowing again on backtracking.
          clearAbsentEnd()
          mode = mCont
        of abRange:
          # (?~|absent): narrow the range until a clear or another range
          # moves it, whatever group this stands in.  Backtracking widens it
          # again, and so does the end of an enclosing absent expression's
          # ``expr`` (``ckRestoreAbsentEnd``).  Oniguruma writes
          # ``right_range`` nowhere else, and its undo is a ``PUSH_SUPER``
          # entry, which the cut that ends an atomic group or a look-ahead
          # leaves in place.
          narrowAbsentEnd(node.absentBody)
          mode = mCont
        of abExpression:
          # (?~|absent|expr): match expr narrowed, widen after.
          let startPos = ctx.pos
          let absentPos = findExprAbsentPos(ctx, node, startPos)
          let savedEnd = ctx.absentEnd
          ctx.absentEnd = absentPos
          ctx.pushChoice Choice(kind: chWidenAbsentEnd, wsSavedEnd: savedEnd)
          cont = pushFrame(
            ctx,
            Frame(
              kind: ckRestoreAbsentEnd,
              parent: cont,
              reSavedEnd: savedEnd,
              reAbsentPos: absentPos,
            ),
          )
          node = node.absentExpr
          mode = mMatch
        of abFunction:
          if node.isEmptyAbsentFunc:
            # (?~), (?~a*): match empty and nothing else
            # ([isEmptyAbsentFunc]), so there is no scan to run and no
            # shorter end to retry.
            mode = mCont
            continue
          # (?~pattern): longest non-containing text, then shorter. An empty
          # body match counts (see ``absentBodyMatches``).
          let startPos = ctx.pos
          var clean: bool
          let firstAbsentPos = absentFuncEnd(ctx, node.absentBody, startPos, clean)
          ctx.pushChoice Choice(
            kind: chAbsentFunc,
            afCont: cont,
            afFramesLen: ctx.framesLen.int32,
            afStart: startPos,
            afTry: firstAbsentPos,
            afClean: clean,
          )
          ctx.pos = firstAbsentPos
          mode = mCont
      of nkBackreference:
        # Pure predicate plus position undo; no native frame.
        let e =
          backrefEnd(ctx, node.backrefIndex, node.backrefLevel, node.backrefLeveled)
        if e < 0:
          mode = mFail
        else:
          ctx.pushChoice Choice(kind: chUndoPos, upPos: ctx.pos)
          ctx.pos = e
          mode = mCont
      of nkNamedBackref:
        # One group of the name, no choice left for the others.
        let e = namedBackrefEnd(ctx, node)
        if e < 0:
          mode = mFail
        else:
          ctx.pushChoice Choice(kind: chUndoPos, upPos: ctx.pos)
          ctx.pos = e
          mode = mCont
      of nkSubexpCall:
        # Run the referenced body as the loop's next turn under a heap scope:
        # the capture frame is the existing `ckCapture` machinery, and one
        # `chSubexpScope` entry owns the recursion depths and the flag switch.
        # A `ckCallReturn` frame leaves the call once its body is through, as
        # Oniguruma's RETURN does, so the depth counts the calls still open,
        # not every call on the path: `\g<n>*` runs any number of times.
        var body {.cursor.}: Node = nil
        var captureIdx = -1
        if node.callIndex == 0:
          body = ctx.regex[].ast
        elif node.callIndex > 0:
          let idx = node.callIndex - 1
          if idx < ctx.regex[].groupBodies.len:
            body = ctx.regex[].groupBodies[idx]
          captureIdx = idx
        elif node.callName.len > 0:
          let i = int(ctx.regex[].nameRefFirst(node.callRefs))
          if i >= 0:
            if i < ctx.regex[].groupBodies.len:
              body = ctx.regex[].groupBodies[i]
            captureIdx = i
        if body == nil:
          mode = mFail
        elif ctx.recursionDepth + 1 > ctx.maxRecursionDepth:
          mode = mFail # too deep recursion — treat as no match
        else:
          let savedFlags = ctx.flags
          if captureIdx >= 0 and captureIdx < ctx.regex[].groupFlags.len:
            ctx.flags = ctx.regex[].groupFlags[captureIdx]
          elif captureIdx < 0:
            # ``\g<0>`` runs the whole pattern under the flags a match starts
            # with, not the caller's: ``x(?i:\g<0>|y)`` takes no ``X``.
            ctx.flags = ctx.regex[].flags
          inc ctx.recursionDepth
          if captureIdx >= 0:
            if captureIdx >= ctx.groupRecursionDepth.len:
              ctx.groupRecursionDepth.setLen(captureIdx + 1)
            inc ctx.groupRecursionDepth[captureIdx]
            ctx.groupDepthDirty = true
          ctx.pushChoice Choice(
            kind: chSubexpScope, ssCapIdx: int32(captureIdx), ssFlags: savedFlags
          )
          cont =
            pushFrame(ctx, Frame(kind: ckCallReturn, parent: cont, crFlags: savedFlags))
          if captureIdx >= 0 and captureIdx + 1 < ctx.groupSlots:
            let index = captureIdx
            let opened = ctx.clearOnOpen(index + 1)
            let myDepth =
              if index < ctx.groupRecursionDepth.len:
                ctx.groupRecursionDepth[index]
              else:
                -1
            cont = pushFrame(
              ctx,
              Frame(
                kind: ckCapture,
                parent: cont,
                cCapIdx: int32(index + 1),
                cIndex: int32(index),
                cMyDepth: int32(myDepth),
                cOpened: opened,
                cStartPos: ctx.pos,
                cSavedFlags: ctx.flags,
              ),
            )
          node = body
          mode = mMatch
      else:
        delegate(matchNodeRecursive(ctx, node, cont))
    of mSeq:
      if seqIdx >= seqNode.children.len:
        mode = mCont
      else:
        # Fold consecutive range markers inline; first non-marker runs next.
        while seqIdx < seqNode.children.len:
          let mk {.cursor.} = seqNode.children[seqIdx]
          # Under an enclosing scan a marker refuses rather than folds, so
          # leave it to the general path; see ``absentScan``.
          if ctx.absentSuppressed and mk.kind == nkAbsent and
              mk.absentKind in {abRange, abClear}:
            break
          if mk.kind == nkAbsent and mk.absentKind == abRange:
            narrowAbsentEnd(mk.absentBody)
            inc seqIdx
          elif mk.kind == nkAbsent and mk.absentKind == abClear:
            clearAbsentEnd()
            inc seqIdx
          else:
            break
        if seqIdx >= seqNode.children.len:
          mode = mCont
        else:
          # A last child needs no frame: its continuation *is* ``cont``.
          if seqIdx + 1 < seqNode.children.len:
            cont = pushSeqFrame(ctx, cont, seqNode.id, int32(seqIdx + 1))
          node = seqNode.children[seqIdx]
          mode = mMatch
    of mCont:
      if cont < 0:
        succeed()
      ctx.checkCont cont
      case ctx.frames[cont].kind
      of ckSeqContinue:
        seqNode = ctx.nodeAt(ctx.frames[cont].sNode)
        seqIdx = int(ctx.frames[cont].sIdx)
        cont = ctx.frames[cont].parent
        mode = mSeq
      of ckCapture:
        let capIdx = int(ctx.frames[cont].cCapIdx)
        let index = int(ctx.frames[cont].cIndex)
        let myDepth = int(ctx.frames[cont].cMyDepth)
        let startPos = ctx.frames[cont].cStartPos
        let savedFlags = ctx.frames[cont].cSavedFlags
        let parent = ctx.frames[cont].parent
        let savedCap = ctx.captures[capIdx]
        ctx.captures[capIdx] = span(startPos, ctx.pos)
        ctx.noteCapWrite(capIdx)
        var savedStackEntry = UnsetSpan
        # ``-1`` is the established "no history entry" marker, so recording it
        # in the choice point is what makes ``chUndoCapture`` skip the restore
        # in step with the write skipped here; ``-2`` puts back an
        # [openedSlot] instead.
        var stackDepth = -1
        if ctx.trackCloses:
          if ctx.trackCaptureStacks and myDepth >= 0:
            stackDepth = myDepth
            if index >= ctx.captureStacks.len:
              ctx.captureStacks.setLen(index + 1)
            if myDepth >= ctx.captureStacks[index].len:
              ctx.captureStacks[index].setLen(myDepth + 1)
            savedStackEntry = ctx.captureStacks[index][myDepth]
            ctx.captureStacks[index][myDepth] = span(startPos, ctx.pos)
            ctx.captureStacksDirty = true
          if ctx.trackOpenOrder and ctx.frames[cont].cOpened != 0:
            let heldOpened = ctx.recordOpened(capIdx, ctx.frames[cont].cOpened)
            if stackDepth == -1:
              # The undo below carries it, in the history entry's place.
              stackDepth = -2
              savedStackEntry = heldOpened
            else:
              # A history entry too, which only a reference with a nonzero
              # level asks for: its own undo, popped after the one below.
              ctx.pushChoice Choice(
                kind: chUndoCapture,
                ucCapIdx: int32(ctx.openedSlot(capIdx)),
                ucIndex: int32(index),
                ucMyDepth: -1,
                ucSavedCap: heldOpened,
                ucSavedStackEntry: UnsetSpan,
                ucFlags: ctx.flags,
              )
        ctx.pushChoice Choice(
          kind: chUndoCapture,
          ucCapIdx: int32(capIdx),
          ucIndex: int32(index),
          ucMyDepth: int32(stackDepth),
          ucSavedCap: savedCap,
          ucSavedStackEntry: savedStackEntry,
          ucFlags: ctx.flags,
        )
        ctx.flags = savedFlags # restore flags at group boundary
        cont = parent
        mode = mCont
      of ckGroup:
        ctx.pushChoice Choice(kind: chUndoFlags, ufFlags: ctx.flags)
        ctx.flags = ctx.frames[cont].grpSavedFlags
        cont = ctx.frames[cont].parent
        mode = mCont
      of ckFlagGroup:
        ctx.pushChoice Choice(
          kind: chUndoFlagsGM, ugFlags: ctx.flags, ugGM: ctx.graphemeMode
        )
        ctx.flags = ctx.frames[cont].fgSavedFlags
        ctx.graphemeMode = ctx.frames[cont].fgSavedGM
        cont = ctx.frames[cont].parent
        mode = mCont
      of ckQuantGreedyMore, ckQuantLazyMore:
        let isGreedy = ctx.frames[cont].kind == ckQuantGreedyMore
        if ctx.pos == ctx.frames[cont].qSavedPos and not ctx.emptyPassProgressed(cont):
          # Zero-width, and nothing the repeat watches moved: stop repeating,
          # as Oniguruma's empty check skips the jump back.  The body's other
          # ways are still on the stack below.
          cont = ctx.frames[cont].parent
          mode = mCont
        else:
          let body {.cursor.} = ctx.nodeAt(ctx.frames[cont].qBody)
          let minRep = ctx.frames[cont].qMinRep
          let maxRep = ctx.frames[cont].qMaxRep
          let count = ctx.frames[cont].qCount + 1
          let parent = ctx.frames[cont].parent
          let pure = ctx.frames[cont].qPure
          if isGreedy:
            startGreedy(body, minRep, maxRep, count, parent, pure)
          else:
            startLazy(body, minRep, maxRep, count, parent, pure)
      of ckRestoreAbsentEnd:
        # Walking out of an absent expression's ``expr``: widen the end,
        # leaving an undo to re-narrow when backtracking retries inside it.
        if ctx.choicesLen > choiceBase:
          ctx.pushChoice Choice(
            kind: chUndoAbsentEnd, useAbsentPos: ctx.frames[cont].reAbsentPos
          )
        ctx.absentEnd = ctx.frames[cont].reSavedEnd
        cont = ctx.frames[cont].parent
        mode = mCont
      of ckEndCheckPos:
        # Terminal predicate; answering here is the whole answer.
        if ctx.pos == ctx.frames[cont].ecpTargetPos:
          cont = ctx.frames[cont].parent
          mode = mCont
        else:
          mode = mFail
      of ckFindLongestRec:
        let sp = ctx.frames[cont].flStartPos
        let mLen = ctx.pos - sp
        if mLen > ctx.flBestLen:
          ctx.flBestLen = mLen
          writeFoundCopy(ctx.flBestMatch, ctx.captures, ctx.groupSlots, sp)
          ctx.flBestMatch.boundaries[0] = span(sp, ctx.pos)
          if ctx.keepStart != sp:
            ctx.flBestMatch.boundaries[0].a = min(ctx.keepStart, ctx.pos)
        mode = mFail # force backtracking for more alternatives
      of ckCallReturn:
        # Walking out of a called body: the call is no longer open, and the
        # caller's flags come back.  The undo re-enters the call when
        # backtracking retries inside the body, so it is pushed even with no
        # choice above ``choiceBase``: the scope entry it pairs with may sit
        # below it, and its pop would leave the call a second time.
        # The group's own depth stays until the scope entry goes: it numbers
        # the ``captureStacks`` slot the call's capture wrote, which leveled
        # references read, so two calls in a row would share one
        # (``(?<n>.)\g<n>\g<n>\k<n+2>`` on ``abcc`` matched).
        ctx.pushChoice Choice(kind: chSubexpReturn, srFlags: ctx.flags)
        dec ctx.recursionDepth
        ctx.flags = ctx.frames[cont].crFlags
        cont = ctx.frames[cont].parent
        mode = mCont
    of mFail:
      if ctx.choicesLen <= choiceBase:
        releaseToBase()
        dec ctx.callDepth
        return false
      let top = ctx.choicesLen - 1
      case ctx.choices[top].kind
      of chAlt:
        # No capture vector to put back; see the push.
        ctx.altCheckPop(top)
        ctx.pos = ctx.choices[top].aPos
        ctx.keepStart = ctx.choices[top].aKeepStart
        ctx.framesLen = ctx.choices[top].aFramesLen
        # Index in place to avoid copying the alternatives seq per backtrack.
        let idx = int(ctx.choices[top].aIdx)
        cont = ctx.choices[top].aCont
        let altNode {.cursor.} = ctx.nodeAt(ctx.choices[top].aNode)
        node = altNode.alternatives[idx]
        if idx + 1 >= altNode.alternatives.len:
          ctx.altCheckDrop(top)
          ctx.choicesLen = top
        else:
          ctx.choices[top].aIdx = int32(idx + 1)
        mode = mMatch
      of chAltHinted:
        # As ``chAlt``, but a branch is only tried when the hints admit it.
        # ``aIdx`` is the next raw alternative index left untried, and the
        # filter runs here rather than at the push; backtracking has put
        # ``subjectEnd`` back by now, so it answers as it would have there
        # (``nextAltBranch``).  Telling the two kinds apart is what keeps an
        # unhinted alternation at exactly its old cost -- the case dispatch
        # already had to happen.
        ctx.altCheckPop(top)
        ctx.pos = ctx.choices[top].aPos
        ctx.keepStart = ctx.choices[top].aKeepStart
        ctx.framesLen = ctx.choices[top].aFramesLen
        cont = ctx.choices[top].aCont
        let altNode {.cursor.} = ctx.nodeAt(ctx.choices[top].aNode)
        # ``pos`` was just restored to the alternation's own position, so the
        # byte the hints read is the one in front of the matcher here.
        let hasByte = ctx.pos < ctx.subjectEnd
        let b =
          if hasByte:
            ctx.subject[ctx.pos].uint8
          else:
            0'u8
        let nxt = nextAltBranch(ctx, altNode, int(ctx.choices[top].aIdx), b, hasByte)
        if nxt < 0:
          # No untried branch can start here: drop the choice and keep
          # failing, as ``chAlt`` does when its index runs out.
          ctx.altCheckDrop(top)
          ctx.choicesLen = top
          mode = mFail
        else:
          if nxt + 1 >= altNode.alternatives.len:
            ctx.altCheckDrop(top)
            ctx.choicesLen = top
          else:
            ctx.choices[top].aIdx = int32(nxt + 1)
          node = altNode.alternatives[nxt]
          mode = mMatch
      of chAltTrie:
        # As ``chAltHinted``, with the trie in place of the hints: the walk
        # runs again from ``aIdx``, so a branch is judged against the state at
        # hand.  ``rfIgnoreCase`` needs no second test -- ``altTrie`` is nil
        # for any pattern that could have switched it on since the entry (see
        # ``altTriesUsable``).
        ctx.altCheckPop(top)
        ctx.pos = ctx.choices[top].aPos
        ctx.keepStart = ctx.choices[top].aKeepStart
        ctx.framesLen = ctx.choices[top].aFramesLen
        cont = ctx.choices[top].aCont
        let altNode {.cursor.} = ctx.nodeAt(ctx.choices[top].aNode)
        let trie {.cursor.} = altNode.altTrie
        let pick = nextTrieBranch(ctx, trie, ctx.choices[top].aIdx)
        if pick.idx < 0:
          ctx.altCheckDrop(top)
          ctx.choicesLen = top
          mode = mFail
        else:
          chargeTrieBranch()
          if pick.idx + 1 < altNode.alternatives.len:
            ctx.choices[top].aIdx = pick.idx + 1
          else:
            ctx.altCheckDrop(top)
            ctx.choicesLen = top
          ctx.pos = pick.endPos
          mode = mCont
      of chLeafVariant:
        ctx.pos = ctx.choices[top].lPos
        ctx.framesLen = ctx.choices[top].lFramesLen
        let leaf {.cursor.} = ctx.nodeAt(ctx.choices[top].lNode)
        var ways = ctx.choices[top].lWays
        let e = firstWayEnd(ways, leafVariantAdvance(ctx, leaf, v))
        if e < 0:
          ctx.choicesLen = top
          mode = mFail
        else:
          cont = ctx.choices[top].lCont
          if ways == 0:
            ctx.choicesLen = top
          else:
            ctx.choices[top].lWays = ways
          ctx.pos = e
          mode = mCont
      of chSimpleRepeat:
        # Hand one repetition back; scalars first since downstream may change them.
        let count = ctx.choices[top].srCount
        restoreScalars(ctx, ctx.choices[top].srScalars)
        let minRep = ctx.choices[top].srMinRep
        var back = count - 1
        if back >= minRep and ctx.choices[top].srFollow >= 0:
          # Skip the give-backs the continuation's first byte rules out.
          back = retreatToFollowByte(ctx, top, back, minRep)
        if back < minRep:
          ctx.repLen = int(ctx.choices[top].srPosOff)
          ctx.choicesLen = top
          mode = mFail
        else:
          let posOff = int(ctx.choices[top].srPosOff)
          let runCount = ctx.choices[top].srRunCount
          ctx.choices[top].srCount = back
          if back <= runCount:
            # Inside the run, where a repetition is one byte wide: its end is
            # ``back`` bytes past the repeat's start, which ``restoreScalars``
            # has just put back in ``ctx.pos``. The run stored no position.
            ctx.pos += int(back)
            ctx.repLen = posOff
          else:
            let tail = int(back - runCount)
            ctx.pos = ctx.repPositions[posOff + tail - 1]
            ctx.repLen = posOff + tail
          ctx.framesLen = ctx.choices[top].srFramesLen
          cont = ctx.choices[top].srCont
          mode = mCont
      of chLazyScan:
        if lazyScanResume(ctx, top):
          cont = ctx.choices[top].lsCont
          mode = mCont
        else:
          ctx.choicesLen = top
          mode = mFail
      of chSeqRun:
        # Scalars first: the machine reads the repeat start from ``ctx.pos``.
        restoreScalars(ctx, ctx.choices[top].qrScalars)
        let seqNode {.cursor.} = ctx.nodeAt(ctx.choices[top].qrNode)
        let posOff = int(ctx.choices[top].qrPosOff)
        var iters = int(ctx.choices[top].qrIters)
        if ctx.seqRunAdvance(seqNode, ctx.choices[top].qrRegion, posOff, iters, true):
          ctx.choices[top].qrIters = int32(iters)
          ctx.framesLen = ctx.choices[top].qrFramesLen
          cont = ctx.choices[top].qrCont
          mode = mCont
        else:
          ctx.repLen = posOff
          ctx.choicesLen = top
          mode = mFail
      of chQuantGreedy:
        rollBackQuant(top)
        if ctx.choices[top].qcBody == ctx.leadRunBody and ctx.leadRunEnd < 0:
          # The lead repeat's multi-way leaf body.  Its first visit reaches
          # its continuation only through this pop.  Each iteration tries the
          # one-character way first ([runEndShared] admits classes whose
          # expansion ways take two, such as ``(?i)[a-zß]``), so the deepest
          # choice of the first visit sits where the one-character walk
          # ended, and nothing sits above it.  The first such pop is that
          # visit's deepest, a later visit's never, and its position is the
          # run end: a start the skip jumps reaches only what the first one
          # reached.
          ctx.leadRunEnd = ctx.pos
        ctx.framesLen = ctx.choices[top].qcFramesLen
        let count = ctx.choices[top].qcCount
        let minRep = ctx.choices[top].qcMinRep
        cont = ctx.choices[top].qcCont
        ctx.choicesLen = top
        # Stop repeating, try continuation.
        mode = if count >= minRep: mCont else: mFail
      of chQuantLazy:
        rollBackQuant(top)
        ctx.framesLen = ctx.choices[top].qcFramesLen
        let body {.cursor.} = ctx.nodeAt(ctx.choices[top].qcBody)
        let minRep = ctx.choices[top].qcMinRep
        let maxRep = ctx.choices[top].qcMaxRep
        let count = ctx.choices[top].qcCount
        let parent = ctx.choices[top].qcCont
        let phase = ctx.choices[top].qcPhase
        let pure = ctx.choices[top].qcPure
        ctx.choicesLen = top
        if phase == 0 and (maxRep < 0 or count < maxRep):
          var snap = NoCapOff
          if pure:
            ctx.pushChoice Choice(
              kind: chUndoScalars,
              uzFramesLen: ctx.framesLen.int32,
              uzScalars: saveScalars(ctx),
            )
          else:
            let saved = save(ctx)
            snap = saved.capOff
            ctx.pushChoice Choice(
              kind: chUndoState, usFramesLen: ctx.framesLen.int32, usSaved: saved
            )
          cont = pushFrame(
            ctx,
            Frame(
              kind: ckQuantLazyMore,
              parent: parent,
              qBody: body.id,
              qMinRep: minRep,
              qMaxRep: maxRep,
              qCount: count,
              qPure: pure,
              qSnap: snap,
              qSavedPos: ctx.pos,
            ),
          )
          node = body
          mode = mMatch
        else:
          mode = mFail
      of chUndoState:
        restore(ctx, ctx.choices[top].usSaved)
        ctx.framesLen = ctx.choices[top].usFramesLen
        ctx.choicesLen = top
        mode = mFail
      of chUndoSparse:
        restoreScalars(ctx, ctx.choices[top].upScalars)
        let undoOff = int(ctx.choices[top].upUndoOff)
        var i = ctx.capUndosLen
        while i > undoOff:
          dec i
          ctx.captures[int(ctx.capUndos[i].cuIdx)] = ctx.capUndos[i].cuSpan
        ctx.capUndosLen = undoOff
        ctx.framesLen = ctx.choices[top].upFramesLen
        ctx.choicesLen = top
        mode = mFail
      of chUndoScalars:
        restoreScalars(ctx, ctx.choices[top].uzScalars)
        ctx.framesLen = ctx.choices[top].uzFramesLen
        ctx.choicesLen = top
        mode = mFail
      of chUndoFlags:
        ctx.flags = ctx.choices[top].ufFlags
        ctx.choicesLen = top
        mode = mFail
      of chUndoFlagsGM:
        ctx.flags = ctx.choices[top].ugFlags
        ctx.graphemeMode = ctx.choices[top].ugGM
        ctx.choicesLen = top
        mode = mFail
      of chUndoCapture:
        let myDepth = int(ctx.choices[top].ucMyDepth)
        ctx.captures[int(ctx.choices[top].ucCapIdx)] = ctx.choices[top].ucSavedCap
        ctx.flags = ctx.choices[top].ucFlags
        # One test for both rare restores, as ``trackCloses`` is for the writes.
        if myDepth != -1:
          ctx.undoCloseRecords(top)
        ctx.choicesLen = top
        mode = mFail
      of chUndoAbsentEnd:
        ctx.absentEnd = ctx.choices[top].useAbsentPos
        ctx.choicesLen = top
        mode = mFail
      of chWidenAbsentEnd:
        ctx.absentEnd = ctx.choices[top].wsSavedEnd
        ctx.choicesLen = top
        mode = mFail
      of chAbsentFunc:
        # Retry the continuation with the next shorter end position.
        # The chain end before the last one: [absentFuncPrevEnd] spelled
        # out, as a call here costs patterns with no absent function.
        let startPos = ctx.choices[top].afStart
        let tried = ctx.choices[top].afTry
        var tryPos = tried - 1
        if ctx.choices[top].afClean:
          while tryPos > startPos and (ctx.subject[tryPos].ord and 0xC0) == 0x80:
            dec tryPos
        elif tryPos >= startPos:
          tryPos = startPos
          while true:
            let next = tryPos + encLen(ctx.subject[tryPos].uint8)
            if next >= tried:
              break
            tryPos = next
        if tryPos < startPos:
          ctx.pos = startPos
          ctx.choicesLen = top
          mode = mFail
        else:
          ctx.choices[top].afTry = tryPos
          ctx.pos = tryPos
          ctx.framesLen = ctx.choices[top].afFramesLen
          cont = ctx.choices[top].afCont
          mode = mCont
      of chUndoPos:
        ctx.pos = ctx.choices[top].upPos
        ctx.choicesLen = top
        mode = mFail
      of chSubexpScope:
        dec ctx.recursionDepth
        let sci = int(ctx.choices[top].ssCapIdx)
        if sci >= 0 and sci < ctx.groupRecursionDepth.len:
          dec ctx.groupRecursionDepth[sci]
        ctx.flags = ctx.choices[top].ssFlags
        ctx.choicesLen = top
        mode = mFail
      of chLookbehindAlt:
        let kCont = ctx.choices[top].lbaCont
        let kFramesLen = ctx.choices[top].lbaFramesLen
        if lookbehindAltNext(ctx, top):
          cont = kCont
          ctx.framesLen = kFramesLen
          mode = mCont
        else:
          mode = mFail
      of chUndoCallout:
        let n {.cursor.} = ctx.nodeAt(ctx.choices[top].ucoNode)
        let tag =
          case n.kind
          of nkCalloutMax: n.maxTag
          of nkCalloutCount: n.countTag
          else: ""
        if ctx.choices[top].ucoExisted:
          ctx.calloutCounters[tag] = ctx.choices[top].ucoPrev
        else:
          ctx.calloutCounters.del(tag)
        ctx.choicesLen = top
        mode = mFail
      of chSubexpReturn:
        inc ctx.recursionDepth
        ctx.flags = ctx.choices[top].srFlags
        ctx.choicesLen = top
        mode = mFail

template pastAsciiEnd(ctx: MatchContext, body: Node): int =
  ## The end of a single-way class or type ``body`` at a byte past ASCII at
  ## ``ctx.pos``, or -1, as ``leafAnswer`` finds it without its dispatch.
  if body.kind == nkCharClass:
    if body.solePropOk:
      solePropCharEnd(ctx, body)
    else:
      classAdvance(ctx, body, 0)
  else:
    charTypeAdvance(ctx, body.charType)

proc wideLeafHolds*(node: Node, code: int32, byteLen: int, flags: RegexFlags): bool =
  ## Whether a runnable single-way class or type ``node`` takes, under
  ## ``flags``, a well-formed character of two or three bytes, ``byteLen``,
  ## whose code point ``code`` is U+0080 or above: [pastAsciiEnd]'s answer
  ## there, read without a context, for ``api``'s scan to fill a
  ## [WideMemo] with.  Outside release builds the scan checks each answer
  ## against [pastAsciiEnd] ([checkWideLeafHolds]), and the memo's readers
  ## check what they read.
  if node.kind == nkCharClass:
    let r = Rune(code)
    var anyMatch = false
    if node.solePropOk:
      anyMatch =
        matchUnicodeProp(r, node.atoms[0].prop, flags) ==
        (node.atoms[0].kind == ccUnicodeProp)
    else:
      for atom in node.atoms:
        if node.bracketClass and matchCcAtomWithFold(r, atom, flags):
          anyMatch = true
          break
        elif not node.bracketClass and matchCcAtom(r, atom, flags):
          anyMatch = true
          break
    return anyMatch != node.negated
  let classifiable = codeIsClassifiable(code, byteLen)
  let r = Rune(code)
  case node.charType
  of ctDot:
    rfMultiLine in flags or not (classifiable and code == 0x0A)
  of ctNotNewline:
    not (classifiable and code == 0x0A)
  of ctWord:
    isWordChar(r, rfAsciiWord in flags or rfAsciiPosix in flags)
  of ctNotWord:
    not isWordChar(r, rfAsciiWord in flags or rfAsciiPosix in flags)
  of ctDigit:
    classifiable and isDigitChar(r, rfAsciiDigit in flags or rfAsciiPosix in flags)
  of ctNotDigit:
    not (
      classifiable and isDigitChar(r, rfAsciiDigit in flags or rfAsciiPosix in flags)
    )
  of ctSpace:
    classifiable and isSpaceChar(r, rfAsciiSpace in flags or rfAsciiPosix in flags)
  of ctNotSpace:
    not (
      classifiable and isSpaceChar(r, rfAsciiSpace in flags or rfAsciiPosix in flags)
    )
  of ctHexDigit:
    classifiable and isHexDigitChar(r)
  of ctNotHexDigit:
    not (classifiable and isHexDigitChar(r))
  of ctAnyChar:
    true
  of ctNewlineSeq, ctGraphemeCluster:
    false # not runnable

when not defined(release):
  proc checkWideLeafHolds*(
      node: Node, subject: string, p: int, flags: RegexFlags, held: bool
  ) =
    ## Asserts [wideLeafHolds]'s answer ``held`` on the character at ``p``
    ## is [pastAsciiEnd]'s, read through a context of its own with no gates:
    ## ``api``'s scan fills the memo from it, and an entry the engine never
    ## reads back would otherwise go unchecked.
    let ctx = MatchContext()
    ctx.subject = toSubject(subject)
    ctx.absentEnd = subject.len
    ctx.lookLimit = subject.len
    ctx.flags = flags
    ctx.boundFlags = flags
    ctx.pos = p
    doAssert (pastAsciiEnd(ctx, node) >= 0) == held,
      "wideLeafHolds disagrees with the leaf at byte " & $p

const WideMemoAfter* = 32'i32
  ## Runs and lead tests past ASCII a leaf answers the long way before its
  ## [WideMemo] is made.  Compiling a pattern and searching one line of
  ## about 30 characters of CJK text cost +8.8% ``Ir`` with the memo made at
  ## once (its pages); a long subject is past this within its first lines.

proc wideMemoFor(ctx: MatchContext, body: Node): ptr WideMemoObj =
  ## ``body``'s [WideMemo], or ``nil``: before ``WideMemoAfter`` asks, where
  ## its gate is not to be read (flags off the bound ones), or where its
  ## answer on a character does not follow from the code point (``\X``
  ## reads a cluster).  Borrowed from the gate, which holds it as long as the
  ## bound pattern lives: as a ``ref`` the result cost a reference count each
  ## way per run.
  if ctx.gates == nil or ctx.flags != ctx.boundFlags or
      (body.kind == nkCharType and body.charType == ctGraphemeCluster):
    return nil
  let gate = ctx.gateAt(body.id)
  if not askWideMemo(gate, WideMemoAfter):
    return nil
  cast[ptr WideMemoObj](gate.wide)

template wideEnd(ctx: MatchContext, body: Node, memo: ptr WideMemoObj): int =
  ## [pastAsciiEnd] at ``ctx.pos``, before ``ctx.subjectEnd``, read from
  ## ``memo`` for a character of two or three bytes whose code point it has
  ## met, and recorded there the first time; a character of four bytes, a
  ## stray byte and an overlong form below U+0080 go the long way every
  ## time, as does everything when ``memo`` is ``nil``.  One expansion of
  ## [pastAsciiEnd]: with one for the memo's first answer and another for
  ## the rest, gcc stopped putting [solePropCharEnd] in line.
  var n = -2 # -2: not answered yet
  var row: ptr WideRow = nil
  var bit = 0'u64
  let p = ctx.pos
  let b0 = ctx.subject[p].uint8
  if memo != nil and b0 >= 0xC0'u8 and b0 < 0xF0'u8:
    # Decoded as ``decodeAt`` does, continuation bytes unchecked; the long
    # way gives the same character the same answer.
    let w = if b0 < 0xE0'u8: 2 else: 3
    if p + w <= ctx.subjectEnd:
      let code =
        if w == 2:
          (int(b0 and 0x1F'u8) shl 6) or int(ctx.subject[p + 1].uint8 and 0x3F'u8)
        else:
          (int(b0 and 0x0F'u8) shl 12) or
            (int(ctx.subject[p + 1].uint8 and 0x3F'u8) shl 6) or
            int(ctx.subject[p + 2].uint8 and 0x3F'u8)
      if code >= 0x80:
        let page = widePage(memo, code)
        if page[].len == 0:
          allocWidePage(page[])
        row = wideRow(page, code)
        bit = wideBit(code)
        if (row.known and bit) != 0:
          n =
            if (row.held and bit) != 0:
              p + w
            else:
              -1
          when not defined(release):
            doAssert n == pastAsciiEnd(ctx, body),
              "a WideMemo answer the leaf no longer gives"
  if n == -2:
    n = pastAsciiEnd(ctx, body)
    if row != nil:
      when not defined(release):
        doAssert n < 0 or n == p + encLen(b0),
          "a character past ASCII of another length"
      row.known = row.known or bit
      if n >= 0:
        row.held = row.held or bit
  n

proc leadWideEnd(ctx: MatchContext, node: Node): int {.gcsafe, noinline.} =
  ## [leadLeafEnd] of a class at a byte 0xC0 or above, stray leads
  ## (0xF5..0xFF, one byte to ``encLen``) included: those, like four-byte
  ## characters, answer the long way.  Through ``node``'s [WideMemo]
  ## ([wideEnd]), the one a run of it fills: the search tests a lead leaf at
  ## every start, the run tests it again.
  ## Out of line: the starts at an ASCII byte do not pay for it.  The memo
  ## bound first: [wideEnd] reads its argument twice, and the call passed
  ## in its place cost ``\p{Han}+`` +8.8% ``Ir``.
  let memo = wideMemoFor(ctx, node)
  wideEnd(ctx, node, memo)

proc runPastAscii(
    ctx: MatchContext, body: Node, accept: set[uint8], qmax: int, count0: int
): int {.noinline.} =
  ## [leafRepeatRun]'s run from a byte past ASCII at ``ctx.pos``: each
  ## character past ASCII one repetition as ``leafAnswer`` runs it, without
  ## its dispatch, and each ASCII stretch a run as [leafRunSpan] takes it.
  ## The repetitions, ``count0`` on entry, so far; negated and less one
  ## when a repetition failed, its step charged, and as they are at the
  ## end, ``qmax`` or the budget, which the caller's loop answers.  Out of
  ## line, and with nothing passed back by address:
  ## in [soleRunAnswer] the loop cost the ASCII class bench items +1.7..+4.9%
  ## ``Ir``.  A single-way class has the plain way alone (``classFoldsApply``
  ## does not hold), and the only kinds a byte set decides are classes and
  ## types.
  ## Characters past ASCII through ``body``'s [WideMemo] ([wideEnd]).
  var count = count0
  let memo = wideMemoFor(ctx, body)
  while true:
    # Characters past ASCII, back to a run at an ASCII byte; the end and
    # ``qmax`` are the run's to find.
    while true:
      inc ctx.steps
      if ctx.steps > ctx.stepLimit:
        raise newException(RegexLimitError, "match step limit exceeded")
      let n = wideEnd(ctx, body, memo)
      if n < 0:
        return -count - 1
      ctx.pos = n
      inc count
      if n >= ctx.subjectEnd or ctx.subject[n].uint8 < 0x80 or
          (qmax >= 0 and count >= qmax):
        break
    let limit = ctx.leafRunLimit(
      if qmax < 0:
        qmax
      else:
        qmax - count
    )
    let e = leafRunEnd(ctx, accept, limit)
    let span = e - ctx.pos
    count += span
    ctx.pos = e
    var refused = false
    if e < limit and ctx.subject[e].uint8 < 0x80:
      # As in [leafRepeatRun]: the refused byte's repetition is charged.
      ctx.steps += span + 1
      refused = true
    else:
      ctx.steps += span
    if ctx.steps > ctx.stepLimit:
      raise newException(RegexLimitError, "match step limit exceeded")
    if refused:
      return -count - 1
    if e == limit:
      return count

const DotRunBytes = AllAsciiBytes - {uint8('\n')}
  ## The ASCII bytes ``.`` takes without ``(?m)``.

template soleRunSkips(body: Node): bool =
  ## Whether a single-way leaf reads one character a repetition, so that a
  ## run of it from a start inside an earlier run is that run's tail.  A
  ## grapheme cluster can split differently from inside.  A string could
  ## line up differently too; no parsed pattern makes one the body of a root
  ## repeat (``(?:aab){2}`` parses to the string itself, ``(?:aab){2,}``
  ## keeps the group), so its exclusion is defensive.
  body.kind != nkString and
    not (body.kind == nkCharType and body.charType == ctGraphemeCluster)

template leafRepeatRun(
    ctx: MatchContext, node: Node, count: var int, sole: static bool = false
): bool =
  ## A greedy or possessive repeat of a single-way leaf, run as its first
  ## answer, the longest: true with ``ctx.pos`` past it and ``count`` its
  ## repetitions, or false with ``ctx.pos`` back where it began.  The same
  ## steps as ``runMachine``'s repeat arms: one for the repeat, one per
  ## repetition, one for the repetition that fails unless ``qmax`` stopped
  ## the run.  Shared by
  ## [soleRunAnswer] (``sole``) and [concatAnswer].  With ``sole`` a run
  ## short of ``quantMin`` also records its end in ``ctx.leadRunEnd`` for the
  ## search to jump to, which holds only when the repeat is the whole pattern.
  block:
    let body {.cursor.} = node.quantBody
    inc ctx.steps
    if ctx.steps > ctx.stepLimit:
      raise newException(RegexLimitError, "match step limit exceeded")
    let qmax = node.quantMax
    let startPos = ctx.pos
    count = 0
    var stopped = false
    var accept: set[uint8]
    if leafRunAccepts(ctx, body, accept):
      # The run as [leafRunSpan] takes it, plus the early stop below.
      let limit = ctx.leafRunLimit(qmax)
      var e: int
      when sole:
        e = leafRunEnd(ctx, accept, limit)
      else:
        if body.kind == nkCharType and body.charType == ctDot and
            rfMultiLine notin ctx.flags and ctx.pos < limit:
          # ``.`` without ``(?m)`` takes every ASCII byte but a newline
          # (``DotRunBytes``): the run ends at the next newline or byte past
          # ASCII, found in blocks.  Not for [soleRunAnswer], where the test
          # alone cost the class items +1.3..+5% ``Ir``.
          when not defined(release):
            doAssert accept == DotRunBytes
          let q = findNewlineOrHigh(ctx.subject.data, ctx.pos, limit)
          e = if q < 0: limit else: q
        else:
          e = leafRunEnd(ctx, accept, limit)
      count = e - ctx.pos
      ctx.pos = e
      if e < limit and ctx.subject[e].uint8 < 0x80:
        # Stopped on an ASCII byte ``accept`` refuses, which the leaf's
        # own advance refuses too: charge the repetition that fails on it
        # without running it.
        ctx.steps += count + 1
        stopped = true
      else:
        ctx.steps += count
      # ``pos`` is undefined after a raise, here as in the machine, whose
      # run raises before moving it and whose repetitions after.
      if ctx.steps > ctx.stepLimit:
        raise newException(RegexLimitError, "match step limit exceeded")
      if e < limit and not stopped:
        # A byte past ASCII stopped the run.
        let c = runPastAscii(ctx, body, accept, qmax, count)
        if c < 0:
          stopped = true
          count = -c - 1
        else:
          count = c
    while not stopped and (qmax < 0 or count < qmax):
      let before = ctx.pos
      if not leafAnswer(ctx, body):
        break
      if ctx.pos == before:
        break # zero-width: a single-way leaf cannot vary, so stop
      inc count
    if ctx.leadRunEnd < 0 and node.id == ctx.leadRun:
      ctx.leadRunEnd = ctx.pos
    if count < node.quantMin:
      when sole:
        # The whole pattern is this repeat, so it failed by running out of
        # characters before ``quantMin``.  A start inside the run reads one
        # character a repetition (``soleRunSkips``) and stops where this run
        # did, with fewer: it fails too, so the search may jump to the end,
        # as past a refuted ``leadRun``.  An unbounded repeat that is a
        # ``leadRun`` has set it above; one that is not (``\R+``, which
        # ``leadSimpleRepeat`` refuses) sets it here, as a bounded one does.
        if ctx.leadRunEnd < 0 and soleRunSkips(body):
          ctx.leadRunEnd = ctx.pos
      ctx.pos = startPos
      false
    else:
      true

proc soleRunAnswer(ctx: MatchContext, node: Node): bool =
  ## ``matchWithCont`` for a greedy repeat of a single-way leaf under
  ## ``TrueCont``.  Out of line: as an arm in ``matchWithCont`` it cost the
  ## other bench items +0.4..+6% Ir (notes/BENCH_SLOW_ITEMS.md).
  # A greedy repeat of a single-way leaf: with nothing after it, its first
  # answer, the longest run, is the answer, so no choice is left behind.
  var count: int
  leafRepeatRun(ctx, node, count, sole = true)

proc concatRepEnds(
    ctx: MatchContext, body: Node, repStart, repCount: int
): int {.noinline.} =
  ## The ends of a greedy run [leafRepeatRun] took from ``repStart``, one per
  ## repetition, in ``ctx.repPositions`` from the returned offset: entry
  ## ``k`` ends repetition ``k + 1``.  For [concatAnswer] to hand
  ## repetitions back from a run that went past one byte a repetition.  The
  ## same ends the machine's repeat arm stores, read again without steps: a
  ## byte the body's set decides is one repetition, a class's or type's
  ## character past ASCII its end as the run read it ([wideEnd], through the
  ## same [WideMemo]), any other position its single way's end
  ## ([leadLeafEnd]).  A byte position is not enough, as a lead byte
  ## declares how many bytes its character takes, ASCII or not.  With
  ## [leadLeafEnd] past ASCII the second read decoded every character the
  ## run had read from the memo: on CJK text ``\p{L}+x`` cost +20% ``Ir``,
  ## ``.+z`` +15%.  A release build trusts the ends to agree with the run's;
  ## the test "a give-back reads the ends the run read" holds [wideEnd] and
  ## [pastAsciiEnd] to [leadLeafEnd]'s.
  let off = ctx.repLen
  ensureRepCap(ctx, off + repCount)
  var acc: set[uint8]
  let sets = leafRunAccepts(ctx, body, acc)
  let saved = ctx.pos
  let wide = body.kind in {nkCharClass, nkCharType}
  let memo =
    if wide:
      wideMemoFor(ctx, body)
    else:
      nil
  var p = repStart
  for k in 0 ..< repCount:
    if sets and ctx.subject[p].uint8 < 0x80:
      inc p
    elif wide and ctx.subject[p].uint8 >= 0x80:
      ctx.pos = p
      p = wideEnd(ctx, body, memo)
    else:
      ctx.pos = p
      p = leadLeafEnd(ctx, body)
      when not defined(release):
        doAssert p > ctx.pos, "a repetition the run took does not match again"
    ctx.repPositions[off + k] = p
  ctx.pos = saved
  off

template concatAnswerIn(ctx: MatchContext, node: Node, wrapped: static bool): bool =
  ## ``matchWithCont`` under ``TrueCont`` for a sequence ``markConcatAnswer``
  ## raised ``concatAnswer`` on, item by item as the machine runs it, with
  ## the same steps: one for the sequence, then each item's.  Every item
  ## answers in place, and at most one leaves a choice: a greedy repeat, or
  ## a lazy one.  A failure after it hands back a repetition or takes one
  ## more, as the machine's ``chSimpleRepeat`` and ``chLazyScan`` do, and
  ## runs the items after it again.  A greedy run that went past one byte a
  ## repetition stored no ends to hand back, so they are read again
  ## ([concatRepEnds]) the first time one is needed.
  ##
  ## An item inside groups and a capture ([concatItem]) is charged a step a
  ## wrapper, as the machine enters each, and its span is written once the
  ## item answers; the choice's again after each give-back or extra
  ## repetition.  Nothing reads it before the match ends, so no undo.
  let startPos = ctx.pos
  inc ctx.steps
  if ctx.steps > ctx.stepLimit:
    raise newException(RegexLimitError, "match step limit exceeded")
  let n = node.children.len
  var choice = -1 ## The item that left a choice, or -1.
  var repStart, repCount = 0 ## Where its repetitions began, and how many.
  var choiceEnd = 0 ## Where the choice's repetitions end.
  var ends = -1 ## Where [concatRepEnds] put a greedy choice's ends, once read.
  when wrapped:
    var choiceCap = -1 ## The capture slot around the choice, or -1.
    var choiceItem {.cursor.}: Node = nil ## The choice's repeat, past its wrappers.
  template capWrite(slot, first, last: int) =
    # A set slot was noted when it was written since the attempt's clear
    # (``capDirtyLen``), so only an unset one is noted: a choice handing
    # back many times does not run the list past ``CapDirtyMax``.
    when not defined(release):
      assert not ctx.trackCloses and not ctx.regex[].opensUnset(slot)
    if ctx.captures[slot].a < 0:
      ctx.noteCapWrite(slot)
    ctx.captures[slot] = span(first, last)

  var i = 0
  while i < n:
    when wrapped:
      var child {.cursor.} = node.children[i]
      var cap = -1
      when not defined(release):
        var wraps = 0
      # The wrappers [concatItem] let through, read here without its checks
      # (``markConcatAnswer`` ran them) and without a ``ref`` to hand back.
      while true:
        case child.kind
        of nkGroup:
          child = child.groupBody
        of nkCapture:
          when not defined(release):
            assert cap < 0
          cap = child.captureIndex + 1
          child = child.captureBody
        of nkNamedCapture:
          when not defined(release):
            assert cap < 0
          cap = child.namedCaptureIndex + 1
          child = child.namedCaptureBody
        else:
          break
        when not defined(release):
          inc wraps
        inc ctx.steps
        if ctx.steps > ctx.stepLimit:
          raise newException(RegexLimitError, "match step limit exceeded")
      when not defined(release):
        # The items ``markConcatAnswer`` admits inside a wrapper: a kind
        # [concatItem] learns to step through must be added above too.
        assert wraps == 0 or
          child.kind in
          {nkString, nkLiteral, nkEscapedLiteral, nkCharClass, nkCharType, nkQuantifier}
      let itemStart = ctx.pos
    else:
      let child {.cursor.} = node.children[i]
    var ok: bool
    case child.kind
    of nkAnchor:
      # ``runMachine``'s ``nkAnchor`` arm, for ``ConcatAnswerAnchors``.
      inc ctx.steps
      if ctx.steps > ctx.stepLimit:
        raise newException(RegexLimitError, "match step limit exceeded")
      ok =
        case child.anchor
        of akWordBoundary:
          matchWordBoundary(ctx)
        of akNotWordBoundary:
          not (matchWordBoundary(ctx) or ctx.cut and atCut(ctx))
        else:
          anchorHolds(ctx, child.anchor)
    of nkLookaround:
      # The leaf-body arms of ``lkAhead`` and ``lkNegAhead``.
      inc ctx.steps
      if ctx.steps > ctx.stepLimit:
        raise newException(RegexLimitError, "match step limit exceeded")
      ok = leafBodyMatchesHere(ctx, child.lookBody) == (child.lookKind == lkAhead)
    of nkQuantifier:
      if child.quantKind == qkLazy:
        # ``runMachine``'s scanned ``qkLazy`` arm: the repeat's step, the
        # mandatory repetitions, then on to where the next leaf matches.
        inc ctx.steps
        if ctx.steps > ctx.stepLimit:
          raise newException(RegexLimitError, "match step limit exceeded")
        let body {.cursor.} = child.quantBody
        repStart = ctx.pos
        repCount = 0
        ok = true
        while repCount < child.quantMin:
          let before = ctx.pos
          if not leafAnswer(ctx, body) or ctx.pos == before:
            ok = false
            break
          inc repCount
        if ok:
          ok = lazyScanAdvance(ctx, body, child.quantNextLeaf, repCount, child.quantMax)
        if ok:
          choice = i
      elif choice >= 0:
        # After the choice (which is never run again itself): a possessive
        # repeat, or a greedy one ending the pattern, whose longest run is
        # its only answer (nothing after a last item can refuse it), so it
        # leaves the choice's count alone.
        var count: int
        ok = leafRepeatRun(ctx, child, count)
      else:
        repStart = ctx.pos
        ok = leafRepeatRun(ctx, child, repCount)
        if ok and child.quantKind == qkGreedy and repCount > child.quantMin:
          choice = i
    else:
      ok = leafAnswer(ctx, child)
    if ok:
      when wrapped:
        if cap >= 0:
          capWrite(cap, itemStart, ctx.pos)
      if i == choice:
        choiceEnd = ctx.pos
        when wrapped:
          choiceCap = cap
          choiceItem = child
      inc i
      continue
    if choice < 0:
      ctx.pos = startPos
      return false
    # Back into the choice, then the items after it again.
    let rep {.cursor.} = (when wrapped: choiceItem else: node.children[choice])
    if rep.quantKind == qkLazy:
      # ``lazyScanResume``: one more repetition, then on to the next leaf.
      ctx.pos = choiceEnd
      let body {.cursor.} = rep.quantBody
      ok = false
      if rep.quantMax < 0 or repCount < rep.quantMax:
        let before = ctx.pos
        if leafAnswer(ctx, body) and ctx.pos != before:
          inc repCount
          ok = lazyScanAdvance(ctx, body, rep.quantNextLeaf, repCount, rep.quantMax)
      if not ok:
        ctx.pos = startPos
        return false
    else:
      # ``chSimpleRepeat`` with ``retreatToFollowByte``: the last give-back
      # at or above the minimum the follow byte allows.
      let minRep = rep.quantMin
      let follow = rep.quantFollowByte
      var back = repCount - 1
      if follow >= FollowSetBase:
        (back, ends) = concatRetreatToSet(
          ctx, rep, back, repStart, choiceEnd - repStart == repCount, ends
        )
        if back < minRep:
          ctx.pos = startPos
          return false
      elif choiceEnd - repStart == repCount:
        # One byte a repetition: repetition ``k`` ends ``k`` bytes in.
        if follow >= 0 and back >= minRep:
          let q = rfindByte(
            ctx.subject.data, repStart + minRep, repStart + back + 1, char(follow)
          )
          back = (if q < 0: minRep - 1 else: q - repStart)
        if back < minRep:
          ctx.pos = startPos
          return false
        ctx.pos = repStart + back
      else:
        if ends < 0:
          ends = concatRepEnds(ctx, rep.quantBody, repStart, repCount)
        template endOf(k: int): int =
          (if k == 0: repStart else: ctx.repPositions[ends + k - 1])

        if follow >= 0:
          while back >= minRep and ctx.subject[endOf(back)] != char(follow):
            dec back
        if back < minRep:
          ctx.pos = startPos
          return false
        ctx.pos = endOf(back)
      repCount = back
    choiceEnd = ctx.pos
    when wrapped:
      if choiceCap >= 0:
        capWrite(choiceCap, repStart, ctx.pos)
    i = choice + 1
  true

proc concatRetreatToSet(
    ctx: MatchContext, rep: Node, back, repStart: int, oneByte: bool, ends: int
): (int, int) {.noinline.} =
  ## [concatAnswerIn]'s give-back for a repeat whose follow names a
  ## [FollowSet]: the last repetition at or below ``back``, and at or above
  ## the minimum, whose end holds a byte of the set, as [retreatToFollowSet]
  ## reads it, so the two skip the same give-backs.  Puts ``ctx.pos`` at its
  ## end, or returns less than the minimum and leaves it.  ``oneByte`` says
  ## every repetition is one byte wide; otherwise ``ends`` locates them,
  ## worked out here the first time and returned beside the answer.  Out of
  ## line, and ``ends`` by value: inlined, or with ``ends`` a ``var`` the
  ## caller must keep in memory, every ``concatAnswer`` call paid 5-8
  ## instructions more.
  let minRep = rep.quantMin
  let fs = followSetAt(ctx.regex, rep.quantFollowByte)
  var back = back
  var ends = ends
  if oneByte:
    if fs != nil and back >= minRep:
      let q = rfindAnyByte(
        ctx.subject.data, repStart + minRep, repStart + back + 1, fs.bytes, fs.scan
      )
      back = (if q < 0: minRep - 1 else: q - repStart)
    if back >= minRep:
      ctx.pos = repStart + back
  else:
    if ends < 0:
      ends = concatRepEnds(ctx, rep.quantBody, repStart, back + 1)
    template endOf(k: int): int =
      (if k == 0: repStart else: ctx.repPositions[ends + k - 1])

    if fs != nil:
      while back >= minRep and uint8(ctx.subject[endOf(back)]) notin fs.bytes:
        dec back
    if back >= minRep:
      ctx.pos = endOf(back)
  (back, ends)

proc concatAnswerWrapped(ctx: MatchContext, node: Node): bool =
  ## [concatAnswerIn] for a sequence with an item in a wrapper
  ## (``Node.concatWrapped``).  Out of line, as [soleRunAnswer].
  concatAnswerIn(ctx, node, true)

proc concatAnswer(ctx: MatchContext, node: Node): bool =
  ## [concatAnswerIn] for a sequence with no wrapper, which reads none.  Out
  ## of line, as [soleRunAnswer].
  concatAnswerIn(ctx, node, false)

proc matchWithCont(ctx: MatchContext, node: Node, cont: ContId): bool =
  ## Match ``node``, then run ``cont``. Leaves answer here so possessive,
  ## atomic, and simple-repeat bodies cost one small frame per repetition.
  # Leaf under ``TrueCont`` is the whole answer; no loop bookkeeping applies.
  if cont == TrueCont:
    case node.kind
    of LeafKinds:
      return leafAnswer(ctx, node)
    else:
      discard
  runMachine(ctx, node, cont)

proc runContFromMachine(ctx: MatchContext, cont: ContId): bool =
  ## Run a continuation chain in the loop (for delegated quantifier frames).
  runMachine(ctx, nil, cont, mCont)

{.pop.} # overflowChecks: off — see the matching {.push.} above

proc newMatchContext*(maxCapCount: int = 0): MatchContext =
  ## Allocate a reusable matcher scratch buffer.  Pre-sizing ``maxCapCount``
  ## avoids reallocation when the first regex has that many capture groups
  ## (default 0 means "grow on first use").
  result = MatchContext()
  # ``resetForRegex`` overwrites these; default to unlimited so a context used
  # before a reset cannot trip the step limit.
  result.stepLimit = int.high
  result.attemptStepLimit = int.high
  if maxCapCount > 0:
    result.captures = newSeq[Span](maxCapCount + 1)
    # ``newSeq`` zero-fills, and ``Span(0, 0)`` is not ``UnsetSpan``.
    result.capDirtyLen = CapDirtyAll
    result.groupRecursionDepth = newSeq[int](maxCapCount)
    result.captureStacks = newSeq[seq[Span]](maxCapCount)

proc forgetRegion*(ctx: MatchContext) {.inline.} =
  ## Drop the region memo, as a search without the ``sameSubject`` promise
  ## does.  For a call on ``ctx`` that answers without a search: the caller
  ## may have changed the buffer in place since the memo was written, and a
  ## later promised call would otherwise read the old one.
  ctx.seqRegionEnd = -1

proc scratchCaps*(ctx: MatchContext): tuple[frames, choices, repPositions: int] =
  ## Buffer sizes (not live lengths); observe the release policy.
  (ctx.frames.len, ctx.choices.len, ctx.repPositions.len)

proc stepsUsed*(ctx: MatchContext): int =
  ## Steps charged by the last search, including the one that raised. For
  ## tests reading how much work a limit let through; a reset clears it.  An
  ## attempt run again ([stepLimitLagged]) is charged once.  A ``scanNext``
  ## call answered without a search charges nothing and leaves it as it was.
  ctx.steps

proc stepReruns*(ctx: MatchContext): int =
  ## Attempts run again under a caught-up step limit, over ``ctx``'s life.
  ## For tests that need a rerun to have happened, not only its answer.
  ctx.rerunCount

proc releaseScratch(ctx: MatchContext) =
  ## Hand back scratch buffers grown past their keep marks.
  if ctx.capSaves.len > CapSavesKeep:
    ctx.capSaves = newSeqOfCap[Span](CapSavesKeep)
    ctx.capSavesLen = 0
  if ctx.frames.len > FramesKeep:
    ctx.frames = newSeq[Frame](FramesKeep)
    ctx.framesLen = 0
  if ctx.choices.len > ChoicesKeep:
    ctx.choices = newSeq[Choice](ChoicesKeep)
    ctx.choicesLen = 0
  if ctx.capUndosHigh > CapUndosKeep:
    ctx.capUndos = newSeq[CapUndo](CapUndosKeep)
    ctx.capUndosLen = 0
    ctx.capUndosHigh = 0
  if ctx.repPositions.len > RepPositionsKeep:
    ctx.repPositions = newSeq[int](RepPositionsKeep)
    ctx.repLen = 0
  ctx.scratchQuiet = 0

proc noteScratchUsage(ctx: MatchContext) =
  ## Release oversized scratch buffers after several small searches in a row.
  ## ``choicesPeak`` stands in for frames (they grow together); ``repPeak``,
  ## ``capSavesPeak`` and ``capUndosPeak`` have their own marks, since a
  ## simple repeat pushes no choice and a wide snapshot pushes only one.
  ## Also resets live lengths left behind by ``RegexLimitError``.
  if ctx.capSavesPeak > CapSavesKeep or ctx.choicesPeak > ChoicesKeep or
      ctx.repPeak > RepPositionsKeep or ctx.capUndosPeak > CapUndosKeep:
    ctx.scratchQuiet = 0
    ctx.capUndosHigh = max(ctx.capUndosHigh, ctx.capUndosPeak)
  else:
    inc ctx.scratchQuiet
    if ctx.scratchQuiet >= ScratchQuietRuns:
      releaseScratch(ctx)
  ctx.capSavesPeak = 0
  ctx.capUndosPeak = 0
  ctx.choicesPeak = 0
  ctx.repPeak = 0
  # The search this was called for leaves its peaks for the next call.
  ctx.scratchUnread = true

proc noteCandidateScan*(ctx: MatchContext) {.inline.} =
  ## [noteScratchUsage] for a ``candidate`` scan, which runs no attempt and so
  ## grows no buffer: counted as a quiet run, so a context used only for
  ## candidate scans still hands back what an earlier search grew.  Only the
  ## first scan after a search reads the peaks it left; the rest count.
  if ctx.scratchUnread:
    noteScratchUsage(ctx)
    ctx.scratchUnread = false
  else:
    inc ctx.scratchQuiet
    if ctx.scratchQuiet >= ScratchQuietRuns:
      releaseScratch(ctx)

proc callLimitRefuses(regex: Regex, maxRecursionDepth: int): bool {.inline.} =
  ## Whether ``maxRecursionDepth`` leaves nothing to try: under ``\g<0>`` a
  ## match is itself a call ([Regex.wholeCalled]), which a limit below one
  ## fails before anything is read, as Oniguruma's level 0 fails its first
  ## call.
  regex.wholeCalled and maxRecursionDepth < 1

proc bindLeafGates(ctx: MatchContext, regex: ptr Regex) {.inline.} =
  ## Borrow the pattern's [LeafGate] table for the match about to run.
  ## ``regex`` is a pointer, not a value: ``ctx.gates`` points into the
  ## table's own buffer, which a copied parameter would not outlive.
  assert regex[].leafGates.len == 0 or regex[].leafGates.len == regex[].nodes.len,
    "leafGates must name every node of the tree or none of them"
  ctx.gates =
    if regex[].leafGates.len > 0:
      cast[ptr UncheckedArray[LeafGate]](unsafeAddr regex[].leafGates[0])
    else:
      nil
  ctx.gatesLen = regex[].leafGates.len

proc resetForRegex(
    ctx: MatchContext,
    subject: string,
    regex: ptr Regex,
    stepLimit: int,
    maxRecursionDepth: int,
    sameSubject: bool = false,
    candidate: static bool = false,
) =
  ## Reset per-regex buffers, reusing ``ctx``'s existing seq capacity.
  ## A search loop that reruns attempts sets ``budgetOrigin`` itself.
  ## ``sameSubject`` keeps subject-keyed memos when ``subject`` is the string
  ## the last search ran over; the buffer pointer is checked too.
  ## ``regex`` is borrowed, so every caller passes the address of its own
  ## parameter, never of a local that dies before the match runs.
  ##
  ## Called once per match; what the pattern alone decides is derived once per
  ## pattern, when the tree changes.
  ctx.subject = toSubject(subject)
  ctx.prevHead.stop = 0
  ctx.flags = regex[].flags
  bindLeafGates(ctx, regex) # Before the asserts below, which read it.
  # Not in the tree-keyed block below: this is the validity check for
  # ``ctx.gates``, which every bind retakes.
  ctx.boundFlags = regex[].flags
  ctx.graphemeMode = gmNone
  ctx.regex = regex
  # Keyed on the owned tree, not on ``regex`` (one stack slot shared by all
  # patterns); ``boundAst`` holds it against recycling.
  let leadLeafFor = cast[pointer](regex[].ast)
  if ctx.leadLeafFor != leadLeafFor:
    ctx.boundAst = regex[].ast
    ctx.leadLeafFor = leadLeafFor
    ctx.leadLeafTried = 0
    ctx.leadLeafSkips = 0
    ctx.leadLeafSpared = 0
    ctx.leadLeafOff = false
    ctx.leadChainWaste = 0
    ctx.leadLeafCool = 0
    ctx.trackCaptureStacks = regex[].levelBackrefs
    ctx.trackOpenOrder = regex[].openOrder
    ctx.trackCloses = ctx.trackCaptureStacks or ctx.trackOpenOrder
    ctx.groupSlots = regex[].captureCount + 1
    ctx.capturesLen = ctx.groupSlots
    if ctx.trackOpenOrder:
      let opened = regex[].openedGroups
      ctx.capturesLen += opened.len
      ctx.openedBase = int32(ctx.groupSlots - opened.a)
    # Node ids name slots in this tree only; so does the cache keyed on one.
    ctx.seqCacheNode = NoNodeId
    ctx.leadRun = if regex[].leadRun == nil: NoNodeId else: regex[].leadRun.id
    ctx.leadRunBody =
      if regex[].leadRun == nil: NoNodeId else: regex[].leadRun.quantBody.id
    # Only single-way leaves qualify; pin the compile-time guarantee.
    assert regex[].leadLeaf == nil or isSingleWayLeaf(ctx, regex[].leadLeaf)
    assert regex[].leadRepeat == nil or isSingleWayLeaf(ctx, regex[].leadRepeat)
    # Plain data keyed on the tree above, as the lead indices are.
    ctx.leadAnchorsLen = 0
    for a in regex[].leadAnchors:
      ctx.leadAnchors[ctx.leadAnchorsLen] = a
      inc ctx.leadAnchorsLen
    let capCount = regex[].captureCount
    # The internal buffers only grow, so their capacity survives a switch to
    # a regex with fewer captures; ``resetForPosition`` clears stale state.
    if capCount > ctx.groupRecursionDepth.len:
      ctx.groupRecursionDepth.setLen(capCount)
    if capCount > ctx.captureStacks.len:
      ctx.captureStacks.setLen(capCount)
  ctx.lookLimit = NoLookLimit
  ctx.absentEnd = subject.len
  # Subject-keyed: honour ``sameSubject`` only while the buffer pointer matches.
  if not sameSubject or ctx.seqRegionData != cast[pointer](ctx.subject.data):
    ctx.seqRegionEnd = -1
  ctx.seqRegionData = cast[pointer](ctx.subject.data)
  when candidate:
    # A candidate scan runs no attempt: what follows is the attempt's, read
    # by the machine and by no skip or prefilter, and every bind that runs
    # one writes it again.  Only the lead chain reads the limit: its answer,
    # for the off switch's count, and [chainLongRead], which charges steps and
    # past the limit refuses no start, so that one is a candidate.
    ctx.stepLimit = if stepLimit > 0: stepLimit else: int.high
    noteCandidateScan(ctx)
  else:
    ctx.attemptStepLimit = if stepLimit > 0: stepLimit else: int.high
    # The first attempt's budget: no steps charged and no distance moved.
    ctx.stepLimit = ctx.attemptStepLimit
    ctx.maxRecursionDepth = max(maxRecursionDepth, 0) - ord(regex[].wholeCalled)
    # Reset the per-search counters that used to be zero-initialized by
    # allocating a fresh ``MatchContext``.  ``steps`` is the entry points' to
    # clear, before an early return can leave the last search's count.
    ctx.absentScan = 0
    ctx.recursionDepth = 0
    ctx.callDepth = 0
    ctx.chainDepth = 0
    ctx.choicesLen = 0
    ctx.capUndosLen = 0
    ctx.stackBase = currentStackAddr()
    noteScratchUsage(ctx)
    # ``captures`` is sized exactly on every bind (its groups copied into
    # ``Match.boundaries``): the unguarded ``captures[capIdx]`` writes must
    # survive ``-d:danger``, so no ``assert``. Re-sizing to the same length is free.
    if ctx.captures.len != ctx.capturesLen:
      ctx.captures.setLen(ctx.capturesLen)
      # ``setLen`` zero-fills new entries, and ``Span(0, 0)`` is not ``UnsetSpan``.
      ctx.capDirtyLen = CapDirtyAll

const StepBudgetBlocks = 16
  ## A search earns ``1 / StepBudgetBlocks`` of its step limit, rounded down
  ## to whole bytes, for each block of bytes its start moves ([stepBudget]).

proc stepBudget(ctx: MatchContext, attemptSteps, attemptStart: int): int =
  ## The most ``steps`` may reach in the attempt that began at
  ## ``attemptStart`` with ``attemptSteps`` charged: the attempt's own limit,
  ## or the search's (``SearchStepsPerByte``) when that is less.  A limit
  ## summed over the start positions raises on a long subject of cheap
  ## attempts; one per attempt alone lets a pattern whose cost is polynomial
  ## in the subject run unchecked.
  ##
  ## The search earns its bytes in whole blocks, each worth
  ## ``1 / StepBudgetBlocks`` of the limit rounded down to whole bytes, and
  ## at least one byte: 6,250 bytes at ``DefaultStepLimit``, one byte below a
  ## limit of 3,200.  Within the first block every budget is the limit
  ## itself, which ``stepLimit`` starts at, so no attempt there runs twice
  ## ([stepLimitLagged]).  Earned a byte at a time, the attempt after a cheap
  ## one was owed the few steps the cheap one charged, and a give-up ran its
  ## whole limit again to pay them.  Searching 383 lines with the 6,030
  ## patterns of 131 TextMate grammars, every rerun was such a give-up, and
  ## the reruns took 8% of the time.
  let limit = ctx.attemptStepLimit
  if limit == int.high:
    return int.high
  # Only a search that has charged more than ``limit`` steps asks, so neither
  # sum comes near ``int.high``.
  let moved = abs(attemptStart - ctx.budgetOrigin)
  let blockBytes = max(1, limit div (SearchStepsPerByte * StepBudgetBlocks))
  let earned = SearchStepsPerByte * (moved - moved mod blockBytes)
  min(attemptSteps + limit, limit + earned)

proc stepLimitLagged(
    ctx: MatchContext, attemptSteps, attemptStart: int
): bool {.noinline.} =
  ## Whether the ``RegexLimitError`` an attempt just raised is ``stepLimit``
  ## lagging the attempt's budget rather than the attempt overrunning it.  If
  ## so, the steps go back to where the attempt began and ``stepLimit`` up to
  ## its budget, for the caller to run the attempt again from the start.
  ##
  ## Comparing ``steps`` with the budget itself would put a call that returns
  ## on the matcher's hottest paths, measured at up to 2.5% of the matcher's
  ## instructions.  A lagging ``stepLimit`` costs nothing until a search
  ## charges that many steps.  It is never above the budget: neither term of
  ## [stepBudget] shrinks as the search moves on.  Only the step check leaves
  ## ``steps`` past ``stepLimit``, so the other limits are told apart by that
  ## alone.
  ##
  ## An attempt runs at most twice, so a search does at most about twice the
  ## work its budget counts.  The second runs pile up only where attempts
  ## each cost more than half the limit, and none happens in the search's
  ## first block of bytes ([stepBudget]).  Catching ``stepLimit`` up before
  ## every attempt would avoid them too, but costs the cheap attempts of a
  ## literal search 3-8% of the matcher's instructions, 1-2% over the
  ## benchmark.  Spaced out, it would miss the reruns that cost the most: an
  ## attempt after cheap ones is owed a few steps, not a spacing's worth.
  if ctx.steps <= ctx.stepLimit:
    return false
  let budget = stepBudget(ctx, attemptSteps, attemptStart)
  if ctx.stepLimit >= budget:
    return false
  ctx.steps = attemptSteps
  ctx.stepLimit = budget
  inc ctx.rerunCount
  true

proc resetForPosition(ctx: MatchContext, startPos: int, searchStart: int) =
  ## Reset per-position state without reallocating.
  ctx.pos = startPos
  ctx.flags = ctx.regex[].flags
  ctx.searchStart = searchStart
  ctx.keepStart = startPos
  ctx.leadRunEnd = -1
  ctx.openClock = 0
  ctx.lookLimit = NoLookLimit
  ctx.absentEnd = ctx.subject.len
  ctx.absentScan = 0
  ctx.recursionDepth = 0
  ctx.callDepth = 0
  ctx.chainDepth = 0
  ctx.choicesLen = 0
  ctx.capUndosLen = 0
  ctx.stackBase = currentStackAddr()
  ctx.framesLen = 0
  ctx.repLen = 0
  ctx.capSavesLen = 0
  # Almost every attempt fails having touched none of these, so each clear is
  # guarded: ``setLen`` is an out-of-line call that walks destructors for
  # ``stackLensSaves``, and the loops are waste when nothing was written.
  if ctx.stackLensSaves.len > 0:
    ctx.stackLensSaves.setLen(0)
  let dirty = ctx.capDirtyLen
  if dirty != 0:
    # The slots written, when few enough were to be recorded and fewer than
    # the vector holds.  After a match of a hundred groups, clearing the
    # whole vector was 42 MB of stores per TypeScript scan of one file.
    if dirty <= CapDirtyMax and dirty < ctx.captures.len:
      # Each slot was written under the current length: a resize records
      # ``CapDirtyAll``.
      let caps = cast[ptr UncheckedArray[Span]](addr ctx.captures[0])
      for k in 0 ..< dirty:
        caps[ctx.capDirty[k]] = UnsetSpan
    # ``UnsetSpan`` is all ones, so a long vector is cleared with one
    # ``memset``.  The loop stores a group at a time behind a bounds check,
    # about seven instructions a group, and after an attempt over a hundred
    # groups that wrote one it was a tenth of the attempt; a short vector
    # keeps it, cheaper than the call.
    elif ctx.captures.len > BulkCaptureSlots:
      static:
        doAssert UnsetSpan.a == -1 and UnsetSpan.b == -1 and
          sizeof(Span) == 2 * sizeof(int)
      discard
        cMemset(addr ctx.captures[0], 0xFF, csize_t(ctx.captures.len * sizeof(Span)))
    else:
      for i in 0 ..< ctx.captures.len:
        ctx.captures[i] = UnsetSpan
    ctx.capDirtyLen = 0
  when not defined(release):
    for i in 0 ..< ctx.captures.len:
      doAssert ctx.captures[i] == UnsetSpan, "a capture write was not recorded"
  if ctx.groupDepthDirty:
    for i in 0 ..< ctx.groupRecursionDepth.len:
      ctx.groupRecursionDepth[i] = 0
    ctx.groupDepthDirty = false
  if ctx.captureStacksDirty:
    for i in 0 ..< ctx.captureStacks.len:
      ctx.captureStacks[i].setLen(0)
    ctx.captureStacksDirty = false
  if ctx.calloutsDirty:
    ctx.calloutCounters.clear()
    ctx.calloutsDirty = false
  else:
    when not defined(release):
      assert ctx.calloutCounters.len == 0,
        "a calloutCounters write did not set calloutsDirty"
  ctx.graphemeMode = gmNone

proc writeFoundCopy(m: var Match, captures: seq[Span], n, startChar: int) {.inline.} =
  ## Fill ``m`` from the first ``n`` slots of a capture vector, its groups,
  ## reusing ``m.boundaries``' capacity.
  ## Used while ``captures`` is still live (e.g. in the findLongest frame,
  ## which may re-enter and mutate ``ctx.captures``).
  ##
  ## ``startChar`` is the position the attempt started at, and the caller has
  ## to pass it alongside ``captures``: ``\K`` may have moved
  ## ``captures[0].a`` off it in either direction -- see ``Match.startChar``.
  m.found = true
  m.startChar = startChar
  # ``setLen`` is an out-of-line call even to the length it already has,
  # which over a scan's matches it mostly does.
  if m.boundaries.len != n:
    m.boundaries.setLen(n)
  # Many groups move in one block: a group at a time, behind two bounds
  # checks, was a third of ``searchImplInto`` over a scan of matches with a
  # hundred groups.  A few stay in the loop, which beats a call to
  # ``memcpy`` for the one slot of a pattern without groups.
  if n > BulkCaptureSlots:
    doAssert n <= captures.len, "writeFoundCopy: more slots than captures"
    copyCaptures(m.boundaries[0], captures[0], n)
  else:
    for i in 0 ..< n:
      m.boundaries[i] = captures[i]

proc writeFoundAttempt(ctx: MatchContext, m: var Match, startPos: int) {.inline.} =
  ## Fill ``m`` with what the attempt at ``startPos`` matched: its groups
  ## out of ``ctx.captures``, its span from ``ctx.pos`` and ``keepStart``.
  ## The span goes into ``m`` alone: written into ``captures[0]`` it would
  ## leave a slot for the next attempt to clear.
  ## Every found path goes through here, so after a search or a match
  ## ``captures[0]`` never holds the match: read it from ``m``.
  when not defined(release):
    assert ctx.groupSlots >= 1, "writeFoundAttempt: no slot for the match span"
  writeFoundCopy(m, ctx.captures, ctx.groupSlots, startPos)
  m.boundaries[0] = span(startPos, ctx.pos)
  if ctx.keepStart != startPos:
    m.boundaries[0].a = min(ctx.keepStart, ctx.pos)

proc writeNotFound(m: var Match) {.inline.} =
  m.found = false
  m.startChar = -1
  m.boundaries.setLen(0)

proc releaseBorrowed(ctx: MatchContext) {.inline.} =
  ## Clear borrowed refs so stale reads fail loudly; frame buffers hold plain
  ## data only. Cached lead indices stay (resolved through ``ctx.regex``, nil
  ## here), and so does ``leadAnchors``: plain data keyed on the bound tree,
  ## which ``boundAst`` holds against recycling. ``gates`` is a borrow, so it
  ## is cleared here and restored on every bind.
  ctx.regex = nil
  ctx.gates = nil
  ctx.gatesLen = 0
  ctx.subject = Subject(data: nil, size: 0)

proc chainAnswered(
    ctx: MatchContext, ch: LeadChain, startPos, e: int
): bool {.inline.} =
  ## Whether the match the lead chain read whole, ``startPos`` to ``e``
  ## ([leadChainAt]), is the answer: the machine would find it, and charge
  ## ``wholeSteps`` plus its length, so where those fit under the limit it
  ## is, and ``ctx`` is left as the attempt would leave it for
  ## ``writeFoundAttempt``.  Where they do not, the attempt runs and raises,
  ## or reruns under a lagging limit, as it would have.
  let steps = ctx.steps + ch.wholeSteps + (e - startPos)
  if steps > ctx.stepLimit:
    return false
  ctx.steps = steps
  ctx.pos = e
  ctx.keepStart = startPos
  true

proc chainLongRead(
    ctx: MatchContext,
    data: ptr UncheckedArray[char],
    startPos, size: int,
    ch: LeadChain,
): int {.noinline.} =
  ## [leadChainLong] for ``startPos``, the bytes past ``LeadChainMost`` charged
  ## at ``LeadChainBytesPerStep`` where they refuse it.  A start let through
  ## pays for them in its attempt: charged here too, a match that fits under
  ## ``stepLimit`` raised.  -1 with the limit spent: only an attempt tells a
  ## lagging ``stepLimit`` from one to raise on ([stepLimitLagged]).
  if ctx.steps > ctx.stepLimit:
    return -1
  var total = 0
  result = leadChainLong(data, startPos, size, ch, total)
  if result >= 0:
    ctx.steps += (total - LeadChainMost) div LeadChainBytesPerStep

template runAttempt(ctx: MatchContext, startPos, searchStart: int, attempt: untyped) =
  ## Run ``attempt``, the match tried at ``startPos``, and once more from the
  ## start if [stepLimitLagged] says the limit it raised on lagged its budget.
  block:
    let attemptSteps = ctx.steps
    while true:
      resetForPosition(ctx, startPos, searchStart)
      try:
        attempt
        break
      except RegexLimitError:
        if not stepLimitLagged(ctx, attemptSteps, startPos):
          raise

# Off: ``result`` stays below ``stop`` where it reads, and above 0 where it
# reads the byte before.
{.push checks: off.}

proc leadPrevNext(
    data: ptr UncheckedArray[char],
    l: LeadPrev,
    p, stop: int,
    byteScan, runOnly: bool,
    inside: var int,
): int {.noinline, raises: [].} =
  ## ``p`` where a start there passes ``l``; else the next start worth
  ## trying, every one before it refused, walked to as the scan steps.  At or
  ## past ``stop`` where none before it passes.  In one call, so that a run
  ## of refused starts does not cost the search a pass of its loop each.
  ##
  ## ``runOnly``: hand over too at a byte no match starts on, for a scan that
  ## looks for a lead byte faster than this walks.
  ##
  ## ``inside`` grows by the bytes passed that are no start of their own, so
  ## the starts refused are the answer less ``p`` and those.
  ##
  ## A string's first position has no byte before it to read.  Only a
  ## candidate scan, over a whole string, asks: line mode never reads
  ## ``leadPrev``, so no line view, whose first position's look-behind may
  ## read the line before, comes here.
  result = p
  while result < stop:
    let cur = uint8(data[result])
    if (
      if result > 0: l.leadPrevHolds(uint8(data[result - 1]), cur)
      else: cur in l.free
    ):
      return
    if byteScan or cur < 0x80'u8:
      inc result
    else:
      let n = encLen(cur)
      result += n
      inside += n - 1
    if runOnly:
      if result < stop and uint8(data[result]) notin l.starts:
        return
    elif cur notin l.halt:
      while result < stop and uint8(data[result]) notin l.halt:
        inc result

{.pop.}

template leadLeafRest(ctx: MatchContext, n: int) =
  ## ``n`` starts passed with the lead prefilter off; back on once it has
  ## sat out ``LeadLeafRetry``.  So is the lead chain, which sat them out too:
  ## ``chainRuns`` counts only starts the prefilter is on for, and with no
  ## other test to keep it on that is ``LeadLeafTrial`` in each such stretch.
  ctx.leadLeafCool = int32(max(0, int(ctx.leadLeafCool) - n))
  if ctx.leadLeafCool == 0:
    ctx.leadLeafOff = false
    ctx.leadLeafTried = 0
    ctx.leadLeafSkips = 0
    ctx.leadLeafSpared = 0
    ctx.leadChainWaste = max(0'i16, ctx.leadChainWaste)

template chainRuns(ctx: MatchContext): bool =
  ## Whether the lead chain's ``minRun`` read is on (``leadChainWaste``);
  ## counts a start it sits out.
  ctx.leadChainWaste >= 0 or (inc ctx.leadChainWaste; false)

template leadLeafHalve(ctx: MatchContext) =
  ## Halve (not reset) at capacity: keeps the recent ratios, bounds the
  ## counters, and covers the refuses-everything case, which never reaches
  ## the off check.
  if ctx.leadLeafTried >= LeadLeafCapacity:
    ctx.leadLeafTried = ctx.leadLeafTried shr 1
    ctx.leadLeafSkips = ctx.leadLeafSkips shr 1
    ctx.leadLeafSpared = ctx.leadLeafSpared shr 1

template searchScan(foldRegion: static bool, candidate: static bool = false) {.dirty.} =
  ## The scan over start positions behind ``searchImplInto``, from ``start``
  ## over ``subject``: the whole string, or in line mode one line's view
  ## (``line_mode``).  A match is written into ``m``, in ``subject``'s
  ## offsets, and the caller returns; a ``(?L)`` scan leaves its best in
  ## ``ctx.flBestMatch``.  The caller has bound ``ctx`` to ``subject``, set
  ## ``budgetOrigin``, and read ``findLongest``, ``rbValid`` and ``rbByte``.
  ##
  ## A dirty template, so that ``searchImplInto`` is the loop it was, text for
  ## text, and the byte helpers it calls are the ones for ``subject``'s type
  ## where it is expanded: this module's over a ``string``, ``line_mode``'s
  ## over a view.  Helpers made generic over both moved gcc's inlining in
  ## ``runMachine``, +0.46% of the grammars' instructions.
  ##
  ## ``foldRegion``: the region starts from ``regex.regionFold`` rather than
  ## the required byte, whose own region it replaces; with no ``regionFold``,
  ## from the byte still, beside a string ``leadLit`` that does not hold it.
  ## A form of its own, so that the byte's is the code it was: tested in the loop, the string
  ## cost every bench item 0.55-1.1% more instructions, gcc's register use in
  ## ``searchImplInto`` moved (``useRegion`` alone, a branch to -1, a call
  ## for both, each tried).
  let fc = regex.firstCharInfo
  # A case-sensitive literal prefix is looked for as raw bytes, the way
  # Oniguruma's exact-string optimization does, so every byte offset is a
  # candidate start — including one inside a character the character walk
  # steps over.  Anything else walks characters.
  let byteScan = regex.literalScan
  # Hoisted: the lead set is looked for a block at a time ([indexOfAnyByte]).
  # Without the block test, the character walk's loop below reads it faster.
  let leadBlocks =
    when BlockScan:
      regex.leadScan.runs > 0
    else:
      false
  var startPos = start
  # The fold form over a whole string tries no start past
  # ``ctx.scanLastStart`` (``fold_scan``'s ``lastStart``): its candidate
  # walks stop there too, or ``dist_scan``'s hand-over, bounded short of a
  # malformed byte, read on to the end for a candidate it then refused.
  # Every other form reads ``subject.len`` as it did.
  when foldRegion and subject is string:
    let scanEnd =
      if ctx.scanLastStart >= subject.len:
        subject.len
      else:
        ctx.scanLastStart + 1
  template scanOpen(): bool =
    when foldRegion and subject is string:
      startPos < scanEnd
    else:
      startPos < subject.len

  if regex.semiEndAnchored and subject.len > 0 and fc.kind != fcAnchorStart:
    # ``onig_search`` resolves the anchors in one if/else chain, and ``\A``
    # wins over ``\Z``: an anchored pattern is only ever tried at ``start``.
    startPos = semiEndScanStart(subject, regex, start)
  when subject isnot string:
    # Line mode: no match starts left of the floor ([LineEndFloor]).  Read
    # here rather than passed in by ``line_mode``: a field or a store per line
    # cost a pattern without a floor 12-16 instructions a call.
    if regex.lineEnd.valid:
      startPos = max(startPos, lineFloorOf(subject, regex.lineEnd))
  # Bound the loop by the next required byte, or under ``foldRegion`` the
  # next occurrence of its string; off when anchors or literal scan bound it.
  # Beside a lead string the second form has the byte's region too: without
  # it ``(?:\bfn |fn mut )[^;]*;`` tried every ``fn `` past the last ``;``.
  # Not under a ``distExact``, which comes here by ``dist_scan``'s hand-over
  # only, once that loop's own region has stood down: tried again in each
  # stretch, it cost ``(?:\bint|inf)[a-z ];`` 4% over 1,600 bytes.
  when foldRegion:
    let foldStart = regex.regionFold.kind != rlNone
  let useRegion =
    when foldRegion:
      (
        foldStart or
        rbValid and regex.requiredByte.regionOk and regex.leadLit.kind == rlString and
        not regex.distExact.active
      ) and fc.kind != fcAnchorStart and not regex.semiEndAnchored and not byteScan
    else:
      rbValid and regex.requiredByte.regionOk and fc.kind != fcAnchorStart and
        not regex.semiEndAnchored and not byteScan
  # Copy the set only when used.
  var regionPrefix: set[uint8]
  if useRegion:
    regionPrefix = regex.requiredByte.prefix
  when subject isnot string:
    # Hoisted in line mode's copy, read in place in this one's: either way
    # round moved the other's instructions up to 1.7% (gcc's register use in
    # a long loop), with no chain to read.
    let hasChain = useRegion and regex.regionChain != nil
  var regionEnd = if useRegion: -1 else: int.high ## Region end; ``int.high`` means none.
  var regionTried = 0
  var regionSkipped = 0
  # Leading ``(?<=lit)`` fixes every start at ``offset`` past the literal's
  # first byte, so one memchr positions the scan. Out under
  # ``semiEndAnchored``, which moves ``startPos`` itself, and under
  # ``fcAnchorStart``, whose only candidate is position 0.
  var lbActive =
    regex.leadBehind.valid and fc.kind != fcAnchorStart and not regex.semiEndAnchored
  let lbByte = regex.leadBehind.byte
  let lbOffset = regex.leadBehind.offset
  var lbTried = 0
  var lbSkipped = 0
  ## Landing the scan may not jump onto; the skip resumes once the walk is past it.
  var lbHeld = -1
  # ``exhausted`` means no candidate is left.  The lead nodes are read off
  # ``regex`` itself, one load each: an index into ``ctx.regex``'s nodes took
  # three, a cold chain on every call of a scan over many patterns.
  var exhausted = false
  let leadLeafNode {.cursor.} = regex.leadLeaf
  let leadRepeatNode {.cursor.} = regex.leadRepeat
  # Hoisted: one load instead of a field read per candidate.
  let hasLeadAnchors = ctx.leadAnchorsLen > 0
  # Read by a candidate scan only: in ``searchImplInto``'s loop the test moved
  # gcc's code for every pattern, those without one too (+0.8% of
  # ``bench_reni``'s instructions with every ``leadPrev`` nil).
  let leadPrevTerms {.cursor.}: LeadPrev = (when candidate: regex.leadPrev else: nil)
  let hasPrefilter =
    leadLeafNode != nil or leadRepeatNode != nil or hasLeadAnchors or
    regex.leadChain != nil
  when candidate:
    # Where a skip above looks for a lead byte faster than [leadPrevNext]
    # walks, that walk ends with the run of them.
    let leadPrevRunOnly = fc.kind == fcByteSet and (fc.pairOk or leadBlocks)
  # [nextRepeatPairPos] answers the same refusal [leadRepeatHolds] does, eight
  # positions at a time, so it is on whenever that prefilter is.  Out under
  # ``fcAnchorStart``, whose only candidate is position 0 and which the skip
  # would walk away from.
  var pairScan = leadRepeatNode != nil and fc.kind != fcAnchorStart
  # Counters for the same stand-down the region skip uses.
  var pairTried = 0
  var pairSkipped = 0
  # ``\G``/``\y``/``\Y`` read this state, which ``resetForPosition`` otherwise
  # writes only after the prefilter runs.
  ctx.searchStart = start
  ctx.graphemeMode = gmNone
  # Set once an attempt may have moved the prefilter's inputs.
  var prefilterDirty = false
  while true:
    if startPos > subject.len:
      exhausted = true
    if not exhausted and startPos > regionEnd:
      # Walk back over the union, floored at the scan position.
      var q =
        when foldRegion:
          if foldStart:
            findRegionFold(foldData(subject), startPos, subject.len, regex)
          else:
            indexOfByte(subject, startPos, rbByte)
        else:
          indexOfByte(subject, startPos, rbByte)
      var l = q
      if q >= 0 and (when subject is string: regex.regionChain != nil
      else: hasChain):
        # Past the occurrences the chain rules out, and from the start it
        # allows: one the walk over the union reaches at best, the chain's
        # sets being in it.  Never ``q`` itself: an element before the byte
        # consumes.
        l = chainRegion(
          scanData(subject), startPos, subject.len, q, regex.regionChain, rbByte
        )
        if l == startPos:
          l = q
      if q < 0:
        exhausted = true
      else:
        if l == q:
          while l > startPos and subject[l - 1].uint8 in regionPrefix:
            dec l
          if l > startPos and not regionStopHolds(subject, l, regionPrefix):
            # Invalid stop skips nothing.  Past occurrences the chain ruled
            # out too: flooring this at the first of them cost patterns
            # without a chain up to 1% Ir, for a stop that fails on
            # malformed bytes only.
            l = startPos
        inc regionTried
        regionSkipped += l - startPos
        regionEnd = q
        startPos = l
        # Stand down when occurrences skip too little.
        if regionTried >= RegionTrial and regionSkipped < regionTried * RegionPayoff:
          regionEnd = int.high
    if lbActive and startPos > lbHeld and not exhausted and
        not lbHolds(subject, startPos, lbOffset, lbByte):
      let q = indexOfByte(subject, max(0, startPos - lbOffset), lbByte)
      if q < 0 or q + lbOffset > subject.len:
        exhausted = true
      elif not byteScan and not charHeadAt(subject, q + lbOffset):
        # [charHeadAt] refuses positions the forward chain still reaches, so
        # the scan cannot jump onto this landing. Hold the skip until the walk
        # has passed it rather than standing down for the rest of the search:
        # with ``offset >= 2`` a multi-byte character after the literal makes
        # a mid-character landing routine on well-formed input too.
        lbHeld = q + lbOffset
      else:
        inc lbTried
        lbSkipped += q + lbOffset - startPos
        startPos = q + lbOffset
        if lbTried >= RegionTrial and lbSkipped < lbTried * RegionPayoff:
          lbActive = false
    # Fast skip based on first character optimization
    if not exhausted:
      case fc.kind
      of fcAnchorStart:
        if startPos != 0:
          exhausted = true
      of fcLineStart:
        # ``^`` only holds at the subject start and just after a newline, so
        # jump to the next line.  ``nl + 1`` is a target for
        # [advanceChainTo], not a position to jump onto.
        while startPos > 0 and subject[startPos - 1] != '\n':
          let nl = indexOfByte(subject, startPos, uint8('\n'))
          if nl < 0:
            exhausted = true
            break
          startPos = advanceChainTo(subject, startPos, nl + 1, byteScan)
      of fcByte:
        # Scan forward to the next candidate whose lead byte is the one the
        # pattern needs.  [advanceChainTo] turns a hit into a scan position,
        # since a byte inside a character the walk steps over is not a start
        # position.
        var found = false
        template firstByteScan() =
          while scanOpen():
            let hit = indexOfByte(subject, startPos, fc.byte)
            if hit < 0:
              break
            startPos = advanceChainTo(subject, startPos, hit, byteScan)
            if startPos >= subject.len:
              break
            if subject[startPos].uint8 == fc.byte:
              found = true
              break

        when foldRegion or candidate:
          # The second form ([Regex.altScan]), and a candidate scan, which
          # has only the first, also take a lead string the scan walks
          # characters for (``literalScan`` false): a hit inside a character
          # is no start there, which only malformed input reaches.  Every
          # match still begins with the whole string, so no candidate before
          # the hit can match: the walk resumes at the first scan position at
          # or past it and looks for the string again from there, rather than
          # trying each lead byte up to the hit.
          if regex.leadLit.kind != rlString:
            firstByteScan()
          else:
            while scanOpen():
              let hit =
                when subject is string:
                  indexOfNeedle(subject, startPos, regex.leadLit)
                else:
                  if startPos <= ctx.leadAt and regex.leadIsLine:
                    ctx.leadAt
                  else:
                    indexOfNeedle(subject, startPos, regex.leadLit)
              if hit < 0:
                break
              if byteScan or hit == startPos or charHeadAt(subject, hit):
                startPos = hit
                found = true
                break
              # [charHeadAt] may refuse a position the forward chain reaches
              # on malformed input; the walk decides.
              startPos = advanceChainTo(subject, startPos, hit, false)
              if startPos == hit:
                found = true
                break
        else:
          if regex.leadLit.kind == rlString:
            # Every match begins with the whole string, at any byte offset
            # (``literalScan``): looked for by two of its bytes at once.  In
            # line mode, under ``leadIsLine``, ``ctx.leadAt`` is the first at
            # or after the scan's ``start``: the line's candidate.
            let hit =
              when subject is string:
                indexOfNeedle(subject, startPos, regex.leadLit)
              else:
                if startPos <= ctx.leadAt and regex.leadIsLine:
                  ctx.leadAt
                else:
                  indexOfNeedle(subject, startPos, regex.leadLit)
            if hit >= 0:
              startPos = hit
              found = true
          else:
            firstByteScan()
        if not found:
          exhausted = true
      of fcByteSet:
        var found = false
        if fc.pairOk and not leadBlocks:
          while scanOpen():
            let hit = indexOfEither(subject, startPos, fc.pair)
            if hit < 0:
              startPos = subject.len
              break
            # A byte inside a character is no start position. [charHeadAt]
            # decides that in a bounded look-back; the walk, linear in the
            # jump, answers what it cannot (malformed input).
            startPos =
              if byteScan or charHeadAt(subject, hit):
                hit
              else:
                # ``byteScan`` is false here: the condition above ruled it out.
                advanceChainTo(subject, startPos, hit, false)
            if startPos >= subject.len:
              break
            if subject[startPos].uint8 in fc.bytes:
              found = true
              break
        else:
          if not leadBlocks:
            # One load per byte: the lead byte decides both whether the
            # position is a candidate and how far the next one is.  For a set
            # of common bytes, such as ``\w``'s, which the next few bytes
            # hold, and for one of many runs.
            while scanOpen():
              let b = subject[startPos].uint8
              if b in fc.bytes:
                found = true
                break
              let step =
                if byteScan or b < 0x80'u8:
                  1
                else:
                  encLen(b)
              startPos += step
          else:
            # Over bytes, a block at a time ([indexOfAnyByte]), or the first
            # bytes of a match together ([indexOfPrefix]).  A hit inside
            # a character is no start position, as under the pair above.
            while scanOpen():
              let hit =
                if regex.prefixScan != nil:
                  indexOfPrefix(subject, startPos, regex.prefixScan)
                else:
                  indexOfAnyByte(subject, startPos, fc.bytes, regex.leadScan)
              if hit < 0:
                startPos = subject.len
                break
              if byteScan or hit == startPos or charHeadAt(subject, hit):
                startPos = hit
                found = true
                break
              startPos = advanceChainTo(subject, startPos, hit, false)
              if startPos >= subject.len:
                break
              if subject[startPos].uint8 in fc.bytes:
                found = true
                break
        if startPos > subject.len:
          startPos = subject.len
        if not found:
          exhausted = true
      of fcNone:
        discard
      # ``(leaf)\1``: scan for the byte pair the backreference needs rather
      # than testing one position at a time.  After the first-byte skip, so
      # that skip walks only up to the position this one lands on, and out once
      # ``exhausted`` is set, where it would walk the rest of the subject for
      # an answer the break below throws away.
      if pairScan and not exhausted:
        let q = nextRepeatPairPos(subject, startPos)
        if q < 0:
          exhausted = true
        else:
          inc pairTried
          pairSkipped += q - startPos
          startPos = q
          # Stand down when candidates skip too little.
          if pairTried >= RegionTrial and pairSkipped < pairTried * RegionPayoff:
            pairScan = false
    if exhausted:
      break
    when foldRegion and subject is string:
      if startPos > ctx.scanLastStart:
        break
    if startPos > regionEnd:
      # First-byte skip left the region; rebind.
      continue

    when candidate:
      # The byte before a start, which a leading look-behind reads: ahead of
      # the lead prefilter and its off switch, which weighs the matcher's
      # tests.  A candidate scan is over a whole string, whose first position
      # has none to read; line mode does not come here.
      if leadPrevTerms != nil and startPos < subject.len:
        # One step where a skip above jumps over bytes rather than walks them
        # (the look-behind literal's, the byte pair's, the lone lead byte's,
        # the next line's), and none past the region, which is bound again
        # there.
        let stop =
          if lbActive or pairScan or fc.kind in {fcAnchorStart, fcLineStart, fcByte}:
            startPos + 1
          elif regionEnd < subject.len:
            regionEnd + 1
          else:
            subject.len
        var inside = 0 ## Bytes passed inside characters.
        let next = leadPrevNext(
          scanData(subject),
          leadPrevTerms,
          startPos,
          stop,
          byteScan,
          leadPrevRunOnly,
          inside,
        )
        if next > startPos:
          # Counted for the off switch apart from the prefilter's own
          # refusals: as those, they kept on one that refuses nothing.  Left
          # out, the few starts that pass here turned it off where it costs
          # little and refuses most of the next line.
          let refused = next - startPos - inside
          if ctx.leadLeafOff:
            leadLeafRest(ctx, refused)
          else:
            ctx.leadLeafSpared =
              int32(min(int(ctx.leadLeafSpared) + refused, int(LeadLeafSparedCap)))
          # A truncated last character steps past the end, which is weighed
          # too, as below.
          startPos = min(next, subject.len)
          continue

    # Leading-prefix prefilter: a refused position cannot match. Restores the
    # inputs an attempt may have moved, as ``resetForPosition`` does.
    var prefiltered = false
    var answered = false ## The lead chain read the whole match.
    if hasPrefilter:
      if ctx.leadLeafOff:
        leadLeafRest(ctx, 1)
      else:
        if prefilterDirty:
          ctx.flags = regex.flags
          ctx.lookLimit = NoLookLimit
          ctx.absentEnd = subject.len
          ctx.searchStart = start
          ctx.graphemeMode = gmNone
          prefilterDirty = false
        ctx.pos = startPos
        ctx.leadRunEnd = -1
        # Assertions first for locality: they touch the bytes the leaf reads.
        prefiltered =
          (hasLeadAnchors and not leadAnchorsHold(ctx)) or
          (leadLeafNode != nil and not leadLeafMatches(ctx, leadLeafNode)) or
          (leadRepeatNode != nil and not leadRepeatHolds(ctx, leadRepeatNode))
        if not prefiltered and regex.leadChain != nil and startPos < subject.len and
            (chainRuns(ctx) or regex.leadChain.len > 1):
          # Refused by the bytes alone; past the first run's end where the
          # chain says no start inside it can match either, as a failed
          # attempt's ``leadRunEnd``.  Under ``scanRuns``, or a ``minRun``
          # that goes on, that may be many runs or refused starts on
          # ([chainFarStops], [runsScan], [minRunStart]), up to the subject's
          # end, or for a ``minRun`` ``scanEnd``: per-start state here sees
          # none of them, and the off switch below counts the whole jump as
          # one refusal, but under ``wholeRuns`` or such a ``minRun``.
          #
          # With the ``minRun`` read off (``leadChainWaste``) the elements are
          # still read, if there are more than that run.
          let plain = ctx.leadChainWaste < 0
          let chainEnd =
            when foldRegion and subject is string: scanEnd else: subject.len
          var next =
            if plain:
              leadChainPlain(
                scanData(subject), startPos, subject.len, chainEnd, regex.leadChain
              )
            else:
              when foldRegion and subject is string:
                leadChainBefore(
                  scanData(subject), startPos, subject.len, chainEnd, regex.leadChain
                )
              else:
                leadChainAt(scanData(subject), startPos, subject.len, regex.leadChain)
          if next == LeadChainLong:
            next = chainLongRead(
              ctx, scanData(subject), startPos, subject.len, regex.leadChain
            )
          if next >= 0:
            prefiltered = true
            ctx.leadRunEnd = next
            if regex.leadChain.detour:
              if next > regionEnd:
                # Bytes the region would have passed itself: left out of its
                # count, they stood it down, and with it the one test that no
                # required byte is left (``[a-z]{5,9}\S+\(`` over a long run).
                regionSkipped += next - regionEnd - 1
              if regex.leadChain.wholeRuns > 0:
                # One read refuses every start too far from the run's end, and
                # lets those near it through one by one.  As one refusal they
                # turned the prefilter off, and the matcher, handed the next
                # run's starts, ran ``\w{1,255}\s\p{Lu}`` out of steps.  No
                # more than the halving leaves starts refused one by one.
                ctx.leadLeafSkips = int32(
                  min(int(ctx.leadLeafSkips) + next - startPos, int(LeadLeafCapacity))
                )
              elif not plain and regex.leadChain.minRun != nil and
                  regex.leadChain.minRun.goOn:
                # Likewise one call past many refused starts.  As one refusal
                # each, ``(?<![a-z])\w{8,}`` over Russian words lost the
                # prefilter, and took 3.6x the time.
                ctx.leadLeafSkips = int32(
                  min(int(ctx.leadLeafSkips) + next - startPos, int(LeadLeafCapacity))
                )
            # Above 0 only under a ``minRun``.
            if ctx.leadChainWaste > 0:
              ctx.leadChainWaste =
                if regex.leadChain.minRun.goOn and next > startPos + 1 and
                    regex.leadChain.minRun.n >= MinRunCount:
                  # Enough starts passed to pay for those let through.  Not
                  # below ``MinRunCount``: there the bytes leave every start
                  # past ASCII undecided, and the read has to go off.
                  0'i16
                else:
                  max(0'i16, ctx.leadChainWaste - int16(LeadLeafPayoff))
          elif next < -1 and chainAnswered(ctx, regex.leadChain, startPos, -2 - next):
            answered = true
            # Saves the attempt as a refusal does, so it pays off too:
            # counted as wasted, back-to-back matches would turn the answers
            # off.  Counted here, not with the refusals below, to keep a
            # test off the path every accepted position takes.
            inc ctx.leadLeafSkips
          elif not plain and regex.leadChain.minRun != nil:
            # Its ``n`` bytes are read again by the attempt.  What the anchors
            # before it refuse is no payoff of its own: ``\b[^\n]{100}$``.
            if scanData(subject)[startPos].uint8 >= 0x80'u8:
              ctx.leadChainWaste +=
                LeadChainWide[regex.leadChain.minRun.n >= MinRunCount]
            else:
              inc ctx.leadChainWaste
            if ctx.leadChainWaste >= LeadChainTrial:
              ctx.leadChainWaste = -LeadChainRetry
        # Adaptive off switch: an accepted position costs a second character
        # test the matcher repeats anyway, so stay on well past break-even.
        leadLeafHalve(ctx)
        inc ctx.leadLeafTried
        if prefiltered:
          inc ctx.leadLeafSkips
        elif ctx.leadLeafTried >= LeadLeafTrial and
            ctx.leadLeafSkips * LeadLeafPayoff < ctx.leadLeafTried and (
          # Only a candidate scan spares the prefilter starts: a search tests
          # them all, whatever a scan before it in the same context left.
          when candidate:
            ctx.leadLeafSpared < ctx.leadLeafTried * LeadLeafSpare
          else:
            true
        ):
          ctx.leadLeafOff = true
          ctx.leadLeafCool = LeadLeafRetry

    when candidate:
      # [nextCandidateImplInto]: the first start that the skips, the byte
      # before it (``leadPrev``, which a search does not read) and the lead
      # prefilter leave.  A start the lead chain answers is one too: its
      # match is the attempt's.
      if not prefiltered:
        result = startPos
        return
    else:
      if not prefiltered:
        prefilterDirty = true
        var matched = answered
        if not answered:
          runAttempt(ctx, startPos, start):
            if findLongest:
              # Find longest: try all match alternatives at this position.  The
              # ckFindLongestRec frame mutates ``ctx.flBestMatch`` whenever a
              # longer match is found and returns false to force backtracking.
              # A rerun finds the same ones again, which leaves it as it was.
              let fid = pushFrame(
                ctx,
                Frame(kind: ckFindLongestRec, parent: TrueCont, flStartPos: startPos),
              )
              discard matchWithCont(ctx, regex.ast, fid)
              ctx.framesLen = fid
            else:
              matched = matchNode(ctx, regex.ast)
        if matched:
          writeFoundAttempt(ctx, m, startPos)
          return

    # Advance to the next candidate start position: one byte under the byte
    # scan, past the leading run a failed attempt refuted, or else by the
    # lead byte's declared length, as ``onig_search`` steps.
    if startPos >= subject.len:
      break
    if not byteScan and ctx.leadRunEnd > startPos + 1:
      # A failed attempt refuted the continuation at every skipped start, so
      # jump to the run end. Byte scan excluded: it may land mid-character.
      # Prefiltered positions reach this only by the lead chain's end.
      startPos = ctx.leadRunEnd
    elif byteScan:
      startPos += 1
    else:
      # ``onig_search`` steps by the declared length while ``s < range`` and
      # tries the end only if a step lands on it: a last character the end
      # truncates steps past it, and no start is left.  The anchor jumps
      # ([semiEndScanStart]) set ``startPos`` themselves.
      let next = startPos + encLen(subject[startPos].uint8)
      if next > subject.len:
        when candidate:
          # [nextCandidateImplInto] answers starts a caller walks with
          # ``nextRunePos``, which stops at the end rather than step past it,
          # and a search asked from the end tries it: weigh the end too.
          startPos = subject.len
          continue
        else:
          break
      startPos = next

template searchBackwardScan() {.dirty.} =
  ## The scan behind ``searchBackwardImplInto``, back from ``startPos`` over
  ## ``subject``: the whole string, or in line mode one line's view
  ## (``line_mode``).  A match is written into ``m``, in ``subject``'s
  ## offsets, and the caller returns.  The caller has bound ``ctx`` to
  ## ``subject`` and set ``budgetOrigin``.  A dirty template for the reason
  ## [searchScan] gives, and so that the byte helpers it calls are the ones
  ## for ``subject``'s type where it is expanded.
  let fc = regex.firstCharInfo
  # The backward scan steps with ``prevCharHead`` — Oniguruma's
  # ``ONIGENC_STEP_BACK(.., 1)``, the rule ``onig_search`` itself walks back
  # with.  It is deliberately *not* the ``encLen`` chain the forward scan
  # steps forward on: on malformed input the two disagree, and Oniguruma
  # disagrees with itself in exactly the same way.  Matching the forward
  # scan's positions instead would need the chain materialized from offset 0,
  # which costs O(subject) memory and moves the answers further from
  # Oniguruma's, not closer.
  #
  # ``literalScan`` takes byte-wise candidates, matching the forward scan's
  # literal search.  Each step below is guarded by ``startPos > 0``.
  let byteScan = regex.literalScan

  while startPos >= 0:
    # Fast skip based on first character optimization
    case fc.kind
    of fcAnchorStart:
      if startPos != 0:
        startPos = 0
        continue
    of fcLineStart:
      discard # backward scan walks positions one by one; no skip to make
    of fcByte:
      while startPos > 0 and startPos < subject.len and
          subject[startPos].uint8 != fc.byte:
        startPos =
          if byteScan:
            startPos - 1
          else:
            prevCharHead(subject, startPos)
      if startPos < subject.len and subject[startPos].uint8 != fc.byte:
        break
    of fcByteSet:
      while startPos > 0 and startPos < subject.len and
          subject[startPos].uint8 notin fc.bytes:
        startPos =
          if byteScan:
            startPos - 1
          else:
            prevCharHead(subject, startPos)
      if startPos < subject.len and subject[startPos].uint8 notin fc.bytes:
        break
    of fcNone:
      discard

    # \G in backward search anchors at the end of the string (the origin of
    # the backward scan), not at each candidate start position.
    var matched = false
    runAttempt(ctx, startPos, subject.len):
      matched = matchNode(ctx, regex.ast)

    if matched:
      writeFoundAttempt(ctx, m, startPos)
      return

    if startPos == 0:
      break
    startPos =
      if byteScan:
        startPos - 1
      else:
        prevCharHead(subject, startPos)

template searchImplBody(
    foldRegion: static bool, candidate: static bool = false
) {.dirty.} =
  ## The body of [searchImplInto], and under ``foldRegion`` of
  ## ``fold_scan``'s ``searchFoldInto``, whose region starts from
  ## ``regex.regionFold``, or with none from the required byte, beside a string
  ## ``leadLit`` that does not hold it ([searchScan]).  The callers pick:
  ## tested here, a branch to a call out of line cost every bench item 0.6%
  ## more instructions.
  when not defined(release):
    assert rfLineMode notin regex.flags, "searchLinesInto takes a line-mode pattern"
  defer:
    releaseBorrowed(ctx)
    # Emptied here rather than up front, where a scan's next match then
    # grew it back: two out-of-line ``setLen`` calls a match.  A raise
    # leaves ``m`` not found too.  A candidate scan writes no match.
    when not candidate:
      if not m.found and m.boundaries.len > 0:
        m.boundaries.setLen(0)
  let findLongest = rfFindLongest in regex.flags
  when not candidate:
    if findLongest:
      ctx.flBestLen = -1
      ctx.flBestMatch.found = false
      ctx.flBestMatch.boundaries.setLen(0)
    m.found = false
    m.startChar = -1
  ctx.steps = 0
  if callLimitRefuses(regex, maxRecursionDepth):
    when candidate:
      noteCandidateScan(ctx)
    else:
      noteScratchUsage(ctx)
    return
  # Quick reject: if the pattern requires a specific byte, check its presence.
  # ``extractRequiredByte`` only ever yields an ASCII byte of a literal
  # compared byte for byte: a case-sensitive one, or under ``(?i)`` one no
  # other character folds to.  So the byte has to occur literally for any
  # match to exist.
  # Split scalars; the set is wide.
  let rbValid = regex.requiredByte.valid
  let rbByte = regex.requiredByte.byte
  if rbValid and indexOfByte(subject, start, rbByte) < 0:
    when candidate:
      noteCandidateScan(ctx)
    else:
      noteScratchUsage(ctx)
    return
  # The same for a string or a byte set from anywhere in the pattern, the
  # case-folded included.  Every match holds it at or after ``start``.
  if regex.requiredLit.kind != rlNone and requiredLitAbsent(ctx, subject, regex, start):
    when candidate:
      noteCandidateScan(ctx)
    else:
      noteScratchUsage(ctx)
    return
  ctx.matchOptions = options
  resetForRegex(
    ctx, subject, unsafeAddr regex, stepLimit, maxRecursionDepth, sameSubject, candidate
  )
  ctx.budgetOrigin = start
  searchScan(foldRegion, candidate)
  when not candidate:
    if findLongest and ctx.flBestMatch.found:
      # ctx.flBestMatch lives on the reusable context.  Copy its
      # boundaries into ``m`` so the next call may overwrite the slot.
      writeFoundCopy(
        m, ctx.flBestMatch.boundaries, ctx.flBestMatch.boundaries.len,
        ctx.flBestMatch.startChar,
      )

proc searchImplInto*(
    ctx: MatchContext,
    subject: string,
    regex: Regex,
    m: var Match,
    start: int = 0,
    stepLimit: int = DefaultStepLimit,
    maxRecursionDepth: int = DefaultMaxRecursionDepth,
    sameSubject: bool = false,
    options: MatchOptions = {},
) =
  ## In-place variant of ``searchImpl``: writes into ``m``, reusing
  ## ``ctx``'s buffers and ``m.boundaries``' capacity across calls.
  ## ``ctx`` must be caller-owned and single-threaded.  ``sameSubject`` is
  ## for a scan, or a promised ``searchIntoCtx``, whose next search runs
  ## over the same string; it is passed on to ``resetForRegex``.
  ##
  ## The whole subject is one subject here: an ``rfLineMode`` pattern goes to
  ## [searchLinesInto] instead, and the caller picks.  Routing it from here
  ## would put a returning call at the top of this proc, which costs the
  ## benchmark +0.45% of its instructions.  So does a pattern with
  ## ``altScan`` go to ``fold_scan``'s ``searchFoldInto``: searched here, a
  ## ``regionFold`` pattern has no region (or only its ``requiredByte``'s,
  ## where that is ``valid``: ``\w+nn``, as [nextCandidateImplInto] and
  ## ``rfCrlf`` search it), and a lead string or a ``distExact`` is taken
  ## where Oniguruma takes another start on malformed input.
  searchImplBody(false)

proc nextCandidateImplInto*(
    ctx: MatchContext,
    subject: string,
    regex: Regex,
    start: int = 0,
    sameSubject: bool = false,
): int =
  ## A start at or after ``start`` with no match of ``regex`` beginning
  ## between ``start`` and it, or -1 when none can match: what
  ## [searchImplInto]'s skips and lead prefilter leave, with no attempt run.
  ## It also refuses by the byte before a start (``leadPrev``), which the
  ## search does not read, so it may lie past the first start the search
  ## tries.  It answers any later start up to it too, and -1 any later start
  ## at all.
  result = -1
  const stepLimit = DefaultStepLimit
  const maxRecursionDepth = DefaultMaxRecursionDepth
  const options: MatchOptions = {}
  searchImplBody(false, true)

proc searchImpl*(
    subject: string,
    regex: Regex,
    start: int = 0,
    stepLimit: int = DefaultStepLimit,
    maxRecursionDepth: int = DefaultMaxRecursionDepth,
    options: MatchOptions = {},
): Match =
  let ctx = newMatchContext(regex.captureCount)
  searchImplInto(
    ctx,
    subject,
    regex,
    result,
    start = start,
    stepLimit = stepLimit,
    maxRecursionDepth = maxRecursionDepth,
    options = options,
  )

proc searchBackwardImplInto*(
    ctx: MatchContext,
    subject: string,
    regex: Regex,
    m: var Match,
    start: int = -1,
    stepLimit: int = DefaultStepLimit,
    maxRecursionDepth: int = DefaultMaxRecursionDepth,
    options: MatchOptions = {},
) =
  ## In-place variant of ``searchBackwardImpl``.  Reuses ``ctx``.  An
  ## ``rfLineMode`` pattern goes to [searchBackwardLinesInto] instead.
  when not defined(release):
    assert rfLineMode notin regex.flags,
      "searchBackwardLinesInto takes a line-mode pattern"
  defer:
    releaseBorrowed(ctx)
  writeNotFound(m)
  ctx.steps = 0
  if callLimitRefuses(regex, maxRecursionDepth):
    noteScratchUsage(ctx)
    return
  # Quick reject: if the pattern requires a specific byte, check its presence.
  # ``extractRequiredByte`` only ever yields an ASCII byte of a literal
  # compared byte for byte: a case-sensitive one, or under ``(?i)`` one no
  # other character folds to.  So the byte has to occur literally for any
  # match to exist.
  if regex.requiredByte.valid and indexOfByte(subject, 0, regex.requiredByte.byte) < 0:
    noteScratchUsage(ctx)
    return
  # A match may run past ``start`` to the end, so the whole subject counts.
  if regex.requiredLit.kind != rlNone and requiredLitAbsent(ctx, subject, regex, 0):
    noteScratchUsage(ctx)
    return
  ctx.matchOptions = options
  var startPos =
    if start >= 0:
      min(start, subject.len)
    else:
      subject.len
  resetForRegex(ctx, subject, unsafeAddr regex, stepLimit, maxRecursionDepth)
  ctx.budgetOrigin = startPos
  searchBackwardScan()

proc searchBackwardImpl*(
    subject: string,
    regex: Regex,
    start: int = -1,
    stepLimit: int = DefaultStepLimit,
    maxRecursionDepth: int = DefaultMaxRecursionDepth,
    options: MatchOptions = {},
): Match =
  ## Search backward: try starting positions from right to left,
  ## return the first (rightmost) forward match found.
  ## If start >= 0, begin scanning from that position instead of the end.
  let ctx = newMatchContext(regex.captureCount)
  searchBackwardImplInto(
    ctx,
    subject,
    regex,
    result,
    start = start,
    stepLimit = stepLimit,
    maxRecursionDepth = maxRecursionDepth,
    options = options,
  )

proc matchAtImplInto*(
    ctx: MatchContext,
    subject: string,
    regex: Regex,
    m: var Match,
    pos: int = 0,
    stepLimit: int = DefaultStepLimit,
    maxRecursionDepth: int = DefaultMaxRecursionDepth,
    options: MatchOptions = {},
) =
  ## In-place variant of ``matchAtImpl``.  Reuses ``ctx``.  An ``rfLineMode``
  ## pattern goes to [matchAtLinesInto] instead.
  when not defined(release):
    assert rfLineMode notin regex.flags, "matchAtLinesInto takes a line-mode pattern"
  defer:
    releaseBorrowed(ctx)
    # Emptied here rather than up front, as in [searchImplBody]: a match
    # then grew it back, two out-of-line ``setLen`` calls an attempt that
    # matched and one an attempt that failed.  A raise leaves ``m`` not
    # found too.
    if not m.found and m.boundaries.len > 0:
      m.boundaries.setLen(0)
  m.found = false
  m.startChar = -1
  ctx.steps = 0
  if callLimitRefuses(regex, maxRecursionDepth):
    noteScratchUsage(ctx)
    return
  ctx.matchOptions = options
  # One attempt, whose budget ``resetForRegex`` sets: nothing to rerun.
  resetForRegex(ctx, subject, unsafeAddr regex, stepLimit, maxRecursionDepth)
  resetForPosition(ctx, pos, pos)
  if matchNode(ctx, regex.ast):
    writeFoundAttempt(ctx, m, pos)

proc matchAtImpl*(
    subject: string,
    regex: Regex,
    pos: int = 0,
    stepLimit: int = DefaultStepLimit,
    maxRecursionDepth: int = DefaultMaxRecursionDepth,
    options: MatchOptions = {},
): Match =
  ## Try to match only at the given position (no scanning).
  let ctx = newMatchContext(regex.captureCount)
  matchAtImplInto(
    ctx,
    subject,
    regex,
    result,
    pos = pos,
    stepLimit = stepLimit,
    maxRecursionDepth = maxRecursionDepth,
    options = options,
  )
