## What ``import reni`` alone gives a caller, and what it does not.
##
## This is the only test that imports nothing below the package module, so it
## sees the library the way user code does; adding an import would defeat it.
## The positive half is the README's usage section, so the two cannot drift
## apart silently; the negative half pins the internals as reachable through
## ``reni/types`` and not through ``reni``.

import std/[hashes, options, sequtils, strutils, typedthreads, unittest]

import reni

suite "the public API is what the README documents":
  test "search reports the whole match and each group":
    let m = search("hello world", re("(\\w+)\\s(\\w+)"))
    check m.found
    check m.boundaries[0] == 0 .. 11
    check m.boundaries[1] == 0 .. 5
    check m.boundaries[2] == 6 .. 11

  test "named captures are read back by name":
    let r = re("(?<user>\\w+)@(?<host>\\w+)")
    let m = search("user@host", r)
    check m.found
    check captureText(m, "user", "user@host", r) == some("user")
    check captureText(m, "host", "user@host", r) == some("host")
    check captureIndex(r, "host") == 2
    check r.captureCount == 2
    check r.namedCaptures.len == 2
    check r.pattern == "(?<user>\\w+)@(?<host>\\w+)"

  test "matchAt anchors at a position":
    let m = matchAt("abcabc", re("abc"), pos = 3)
    check m.found
    check m.boundaries[0] == 3 .. 6

  test "searchIntoCtx and matchAtIntoCtx share one proc type":
    # Callers pick one of the two by a flag, as matter does.
    for anchored in [false, true]:
      let probe = if anchored: matchAtIntoCtx else: searchIntoCtx
      let ctx = newMatchContext(0)
      var m: Match
      check probe(
        ctx,
        "xabc",
        re("abc"),
        m,
        1,
        DefaultStepLimit,
        DefaultMaxRecursionDepth,
        {},
        false,
      )
      check m.boundaries[0] == 1 .. 4

  test "searchBackward finds the last match":
    let m = searchBackward("abcabc", re("abc"))
    check m.found
    check m.boundaries[0] == 3 .. 6

  test "findAll walks every match":
    check toSeq(findAll("ab12cd34", re("\\d+"))).len == 2

  test "replace takes a template or a callback":
    check replace("2025-04-05", re("(\\d+)-(\\d+)-(\\d+)"), "$2/$3/$1") == "04/05/2025"
    check replace(
      "hello",
      re("\\w+"),
      proc(m: Match, s: string): string =
        let b = m.boundaries[0]
        s[b.a].toUpperAscii & s[b.a + 1 ..< b.b],
    ) == "Hello"

  test "split keeps what the groups captured":
    check split("a,b,,c", re(",")) == @["a", "b", "", "c"]
    check split("a1b2c", re("(\\d)")) == @["a", "1", "b", "2", "c"]

  test "line mode searches each line as a subject of its own":
    let r = re(r"(\w+\s+){2}\w+\(", {rfLineMode})
    check search("a b\nc(\nd e f(", r).matchSpan == 7 .. 13
    check search("a b\nc(\nd e f(", re(r"(\w+\s+){2}\w+\(")).matchSpan == 0 .. 6
    expect RegexError:
      discard re(r"a\nb", {rfLineMode})

  test "rfCrlf leaves a line's last CR out of it":
    let crlf = re(r"\w+$", {rfLineMode, rfCrlf})
    check search("ab\r\ncd\r\n", crlf).matchSpan == 0 .. 2
    expect RegexError:
      discard re(r"a\rb", {rfLineMode, rfCrlf})
    expect RegexError:
      discard re(r"a", {rfCrlf})

  test "rfWordBeginEnd reads \\< and \\> as word edges":
    check search("a foo", re(r"\<foo\>", {rfWordBeginEnd})).matchSpan == 2 .. 5
    check not search("a foo", re(r"\<foo")).found

  test "rfSmartCase folds a pattern with no uppercase literal":
    check search("FOO", re("foo", {rfSmartCase})).found
    check not search("FOO", re("Foo", {rfSmartCase})).found

  test "hasUpperLiteral answers for a front end's own smart case":
    check hasUpperLiteral("Foo")
    check not hasUpperLiteral(r"\p{Lu}foo")
    check not hasUpperLiteral(r"^\p{Ll}+$")

  test "rfSimpleCaseFold folds one character for one":
    check search("STRASSE", re("straße", {rfIgnoreCase})).found
    check not search("STRASSE", re("straße", {rfIgnoreCase, rfSimpleCaseFold})).found
    check search("STRAßE", re("straße", {rfIgnoreCase, rfSimpleCaseFold})).found
    check not search("STRAẞE", re("straße", {rfIgnoreCase, rfSimpleCaseFold})).found

  test "a step limit is reported as RegexLimitError":
    expect RegexLimitError:
      discard search("aaaaaaaaaaaaaaaaaaaaaaaaab", re("(a+)+$"), stepLimit = 1000)

  test "a bad pattern is reported as RegexError":
    expect RegexError:
      discard re("(")

  test "flags reach the caller as a set":
    let r = re("a", {rfIgnoreCase})
    check rfIgnoreCase in r.flags
    check search("A", r).found

  test "flags hold a flag group spanning the pattern":
    check rfIgnoreCase notin re("(?-i)a", {rfIgnoreCase}).flags
    check rfIgnoreCase in re("(?i)a").flags
    check rfIgnoreCase in re("(?i)Foo", {rfSmartCase}).flags
    check rfIgnoreCase notin re("Foo", {rfSmartCase}).flags

  test "a span compares against a slice and prints":
    check span(1, 3) == 1 .. 3
    check $span(1, 3) == "1 .. 3"
    check UnsetSpan.a < 0

  test "the step and recursion limits are named constants":
    check DefaultStepLimit > 0
    check DefaultMaxRecursionDepth > 0

  test "a caller-owned MatchContext is reusable across searches":
    let ctx = newMatchContext()
    var m: Match
    searchIntoCtx(ctx, "abcabc", re("b"), m)
    check m.matchSpan == 1 .. 2
    searchIntoCtx(ctx, "abcabc", re("c"), m)
    check m.matchSpan == 2 .. 3

# The README's "Threads" section.  Every entry point that compiles or runs a
# pattern is called from a ``{.thread.}`` proc, so this file stops compiling
# if one of them stops being ``gcsafe``.  A worker cannot use ``check``
# (``check`` is not ``gcsafe``): it folds every answer into a hash, and the
# main thread compares it with its own.

const
  ThreadSubject = "Fo1 bar22 baz333\r\nqux4 éa5"
  ThreadPatterns = [
    "\\d+", "(?<w>[a-z]+)(\\d+)", "(?i)ba(?=[rz])", "(?<!o)\\d", "^\\w+$", "\\b\\p{L}+"
  ]
  ThreadFlags = [{}, {rfLineMode, rfCrlf}]
  ThreadRuns = ThreadPatterns.len * ThreadFlags.len

var threadAnswers: array[ThreadRuns, Hash]

proc everyEntryPoint(run: int): Hash =
  ## Each public entry point on pattern ``run``, its answers hashed.
  let r =
    re(ThreadPatterns[run div ThreadFlags.len], ThreadFlags[run mod ThreadFlags.len])
  let s = ThreadSubject
  var h: Hash = hash(r.captureCount) !& hash(captureIndex(r, "w"))
  h = h !& hash(hasUpperLiteral(r.pattern, ThreadFlags[run mod ThreadFlags.len]))
  let fm = search(s, r)
  h = h !& hash($fm.boundaries) !& hash(fm.groupCount)
  if fm.found:
    h = h !& hash($captureSpan(fm, 0)) !& hash(captured(fm, 0))
    h = h !& hash($captureText(fm, 0, s)) !& hash($consumedSpan(fm))
  h = h !& hash($searchBackward(s, r).boundaries) !& hash($matchAt(s, r, 4).boundaries)
  let ctx = newMatchContext()
  var m: Match
  h = h !& hash(searchIntoCtx(ctx, s, r, m, 2)) !& hash($m.boundaries)
  h = h !& hash(searchBackwardIntoCtx(ctx, s, r, m)) !& hash($m.boundaries)
  h = h !& hash(matchAtIntoCtx(ctx, s, r, m, 4)) !& hash($m.boundaries)
  for fa in findAll(s, r):
    h = h !& hash($fa.boundaries)
  var sc = initMatchScanner(s)
  while scanNext(sc, ctx, s, r, m):
    h = h !& hash($takeGap(sc, m))
  h = h !& hash($takeTail(sc, s)) !& hash(nextRunePos(s, 22))
  h = h !& hash(replace(s, r, "<$0>"))
  h =
    h !&
    hash(
      replace(
        s,
        r,
        proc(m: Match, s: string): string =
          $m.boundaries[0],
      )
    )
  h = h !& hash(split(s, r))
  !$h

proc answerInThread(run: int) {.thread.} =
  threadAnswers[run] = everyEntryPoint(run)

suite "next candidate start":
  test "the README's example":
    let ctx = newMatchContext()
    let r = re(r"foo\d")
    check nextCandidateIntoCtx(ctx, "a foo foo1", r) == 2
    check nextCandidateIntoCtx(ctx, "a foo foo1", r, start = 3) == 6
    check nextCandidateIntoCtx(ctx, "no match", r) == -1

  test "no match begins before the answer":
    # Every match ``search`` finds is at a candidate, and the walk over the
    # candidates reaches each one.
    let ctx = newMatchContext()
    let subject = "let x = a?.b<T>(c) /* d */ / 2; return /re/g; \u00e9t\u00e9"
    for pat in [
      r"(?<=[(=,])\s*(\w+)?", r"[_$[:alpha:]][_$[:alnum:]]*", r"\bre", r"/(?![/*])",
      r"(?=\w)\b", r"x(?=y)", r"\Aq", r"\s*$", r"(?i)RETURN",
    ]:
      let r = re(pat)
      var starts: seq[int]
      var p = 0
      while p <= subject.len:
        let m = search(subject, r, start = p)
        if not m.found:
          break
        starts.add m.matchSpan.a
        p = nextRunePos(subject, m.matchSpan.a)
      var cands: seq[int]
      p = 0
      while p <= subject.len:
        let c = nextCandidateIntoCtx(ctx, subject, r, p, sameSubject = p > 0)
        if c < 0:
          break
        check c >= p
        cands.add c
        if c >= subject.len:
          break
        p = nextRunePos(subject, c)
      checkpoint pat
      for s in starts:
        check s in cands

  test "a pattern led by \\G answers its start alone":
    # ``\G`` holds at the start a search is asked from, so an answer for one
    # start says nothing of the next: every start is its own candidate.
    let ctx = newMatchContext()
    check nextCandidateIntoCtx(ctx, "x foo", re(r"\Gfoo"), 0) == 0
    check nextCandidateIntoCtx(ctx, "x foo", re(r"\Gfoo"), 2) == 2
    check nextCandidateIntoCtx(ctx, " ab", re(r"\G\w+"), 0) == 0
    check search(" ab", re(r"\G\w+"), start = 1).found

  test "the end after a truncated last character is a candidate":
    # The scan steps past a lead byte by the length it declares and stops
    # short of an end it would overshoot, but ``nextRunePos`` stops at the
    # end, and a search asked from there tries it.
    let ctx = newMatchContext()
    let s = "\xC3\xA9\xC3\xA9\xC3"
    check nextRunePos(s, 4) == 5
    check search(s, re"$", start = 5).found
    for p in 0 .. 4:
      check nextCandidateIntoCtx(ctx, s, re"$", p) == 5
    check nextCandidateIntoCtx(ctx, s, re"x", 0) == -1

  test "an answer given without a search drops the region memo":
    # A call without the ``sameSubject`` promise drops what the last call
    # kept, also when it answers ``start`` without searching.
    let ctx = newMatchContext()
    let r = re"(?:[a-z][0-9])+"
    for other in [re("b", {rfLineMode}), re"\Gb"]:
      var s = newStringOfCap(64)
      s.add " aab!b2!2 x91b"
      var m: Match
      check searchIntoCtx(ctx, s, r, m)
      check m.boundaries[0] == 5 .. 7
      s[7] = 'a'
      check nextCandidateIntoCtx(ctx, s, other, 0) == 0
      check searchIntoCtx(ctx, s, r, m, sameSubject = true)
      check m.boundaries[0] == 5 .. 9

  test "a start past the subject is refused":
    expect ValueError:
      discard nextCandidateIntoCtx(newMatchContext(), "ab", re("a"), start = 3)

suite "threads":
  test "each thread compiles and runs its own Regex":
    var threads: array[ThreadRuns, Thread[int]]
    for run in 0 ..< ThreadRuns:
      createThread(threads[run], answerInThread, run)
    joinThreads(threads)
    for run in 0 ..< ThreadRuns:
      check threadAnswers[run] == everyEntryPoint(run)

suite "the internals are not part of that API":
  # Each of these is reachable by importing ``reni/types`` -- which is how
  # ``test_parser`` inspects a tree -- and unreachable from here. The point is
  # not secrecy; it is that changing them is not an API change.
  test "the AST type and its kinds are not exported":
    check not declared(Node)
    check not declared(NodeKind)
    check not declared(NodeId)
    check not declared(childNodes)

  test "the accessors that hand out the compiled tree are not exported":
    let r = re("a")
    check not compiles(r.ast)
    check not compiles(r.nodes)
    check not compiles(r.groupBodies)
    check not compiles(r.leadRun)
    check not compiles(r.leadLeaf)
    check not compiles(r.groupFlags)

  test "the compiled flags cannot be changed from outside":
    # ``flags`` was a public field once, so ``r.flags = ...`` compiled -- and
    # left the flags disagreeing with ``firstCharInfo`` / ``literalScan`` /
    # ``requiredByte``, which were computed from them at compile time. The
    # pattern below then reported ``rfIgnoreCase`` while still not matching
    # "ABC". Reading them is still part of the API.
    var r = re("abc")
    check not compiles(r.flags = r.flags + {rfIgnoreCase})
    check rfIgnoreCase notin r.flags
    check search("ABC", re("abc", {rfIgnoreCase})).found

  test "the per-group flags cannot be cleared from outside":
    # They were a public field once, so ``r.groupFlags = @[]`` compiled. The
    # matcher reads the seq under a bounds check, so clearing it did not
    # crash: a call into a group just stopped restoring the flags the group
    # was defined under, and the pattern below quietly stopped matching "aA".
    var r = re("(?i)(a)(?-i)\\g<1>")
    check not compiles(r.groupFlags = @[])
    check search("aA", r).found

  test "the passes that build a Regex are not exported":
    check not declared(initRegex)
    check not declared(numberNodes)
    check not declared(resolveNameRefs)

  test "the matcher's own analyses and tables are not exported":
    check not declared(lengthBounds)
    check not declared(extractFirstChar)
    check not declared(extractSearchFirstChar)
    check not declared(AsciiClassTable)
    check not declared(PosixClassName)

suite "the README's export list is the whole export list":
  # The tests above call most of what the README promises, but not all of it:
  # the scanner and several accessors were listed and never named, so dropping
  # their export broke a user's build and nothing here. Each name below is
  # touched for its mere existence, which is what the list actually claims.
  template mustExport(name: untyped) =
    checkpoint astToStr(name)
    check declared(name)

  # ``declared`` only asks whether *some* symbol of that name is in scope, so a
  # name an imported std module also exports passes on that module's symbol
  # alone and pins nothing here.  Such a name is pinned by a call only reni's
  # overload can take.
  template mustExportCall(call: untyped) =
    checkpoint astToStr(call)
    check compiles(call)

  test "compiling a pattern":
    mustExport re
    mustExport Regex
    mustExport RegexFlag
    mustExport RegexFlags
    mustExport rfCaptureGroup
    mustExport rfLineMode
    mustExport rfCrlf
    mustExport rfWordBeginEnd
    mustExport rfSmartCase
    mustExport hasUpperLiteral
    mustExport rfSimpleCaseFold
    mustExport pattern
    mustExport flags
    mustExport captureCount
    mustExport namedCaptures
    mustExport captureIndex

  test "running one":
    mustExport MatchOption
    mustExport MatchOptions
    mustExport moNotBeginString
    mustExport moNotBeginPosition
    mustExport search
    mustExport searchBackward
    mustExport matchAt
    mustExport findAll
    mustExportCall replace("a", re("a"), "b")
    mustExportCall split("a", re("a"))
    mustExport searchIntoCtx
    mustExport searchBackwardIntoCtx
    mustExport matchAtIntoCtx
    mustExport nextCandidateIntoCtx
    mustExport MatchContext
    mustExport newMatchContext
    mustExport MatchScanner
    mustExport initMatchScanner
    mustExport scanPos
    mustExport scanNext
    mustExport takeGap
    mustExport takeTail

  test "reading a result":
    mustExport Match
    mustExport matchSpan
    mustExport captureSpan
    mustExport captureText
    mustExport captured
    mustExport groupCount
    mustExport consumedSpan
    mustExport Span
    mustExport span
    mustExport UnsetSpan

  test "the Match fields the README names":
    let m = search("abc", re("b"))
    check m.found
    check m.boundaries.len == 1
    check m.startChar == 1

  test "walking a subject by hand":
    mustExport nextRunePos
    # ``advanceAfterMatch`` is deprecated, so it is named rather than called.
    mustExport advanceAfterMatch

  test "limits and errors":
    mustExport DefaultStepLimit
    mustExport SearchStepsPerByte
    mustExport DefaultMaxRecursionDepth
    mustExport RegexError
    mustExport RegexLimitError
