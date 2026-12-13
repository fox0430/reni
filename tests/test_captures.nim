import std/[unittest, strutils]

import ../reni
import ./helpers

# What a group reads as a match goes on and backtracks: an empty iteration
# that moves one, a group not yet closed, the names that stand for several,
# and the undo a capture carries in place of a snapshot.  Its own file
# because ``test_engine.nim`` is at ``refc``'s 3500 module-level globals.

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

suite "a look-ahead with nothing below it keeps no rollback":
  # A positive look-ahead met with no choice below it, in the attempt's own
  # machine, takes no capture snapshot: a failure past it fails the attempt,
  # and the next attempt starts from cleared groups.  Answers are libonig's.

  test "a failed attempt leaves nothing for the next":
    # At 0 the body sets both groups and ``\w\s`` fails; at 2 group 2 does
    # not take part, and must not read as the ``1`` the first attempt left.
    let m = search("a1b ", re("(?=(\\w)(\\d)?)\\w\\s"))
    check m.matchSpan == 2 .. 4
    check m.boundaries[1] == 2 .. 3
    check m.boundaries[2] == UnsetSpan

  test "past the look-ahead the groups read as it left them":
    let m = search("ab", re("(?=(a)(b))\\1\\2"))
    check m.matchSpan == 0 .. 2
    check m.boundaries[1] == 0 .. 1
    check m.boundaries[2] == 1 .. 2

  test "a whole pattern of one look-ahead over many groups":
    let pattern = "(?=" & "(x)?".repeat(20) & "(a)(b)?)"
    # The failed attempt at 0 writes group 1, so the attempt that matches
    # starts from the many-slot clear in ``resetForPosition``.
    let m = search("xzax ab", re(pattern))
    check m.matchSpan == 2 .. 2
    check m.boundaries[21] == 2 .. 3
    check m.boundaries[22] == UnsetSpan
    for i in 1 .. 20:
      check m.boundaries[i] == UnsetSpan

  test "a look-ahead below a choice still rolls back":
    # The alternation's second branch must not see the groups the
    # look-ahead in the first one wrote.
    let m = search("ab", re("(?:(?=(a)(b))ax|ab)"))
    check m.matchSpan == 0 .. 2
    check m.boundaries[1] == UnsetSpan
    check m.boundaries[2] == UnsetSpan
