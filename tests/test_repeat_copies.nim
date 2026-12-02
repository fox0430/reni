import std/unittest

import ../reni
import ./helpers

# What a small repeat answers now that it runs as Oniguruma's copies; the
# shape the compiler leaves behind is in ``test_engine_passes.nim``.  Its own
# file because ``test_engine.nim`` is at ``refc``'s 3500 module-level globals.

suite "the iterations Oniguruma writes out run with no empty check":
  # A small repeat compiles to copies of its body there, so an iteration that
  # matched empty does not stop it; a longer one loops with the check on
  # every iteration.  Every answer below is libonig 6.9.10's.

  test "a required iteration after an empty one still runs":
    # The first ``^.*`` gives everything back, the second takes it.
    check search("ab", re("(?:^.*){2}")).matchSpan == 0 .. 2
    check search("ab", re("(?:^.*){3}")).matchSpan == 0 .. 2
    # Four copies are past ten operations: a loop, which stops there.
    check search("ab", re("(?:^.*){4}")).matchSpan == 0 .. 0
    check search("ab", re("(?:\\B.*){2}")).matchSpan == 1 .. 2
    check search("ba", re("(?:\\G.*){3,}")).matchSpan == 0 .. 2
    check search("abab", re("(?i:\\G.*){2,3}")).matchSpan == 0 .. 4
    let lazy = search("aa", re("(^.*){2,}?"))
    check lazy.matchSpan == 0 .. 2
    check lazy.boundaries[1] == 0 .. 2

  test "the branch that matched empty leaves the next iteration its turn":
    check search("ax", re("(?i:a|^){2}x")).matchSpan == 0 .. 2
    # The look-ahead makes the body six operations: twelve copies, a loop.
    check not search("ax", re("(?i:a|(?=a)){2}x")).found

  test "a first iteration that set a group lets the next one read it":
    let m = search("a", re("^(?:\\1a|())+$"))
    check m.matchSpan == 0 .. 1
    check m.boundaries[1] == 1 .. 1
    check search("a", re("^(?:\\1a|())++$")).matchSpan == 0 .. 1
    check search("a", re("^(?:\\1a|())+?$")).matchSpan == 0 .. 1
    # Two copies of six operations are past ten: a loop, as ``*`` is.
    check not search("a", re("^(?:\\1a|()){1,2}$")).found
    check not search("a", re("^(?:\\1a|())*$")).found

  test "inside a look-behind or an absent operator too":
    check search("ax", re("(?<=(?i:a|^){2})x")).matchSpan == 1 .. 2
    check search("abx", re("(?<=(?:^.*){2})x")).matchSpan == 2 .. 3
    check not search("abxb", re("(?<!(?i:^.*){3}).")).found
    check search("baa\n", re("(?~(?:^[ab]*){2,}$)a")).matchSpan == 1 .. 3
    # Oniguruma refuses a look-behind as a condition (-113); reni takes it,
    # and answers as the look-behind does written on its own.
    check search("ax", re("(?(?<=(?i:a|^){2})x|y)")).matchSpan == 1 .. 2

  test "a (?i) elsewhere leaves a scope that does not fold sized as it is":
    check search("éx", re("(?-i:é|^){2}x")).matchSpan == 0 .. 3
    check search("éx", re("(?i:z)|(?-i:é|^){2}x")).matchSpan == 0 .. 3
    check search("éx", re("(?i)z|(?-i:é|^){2}x")).matchSpan == 0 .. 3
    check search("éx", re("(?-i:é|^){2}x", {rfIgnoreCase})).matchSpan == 0 .. 3
