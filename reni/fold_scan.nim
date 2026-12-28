## The search of a pattern whose region starts from a string, mostly caseless
## (``Regex.regionFold``): ``engine``'s ``searchImplInto`` with the region's
## occurrences looked for by [findRegionFold] rather than ``memchr``.  And of
## one the scan walks characters for a lead string for (``Regex.leadLit``):
## with no ``regionFold`` its region starts from the required byte, by
## ``memchr``, where the string does not hold that byte.  Without it
## ``(?:\bfn |fn mut )[^;]*;`` runs into the step limit past the last ``;``.
##
## Its own module, out of ``engine``'s translation unit, as ``word_edge``
## is: a second form of the scan in ``engine``, or a branch to it at the top
## of ``searchImplInto``, cost every bench item 0.6-1.1% more instructions
## (gcc's register use and inlining in ``searchImplInto``; 2026-12-04).
## The callers in ``api`` pick it.

import std/importutils
import types, byte_scan
import engine {.all.}

privateAccess(MatchContext)

proc searchFoldInto*(
    ctx: MatchContext,
    subject: string,
    regex: Regex,
    m: var Match,
    start: int = 0,
    stepLimit: int = DefaultStepLimit,
    maxRecursionDepth: int = DefaultMaxRecursionDepth,
    sameSubject: bool = false,
    options: MatchOptions = {},
    lastStart: int = int.high,
) =
  ## ``searchImplInto`` for a pattern with ``altScan``: a ``regionFold``, or
  ## a lead string the scan walks characters for, whose region is then the
  ## required byte's.  A ``distExact`` goes to
  ## ``dist_scan``'s ``searchDistInto`` instead; the callers in ``api`` pick:
  ## tested here, the branch cost a ``regionFold`` item +0.98% instructions.
  ##
  ## No start past ``lastStart`` is tried: ``dist_scan``'s hand-over stops
  ## short of a malformed byte so.
  when not defined(release):
    assert regex.altScan
  ctx.scanLastStart = lastStart
  searchImplBody(true)
