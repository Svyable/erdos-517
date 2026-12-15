# Single-use transport across overlapping repair windows

**Lean finite bridge. Not a solution to unrestricted Erdős #517.**

The apex still asks about every fiber of an entire series with Fabry gaps,
[Formal Conjectures source](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/517.lean).
The nested exact-vanishing constructions in PRs #76 and #77 show that selected
sparse windows can have zero local defect even for one fixed entire function.
They do not have globally zero upper support density.

## Exact interface

Let S be the finite set of actual supported repair indices and let each
request i have an interval [lo i, hi i]. The available set is the intersection
of S and that interval. Requests may repeat the same window (for example, to
encode integer demand). Then each request can be assigned a distinct actual
index if and only if:

1. Every request has a nonempty available set.
2. For each interval [a,b], the number of requests whose entire available set
   lies in S ∩ [a,b] is at most the number of supported indices in [a,b].

The nonemptiness check also handles empty supports and reversed windows. Using
lo i = d i + 1 realizes the Taylor repair convention (d i, M i].

## Why arbitrary Hall subsets reduce to intervals

Take any subfamily J, and put U equal to its union of eligible indices. If U
contains every point of S between its first and last point, the interval test
directly bounds the size of J. Otherwise select a supported index m between
the extremes missing from U. No request in J can have eligible points on both
sides: its original interval would then contain m. The left and right
subfamilies are both strictly smaller, and their available sets are disjoint.
Apply induction and add. Hall's theorem supplies a distinct assignment.

The finite checker compares this criterion with independent direct search on
all supports in universes of size up to six and up to three requests, including
duplicate windows, empty cases, and a genuine obstruction invisible to
one- and two-request checks.

## What this does not give

The analytic repair demands have not been reduced to this unit-capacity
model. In particular the quotient/root constraints may make only a
noninterval subset eligible, or allow one coefficient to contribute to
several constraints. Neither an interval overload nor global Fabry
contradiction follows without the missing analytic theorem: extract
single-use interval demands on the same function strong enough to overload
the actual support. The reported finite Hall result does not assume or
assert that extraction.

Replay: `bash research/global-repair-transport-517/verify.sh` with the
repository's pinned Lean and cached Mathlib.
