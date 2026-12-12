# Erdős 517, Fejér-gap variant and finite-order case

## Fejér-gap variant (Palomar package on this branch)

`Erdos517.erdos_517.variants.fejer` (Formal Conjectures statement verbatim) is proved
unconditionally in `Erdos517/Biernacki.lean`: a lacunary entire series with nonzero
coefficients and Fejér gaps (`∑ 1/nₖ < ∞`) takes every complex value infinitely often,
with no growth hypothesis. This is Biernacki's classical theorem (1928); the mathematics
is not novel, and this is not the first Lean formalization of the variant — Connor
Anderson's proof in lefttosolve2/open-math-agents (PR #8342, 27 November 2026) predates
it. The unrestricted Erdős 517 problem (Fabry gaps) remains open. `Challenge.lean`,
`Solution.lean`, `comparator.json` and `formalization.yaml` at the root form the
Palomar submission package for exactly the three Fejér theorems named in
`comparator.json`; the finite-order results below are not claimed in that submission.

## Finite-order case

A Lean 4 proof (Lean v4.35.0-rc2, Mathlib v4.35.0-rc2) of Pólya's theorem: a lacunary entire series
with nonzero coefficients, Fabry gaps and finite order takes every complex value infinitely often.
This is the finite-order case of Erdős Problem 517 (https://www.erdosproblems.com/517), which is open
in general. See NOTES.md.

    lake build

## Finite lower order

`Erdos517.erdos_517.variants.finite_lower_order` matches the statement proposed in
[Formal Conjectures #9698](https://github.com/google-deepmind/formal-conjectures/pull/9698)
and credited there to [Sons (1970), Corollary 5](https://doi.org/10.1112/plms/s3-21.3.525).
Only a fixed power-exponential bound on arbitrarily large circles is required.
If there are finitely many preimages, factor `f-w=P exp q`. On each sufficiently large
good circle `|P| ≥ 1`, so the maximum-modulus principle bounds `Re q` on its disk.
Borel–Carathéodory and Cauchy estimates force high derivatives of `q` to vanish.
The resulting polynomial differential equation contradicts arbitrarily wide gaps.
This still does not cover the unrestricted Erdős problem.
