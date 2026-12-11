# Erdős #517 — polylog-radius root-count: support-only form killed

**Status: obstruction. The unrestricted Fabry statement is NOT
proved; no root-count upper bound for sections of a finite-fiber
entire function is proved.** Lean: `RootCount517.lean` (standard
axioms, zero sorry; workflow `.github/workflows/root-count-517.yml`).

## What was attacked
Candidate 1 of `research/barrier-517/BARRIER-517.md` §4: an upper
bound `≤ D*` on the root count of the Taylor section `P_N` in a disc
of radius `r_N → ∞`, `r_N ≫ exp(c·S(N))` (polylog on the barrier
support `b j = ⌈j log (j+2)⌉₊`), "using only Fabry gaps", to
contradict root escape `≥ D*+1`.

## Killed (Lean)
The support-only form is false, with bounded coefficients:
`sparseSection n = X^n - 1` has support in `{0, n}`
(`sparseSection_coeff_eq_zero`), exactly `n` roots counting
multiplicity (`sparseSection_card_roots`), and every root on the
unit circle (`sparseSection_root_norm`), hence inside every
polylog-radius disc. `not_bounded_root_count_of_support_only`:
no constant bounds root count of two-term sparse sections.
At `n = b j` this is a section shape for the barrier support, with
root count `~ j log j → ∞` in the unit disc. The degree bound
`root_count_le_natDegree` is the only support-only bound and it is
sharp at sparsity two — no `o(degree)` improvement from Fabry gaps.

## Why this does not kill candidate 1 outright
`X^n - 1` is not exhibited as a section of a finite-fiber entire
`F = P·e^g` with Fabry support: adding a tail that is small on the
unit circle preserves `~n` zeros of `F` near it (Rouché), so such an
`F` has a huge fiber, consistent with #517. The missing input is
exactly coefficient control from the finite-fiber hypothesis:
tail domination `|F - P_N| < |P_N|` on some circle of radius
`≫ exp(c·S(N))` (then Rouché identifies section root count with
fiber count `≤ D*`), or a direct coefficient-decay consequence of
`F = P·e^g`, `supp F ⊆ {n_k}`.

## Residual / next flip
Prove or refute: for `F = P·e^g` transcendental `g`, Fabry support,
infinitely many `N` admit a circle radius `r_N ≫ exp(c·S(N))` with
Rouché tail domination. On the barrier support this is polylog
radius vs coefficient decay `|a_j| ≤ M(R)/R^{b_j}`; the tension is
`M(R)` (infinite order) against `(r_N/R)^{b_j}`. A refutation needs
a model `P·e^g` supported in `b` whose sections keep `≫ D*` roots
in polylog discs — that model is a #517 counterexample candidate.
Main statement and `δ`-type conclusions: unproved, untouched.
