# Erdős #517 — Rouché coefficient control on the barrier support

**Status: criterion + obstruction. The unrestricted Fabry statement is
NOT proved; the main statement remains unproved.** Lean:
`RoucheCoeff517.lean` in this directory (standard axioms, zero sorry;
workflow `.github/workflows/rouche-coeff-517.yml`).

Context: Fejér variant proved unconditionally (merged #26, independent
proof #28); barrier `b j = ⌈j log (j+2)⌉₊` is Fabry not Fejér and main
⟺ divergent-reciprocal case modulo Fejér (merged #29); support-only
polylog root control killed by `X^n − 1` (merged #30, `97c369b`). The
residual from #30 was Rouché tail domination
`|F − P_N| < |P_N|` on a circle of radius `≫ exp(c·S(N))`, polylog on
the barrier, via coefficient control. This note runs that test.

## Crossed (Lean)

1. **Dominant-monomial Rouché criterion**
   (`dominant_monomial_countRoots`): if
   `∑_{k≠m} ‖a_k‖ r^k < ‖a_m‖ r^m` then `p` has exactly `m` roots in
   `‖z‖ < r` with multiplicity (via the repo's polynomial Rouché,
   `Erdos517.rouche`). This is the exact coefficient condition that
   flips a root-count argument — one term must beat everything else
   on some circle.

2. **Decay-only coefficient control killed on the barrier**
   (`exists_entire_barrier_no_rouche_tail_domination`). There is an
   entire series supported exactly on `b j = ⌈j log (j+2)⌉₊`, all
   coefficients nonzero, with **super-geometric decay**
   `‖coeff j‖ ≤ exp(−(R·b j))` eventually for every `R`, such that for
   every fixed `c > 1` — in particular every root-escape exponent
   `c = m/(m−D) > 1` — Rouché tail domination at radius
   `exp(c·log log (N+16)) = (log (N+16))^c` fails for all large `N`:
   at the positive point of the circle, the tail strictly exceeds the
   whole Taylor section (`section_lt_term_eventually`: even the first
   omitted term alone beats the section).

   Construction: coefficients `exp(−D_j)` with exact increments
   `D_{j+1} − D_j = (b_{j+1} − b_j)·ψ(j+1)`, `ψ(j) = log log (j+16)`.
   Relative decay per unit exponent is exactly `ψ → ∞` (hence entire,
   super-geometric), but at the `log log` rate that any polylog radius
   exponent `c > 1` outruns. Term logs at radius `exp(c·ψ N)` increase
   in `j` up to `N`, and the last increment is at least
   `(log (N+2) − 1)(c−1)ψ N ≫ log N`, beating the cost of summing the
   `N` section terms. Barrier gaps `b_{j+1} − b_j ≥ log (j+3) − 1`
   (`barrier_gap_lower`) are the load-bearing estimate.

## What this kills / does not kill

- **Killed:** deriving Rouché tail domination at polylog radius from
  entireness + Fabry/barrier support + coefficient decay at any fixed
  rate (Cauchy-estimate control `|a_j| ≤ M(R)/R^{b_j}` included: the
  example beats every fixed `R`). Together with #30: neither support
  shape nor coefficient size controls section roots/tails; only
  *relative* coefficient control can.
- **Not killed:** candidate 1 under the finite-fiber hypothesis. The
  example is not exhibited as `P·e^g` with finite fiber, and no
  finite-fiber claim is made for it — consistent with #517.
  Finite fiber must force the relative decay
  `(D_{j+1} − D_j)/(b_{j+1} − b_j)` to exceed `c·log log j`
  infinitely often, for the relevant `c = m/(m−D)`.

## Residual / next flip

Prove or refute: if `F = P·e^g`, `g` transcendental, `supp F ⊆ {b j}`,
then `limsup_j (D_{j+1} − D_j)/((b_{j+1} − b_j)·log log j) > 1`
(equivalently relative decay beats the barrier scale infinitely
often), where `D_j = −log|a_j|`. A proof at any threshold `c > 1`
gives tail domination at radius `(log N)^c` along a subsequence and
revives candidate 1; a model with ratio `→ 1` and finite fiber is a
#517 counterexample candidate. Bridge intersections: complex
analysis (Rouché/argument principle, lacunary entire functions) ×
number theory (barrier support, reciprocal-sum scale `log log`) ×
formal verification (Lean/Mathlib, standard axioms only).

Main statement: unproved, untouched.
