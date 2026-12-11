# Erdős Problem 517, Fejér-gap variant: an independent second proof

This folder is a self-contained Lake project (Lean v4.36.0, Mathlib `fc4f59e`) with a second,
independent Lean proof of the Fejér variant. The repository's main proof is
`Erdos517/Biernacki.lean` (PR #26), which goes through Mahler measure and the sharp derivative
inequality. This one is shorter (about 1,160 lines), uses neither, and shares no code with it, so
the two cross-check each other. Build it from this folder with `lake exe cache get && lake build`.
It is not part of the root package or of its Palomar submission.

A Lean 4 proof of `Erdos517.erdos_517.variants.fejer` from Formal Conjectures: if
`f(z) = ∑ aₖ z^{nₖ}` for every `z ∈ ℂ`, with `n` strictly increasing, `∑ 1/nₖ < ∞` and `aₖ ≠ 0`
for all `k`, then `f` takes every value infinitely often. The result is due to Biernacki (1928).
There is no finite-order hypothesis.

```
'Erdos517.erdos_517.variants.fejer' depends on axioms: [propext, Classical.choice, Quot.sound]
```

No `sorry` outside `Challenge.lean`, no `native_decide`. `Challenge.lean` states the theorem over
Mathlib alone. Its statement and the two gap definitions are copied verbatim from Formal Conjectures
(`FormalConjectures/ErdosProblems/517.lean` and `FormalConjecturesForMathlib/Analysis/HasGaps.lean`).

## The proof

The argument is direct and elementary. It uses no Nevanlinna theory and no Grace-type theorem.

1. **Reduction.** After subtracting the value and dividing by a power of `z`, it is enough to show
   that `G(z) = b₀ + ∑ βₖ z^{eₖ}` has infinitely many zeros, where `b₀ ≠ 0`, `βₖ ≠ 0`,
   `1 ≤ e₀ < e₁ < …` and `∑ 1/eₖ < ∞` (`E517.shift_zeros`, `E517.fejer`).
2. **Root counting** (`Analytic.lean`). For entire `F` and `G` with `Re (F/G) > 0` on a circle,
   `∮ F'/F = ∮ G'/G`, because `log (F/G)` is a primitive of the difference. For polynomials the
   integral counts roots, so this is Rouché's theorem for polynomials.
3. **Partial sums** (`Series.lean`, `Bounds.lean`). Suppose `G` has finitely many zeros, all in
   `‖z‖ < ρ₀`. The partial sums `P_K` converge to `G` uniformly on discs. So for large `K`, `P_K`
   has a fixed number `m` of roots in `‖z‖ < ρ₀` and none in `ρ₀ ≤ ‖z‖ ≤ R`, for any chosen `R`.
4. **Operators** (`Step.lean`). Apply `Q ↦ Q − z Q′ / e_l` for `l = K−1, …, j+1`. Each step deletes
   the top term. Each step keeps `m` small roots, inside a radius that grows by the factor
   `1 + (3m+1)/(e_l − m)`, and keeps every other root at `‖r‖ ≥ R`. The real-part estimate is
   `Re (zQ′/Q) < e_l`, using `Re (z/(z−r)) ≤ 1/2` for `‖r‖ > ‖z‖`. Because `∑ 1/e_l < ∞`, the
   radius stays bounded independently of `K`.
5. **Contradiction** (`Core.lean`). The final polynomial has degree `e_j > 2m`, constant term
   `b₀`, and leading coefficient at least `‖β_j‖ exp(−(e_j+1) e_j ∑ 1/eₖ)` in norm. Its small roots
   are bounded away from `0`, and its other `e_j − m` roots satisfy `‖r‖ ≥ R`. Vieta then bounds
   `R` above, which contradicts choosing `R` large.

## Checks run

- `lake build`: clean, with only the `sorry` warning in `Challenge.lean`.
- `#print axioms Erdos517.erdos_517.variants.fejer` after `import Solution`: standard axioms only.
- `leanchecker` kernel replay of every module: passes.
- Challenge and Solution statements diffed against Formal Conjectures (fork commit `cd933d8`):
  identical.
- `lake comparator` (Lean, NanoDa and con-ron kernels) runs in CI, in
  `.github/workflows/independent-fejer.yml`; it was not run locally.
