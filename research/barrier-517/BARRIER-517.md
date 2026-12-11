# Erdős #517 — barrier test `n_j = ⌈j log j⌉` and the missing criterion

**Status: reduction + obstruction. The unrestricted Fabry statement is
NOT proved here.** Lean: `Barrier517.lean` in this directory
(standard axioms, zero sorry; see workflow
`.github/workflows/barrier-517.yml`).

## 1. Exact spec

Main statement (formal-conjectures `erdos_517`, verbatim shape): for
every entire `f(z) = ∑ a_k z^{n_k}` with `a_k ≠ 0` and Fabry gaps
(`StrictMono n ∧ n_k/k → ∞`), every fiber `{x | f x = z}` is infinite.
Fejér variant (`∑ 1/n_k < ∞`, Biernacki 1928) is proved in this repo
(`Erdos517.erdos_517.variants.fejer`, PR #26 merged; package click is
Sven's, not taken here).

## 2. The barrier sequence — cheap test, run

`b j = ⌈j * log (j+2)⌉₊` (shifted `⌈j log j⌉`, defined and strictly
monotone from `j = 0`). Lean-proved:

- `barrier_strictMono`, `barrier_hasFabryGaps`: `b j / j ≥ log (j+2) → ∞`.
- `barrier_not_summable_inv`: `¬ Summable (fun j => (b j : ℝ)⁻¹)`, by
  Cauchy condensation (`2^k / b(2^k) ≥ 1/(k+3)`, dominating harmonic).
- `barrier_fabry_not_fejer`: Fabry ∧ ¬Fejér — `b` lies exactly in the
  remaining open case (Fabry + divergent reciprocals + infinite lower
  order is the only unproved regime).
- `barrier_reciprocal_sum_tendsto`: `S(N) := ∑_{j<N} 1/b j → ∞`
  (written rate: `S(N) ~ log log N`).

**Falsified by this test:** every proposed criterion for the
unrestricted theorem that implies a uniform bound on the reciprocal
support sum `S(N)` — in particular any direct extension of the
Biernacki assembly, whose root-escape bound
`R_{D+1}(N) ≤ C·exp(m·S(N)/(m−D))` needs `S` bounded independently of
`N` to fix one Rouché radius. On the barrier, `S(N) → ∞` (slowly,
`~log log N`, so the bound grows like a power of `log N`), no fixed
radius exists, and the assembly collapses at exactly that step. This
is a falsification of the *criterion*, not of #517: `b` is consistent
with the main statement being true.

## 3. Reduction (labelled)

`main_iff_divergent_case` (Lean): modulo the proved Fejér variant,
the unrestricted statement is **equivalent** to its restriction to
Fabry sequences with `¬ Summable (1/n_k)`. The barrier shows the
restriction is non-vacuous. Proving the restriction is exactly the
open content; nothing here proves it.

## 4. Missing criterion for ALL Fabry supports

A criterion that flips the outcome must, for every Fabry support
(including `b`, where `S(N) ~ log log N` and support density
`~1/log N → 0`), rule out `F = P·e^g`, `g` transcendental,
`supp F ⊆ {n_k} ∪ {0}`, `P` polynomial. Candidates, ranked by how
directly the barrier test discriminates them:

1. **Quantitative root-count at growing radius.** Root escape gives
   `≥ D*+1` roots of the Taylor section `P_N` in disc radius
   `≳ exp(c·S(N))`. Missing: an upper bound `≤ D*` for the root count
   of `P_N` in some disc of radius `r_N → ∞` with
   `r_N ≫ exp(c·S(N))`, for infinitely many `N`, using only Fabry
   gaps. On the barrier `exp(c·S(N))` is polylog, so this is the
   cheapest decisive form: polylog-radius root control.
2. **Hankel rate** (existing lane, PR #6): `|D_{k,n}| ≥ η^n`
   infinitely often for arbitrarily large `k`. Barrier test: compute
   the rate for model `P·e^g` with support in `b` — if a model with
   zero rate and support `⊆ b` exists, it is a counterexample
   candidate to #517 itself, not just to a criterion.
3. **Density rebound** `L_rebound`: uniform positive-density window
   in `supp(P·e^g)`, `g` transcendental. Must pass the sparse-window
   test; barrier density `→ 0` shows rebound, if true, is a property
   of `P·e^g` supports, not of Fabry supports.
4. **Strengthened `S`–`L` inequality:** known necessary condition
   `liminf S(C·L(λr))/log r ≥ 1`; on the barrier this forces
   double-exponential-type growth of `L`, which is consistent, so a
   proof needs a second inequality incompatible with rapid variation
   `L(r)/L(λr) → 0`. None is known.

## 5. Crossed vs residual

- **Crossed (Lean):** barrier is Fabry, not Fejér, `S(N) → ∞`;
  uniform-`S` criteria falsified; main ⟺ divergent case modulo
  proved Fejér.
- **Residual (open):** any criterion from §4; equivalently the
  divergent-case restriction itself. Next flip: candidate 1 at
  polylog radius on the barrier support, or a zero-Hankel-rate model
  supported in `b` (which would kill #517, not just a route).
