# Erdős #517 — liminf-ratio dichotomy: section bound above 1, recovery at 1, finite-fiber anti-decay

**Status: exact flip interface + new finite-fiber constraint.
The unrestricted Fabry statement is NOT proved; main statement
open, untouched.** Fejér proved (#26/#28), barrier + main ⟺
divergent case (#29), support-only killed (#30), decay-only
tail domination killed (#31), limsup killed (#32), polynomial
block `[N,N^c]` killed / correct scale pinned (#33/#34),
finite-fiber gap `d+s` conditional (#35). Labels:
[Lean] [proved-written] [input] [killed] [open].

Residual after #33–#35: finite fiber must force
`liminf ratio > 1` (plus section lower bound), or a
finite-fiber model with `liminf ratio = 1` exists
(counterexample candidate). This note formalizes both sides
of that dichotomy at the exact threshold and adds the
constraint finite fiber actually imposes on the `= 1` side.

## 1. Model [input #31–#34, restated]

Barrier `b j = ⌈j log (j+2)⌉₊`, `ψ j = log log (j+16)`,
`D j = -log ‖a j‖`,
`ratio j = (D (j+1) - D j) / ((b (j+1) - b j) ψ (j+1))`
(normalization immaterial), term log on radius `exp(c ψ N)`:
`ℓ (j+1) - ℓ j = gap j · (c ψ N - ratio j · ψ (j+1)) + lower
order`, `gap j ≍ log j`. Lean works with the exact increment
identity `ℓ (j+1) - ℓ j = gap j (C - ratio j · ψ j)` as a
hypothesis; instantiation estimates are [proved-written]
exactly as in #33.

## 2. Above threshold: liminf ratio ≥ ρ ⇒ tail < section [Lean]

`tail_lt_section_of_ratio_ge`: if `ratio j ≥ ρ` for all
`j ≥ a` (the liminf form), `ψ j ≥ Ψ`, `gap j ≥ g > 0`,
`C < ρ Ψ`, then increments from `a` on are
`≤ -η`, `η = g (ρ Ψ - C)` (`increment_le_of_ratio_ge`), the
finite tail sum is geometric (`tail_sum_le_of_increment_le`),
and once `exp (-η) ≤ θ/(2+θ)` the tail is `≤ section/2 <
section` given the section lower bound `θ exp (ℓ a) ≤
section`, `θ > 0`.

Instantiation [proved-written]: `liminf ratio = ρ > c > 1`,
`a = N-1`, `Ψ = ψ N`, `C = c ψ N`, `g = log N - 1` [input:
`barrier_gap_lower`, #31] gives `η = (ρ-c) ψ N (log N - 1) →
∞`, so `exp (-η) ≤ θ/(2+θ)` eventually for every fixed `θ`.
Hence `liminf ratio > 1` + section lower bound
`θ exp (ℓ (N-1))` ⇒ strict Rouché tail domination at radius
`(log N)^c` for every `c < liminf ratio`, eventually in `N`.
This closes the "sufficient modulo section bound" half of
#33 §2 as a single Lean statement with the section bound
explicit. [open] Both inputs under finite fiber: `liminf
ratio > 1`, and the section lower bound (Biernacki
root-escape input; for positive coefficients `θ = 1` is
trivial since the section contains its last term, in general
it is not).

## 3. At threshold: ratio ≤ 1 recovery beats the section [Lean]

`term_gt_of_ratio_le_one`: if `0 ≤ ratio j ≤ 1` on a recovery
block `[M, M+L)`, `ψ j ≤ Ψ`, `gap j ≥ g`, `C = c Ψ`, `c > 1`,
increments there are `≥ g (c-1) Ψ`
(`increment_ge_of_ratio_le_one`); if the block up to `M`
decayed by at most `B` from `ℓ a` and `B < L g (c-1) Ψ`, then
`ℓ a < ℓ (M+L)`: a tail term strictly beats the last section
term. So threshold `1` is exact in this model — the
ratio-`≡ 1` coefficients of #31 defeat tail domination at
every `c > 1`, and a section bound `θ exp (ℓ a)` with fixed
`θ` cannot rescue it once recovery exceeds block decay plus
`log (1/θ)` slack (absorb `log (1/θ)` into `B`)
[proved-written]. [killed] Any revival using only
`ratio ≥ 1`-scale decay, or section bounds at fixed `θ`
against ratio-`1` recovery.

## 4. Finite fiber on the `= 1` side: cumulative break or anti-decay [Lean]

New constraint. Let `F = P e^g` be a finite-fiber model,
`h = F'/F` up to the rational part `P'/P` (so `h` is entire
modulo finitely many poles; the coefficient equation below
is the exact input, stated as a hypothesis — deriving it
from the factorization is [input], cf. #35's named inputs).
At a support exponent `b j` with `b j + 1` off-support
(gap `> 1`, true eventually on the barrier), the coefficient
of `z^(b j)` in `F' = h F` gives
`∑_{i≤j} h (b j - b i) a i = 0`, i.e.
`∑_{i<j} h (b j - b i) a i = -h 0 · a j`.

`cumulative_break_or_antidecay` [Lean]: under that equation,
`h 0 ≠ 0`, `a j ≠ 0`, for every level `Λ`, either

- **cumulative break:** `‖a j‖ < exp (-Λ (b j - b i)) ‖a i‖`
  for some `i < j`, i.e. `D j - D i > Λ (b j - b i)` — the
  cumulative ratio from `i` to `j` exceeds `Λ`; or
- **anti-decay:** `‖h (b j - b i)‖ ≥ (‖h 0‖/j)
  exp (-Λ (b j - b i))` for some `i < j`
  (`exists_antidecay_of_equation`, pigeonhole on the equation).

With `Λ = ρ ψ j`: a finite-fiber model whose cumulative
ratio stays `≤ ρ ψ j` before every large `j` (in particular
the ratio-`≡ 1` shape, cumulative ratio `≈ ψ j`) forces, at
every such `j`, an `h`-coefficient on a support difference
`n = b j - b i ≤ b j` decaying no faster than
`exp (-ρ ψ j · n)` up to the `1/j` factor. Entire `h` can do
this — it forces fast growth of `h` (coefficient decay rate
`ω n = -log‖h n‖/n ≤ ρ ψ j + (log j)/n` at that difference),
not a contradiction. But it is a checkable necessary
condition the #31 ratio-`1` coefficients themselves fail in
the strongest way: their formal log-derivative has finite
radius (nearest zero), i.e. `ω n` stays bounded
[proved-written: reciprocal/log-derivative radius = distance
to nearest zero; #31 series has zeros by §3 recovery +
Rouché, consistent with #517].

## 5. Residual / next flip [open, exact]

Prove or refute, for `F = P e^g`, `g` transcendental, barrier
support: (i) `liminf ratio > 1` — then §2 + section lower
bound revives candidate 1; or (ii) cumulative ratio
`≤ ρ ψ j` before arbitrarily large `j` with the anti-decay
coefficients of §4 realized by an entire `h` — a
counterexample candidate, now with the exact coefficient
condition it must meet at every large `j`. The dichotomy is
sharp at ratio `1` (§§2–3); §4 is the first finite-fiber
input on the `= 1` side that is not already killed by
spike/block adversaries (#32–#34), because it quantifies
over all differences `b j - b i`, `i < j`, not a subsequence
or a window.

Bridge intersections: math.CV (Rouché, lacunary/Fabry 30B10)
× math.CA (relative coefficient decay, `log log` scale) ×
30D15 (entire fibers, logarithmic derivative) × 68V15 (Lean
telescoping/geometric/pigeonhole core).
No Palomar/upstream/external submission in this PR.
