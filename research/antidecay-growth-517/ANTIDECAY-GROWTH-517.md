# Erdős #517 — anti-decay satisfiable entire; price is per-owner growth

**Status: killed route + exact growth price. The unrestricted
Fabry statement is NOT proved; main statement open,
untouched.** Fejér proved (#26/#28; Palomar click PR #27
snapshot 7d36643 is Sven's, not touched), barrier/main ⟺
divergent (#29), support/decay/limsup/block killed
(#30–#34), finite-fiber conditional (#35), liminf dichotomy
+ cumulative-break-or-anti-decay (#36, d24e9ce). Labels:
[Lean] [proved-written] [input] [killed] [open].

Residual after #36: finite-fiber model with cumulative ratio
`≤ ρ ψ j` (`ψ = log log`, ρ near 1) before every large `j`
forces anti-decay `‖h n‖ ≥ (‖h 0‖/j) exp(-ρ ψ j · n)` on a
support difference `n = b j - b i ≤ b j`, at every such `j`.

## 1. Entireness cannot kill it [Lean + killed]

`antidecay_satisfiable`: for any `ψ → ∞`, coefficients
`c n = exp(-n ψ n)` root-decay faster than every exponential
(`∀ R, ∀ᶠ n, c n ≤ exp(-R n)`) and meet
`exp(-Λ n) ≤ c n` whenever `ψ n ≤ Λ`. Instantiation
[proved-written + checker]: `ψ n = log log (n+16)/2`,
`n ≤ b j` gives `ψ n ≤ ρ ψ j` for ρ ≥ 1 at large `j`
(unscaled `log log` fails at moderate `j`:
`ψ(b_1000) > 1.05 ψ_1000`, checker boundary; scaling by
1/2 fixes it). So the #36 anti-decay condition is
satisfiable by an entire `h` coefficient-wise.
[killed] Every argument using only "h entire ⇒ coefficient
decay" against the liminf-ratio-1 model. Content must come
from the coefficient equation at all `j` simultaneously.

## 2. Exact price: growth [Lean]

`growth_of_antidecay`: anti-decay + Cauchy
`‖h n‖ r^n ≤ M` ⇒ `M ≥ (‖h 0‖/j) exp(n (log r - Λ))`.
`growth_at_each_j`: on the `=1` side this holds at every
large `j` for some difference `n_j → ∞` (gaps → ∞).
Instantiation [proved-written]: `Λ = ρ ψ j`,
`r = (log n_j)^2`, `log r = 2 log log n_j`-scale, gives
`log M_h(r) ≥ (2-ρ+o(1)) n_j ψ n_j`, i.e.
`log log M_h(r) ≥ (1-o(1)) √r` along `r → ∞` through
`r = (log n_j)^2` (checker: price/(n ψ_n) ≈ 1.05 at
ρ=1.05, j=5000). A liminf-1 owner is not merely
infinite-order; its log-derivative grows at least
`exp(exp((1-o(1))√r))`-scale along a sequence.

## 3. Per-owner flip [Lean interface]

`owner_break_or_growth`: quantified per finite-fiber owner
`w` (own `h_w`, own `M_w`, #36 alternative as named
hypothesis): cumulative break before `j`, or that owner's
growth bound. Owners cannot share the price. Contrapositive:
any owner with `log log M_{h_w}(r) = o(√r)` — in particular
finite order — cannot take the anti-decay branch at large
`j`; its cumulative ratio breaks every level `ρ ψ j`,
ρ > 1, arbitrarily far out: exactly the per-owner uniform
`liminf ratio > 1` input #36 §2 needs, modulo the section
lower bound there. [open] Arbitrary infinite-order owners,
section bound, full-equation impossibility, main statement.

Bridge: 30B10 (Fabry) × 30D15 (entire fibers/log-derivative
growth) × 68V15 (Lean exp/Cauchy core). No
Palomar/upstream/external submission in this PR.
