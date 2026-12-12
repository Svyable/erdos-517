# Erdős #517 — block relative decay: window `[N,N^c]` killed, correct scale pinned (Dec 11, cook front 5)

**Status: obstruction + sufficient criterion. The unrestricted
Fabry statement is NOT proved; main statement unproved, untouched.**
Fejér proved (#26/#28), barrier + main ⟺ divergent case (#29),
support-only killed (#30), decay-only tail domination killed (#31),
limsup relative decay killed as Rouché revival (#32). Labels:
[Lean] [proved-written] [input] [killed] [open].

PR #32 residual: finite fiber must force block relative decay,
e.g. `liminf ratio > 1`, or ratio `> c > 1` on a window `[N, N^c]`
infinitely often. This note shows the second form is mis-scaled:
`[N,N^c]` block decay does not revive Rouché tail domination, and
pins the correct block endpoint. The first form (`liminf`) is
sufficient modulo section lower bound [Lean interface +
proved-written instantiation]. Finite fiber forcing either form
remains open; no finite-fiber claim is made for any sequence here.

## 1. Term-log model [input #31/#32, restated]

Barrier `b j = ⌈j log(j+2)⌉₊`, `ψ j = log log(j+16)`, coefficients
`exp(−D_j)`, relative-decay ratio
`ratio_j = (D_{j+1}−D_j)/((b_{j+1}−b_j) ψ(j+1))` (normalization
immaterial here). Term log on radius `exp(c ψ N)`, `c>1`:
`ℓ_j = −D_j + b_j c ψ N`, increments

```
ℓ_{j+1} − ℓ_j = gap_j · (c ψ N − ratio_j ψ(j+1)) + O(gap_j·|ψ(j+1)−ψ j|),
gap_j = b_{j+1}−b_j ≍ log j   [input: barrier_gap_lower, #31]
```

Tail domination (positive coefficients, #31/#32 comparison) needs
tail terms below the section, in particular below/near last term
`ℓ_{N−1}`; in general also a section lower bound on the circle
(Biernacki root-escape input), unchanged throughout.

## 2. Liminf block decay is sufficient [Lean + proved-written]

`tail_sum_le_of_increment_le` [Lean, `BlockDecay517.lean`]: uniform
increments `ℓ_{j+1}−ℓ_j ≤ −η<0` for `j≥a` give every finite partial
tail sum `≤ exp(ℓ_a)·exp(−η)/(1−exp(−η))`.

Instantiation [proved-written]: if `liminf ratio_j = ρ > c`, then
for large `N` and all `j ≥ N−1`, `ratio_j ≥ ρ' ∈ (c,ρ)` eventually
in the liminf sense along the tail (precisely: `ratio_j ≥ ρ'` for
all large `j`), `ψ(j+1) ≥ ψ N`, `gap_j ≥ log N − 1` [input], so
increments `≤ −(ρ'−c)(log N) ψ N =: −η_N → −∞`. Hence tail/last-term
`≤ exp(−η_N)/(1−exp(−η_N)) → 0`: Rouché tail domination at radius
`exp(c ψ N)` for every `c < liminf ratio`, modulo section lower
bound. This is the correct revival form. [open] Finite fiber
`F=P·e^g` forcing `liminf ratio > 1` is exactly the remaining
coefficient-control gate; a finite-fiber model with
`liminf ratio = 1` is a #517 counterexample candidate (#32),
unchanged.

## 3. Window `[N,N^c]` killed as sufficient [Lean interface + proved-written estimates]

`term_gt_of_block_recovery` / `block_decay_not_sufficient` [Lean]:
if a block decays by at most `B` total (`ℓ_M ≥ ℓ_{N−1} − B`) and
increments afterwards are `≥ η'>0` for `L` steps with `Lη' > B`,
then `ℓ_{M+L} > ℓ_{N−1}`: a tail term beats the last section term.

Instantiation [proved-written]: take ratio `= ρ` fixed, `ρ>c`, on
`[N, M]`, `M=N^c`, and ratio `=1` afterwards (baseline #31 shape;
entire, barrier-supported, super-geometric decay as in #31, since
only finitely many ratios per block are altered and `ψ→∞`).
Block decay total:
`B = ℓ_{N−1}−ℓ_M ≤ Σ_{j<N^c} gap_j·ρ·ψ(j+1)
   = O(N^c · log N · ψ N)`
using `gap_j ≍ log j ≤ c log N`, `ψ(j) ≤ ψ(N^c)=ψ N+log c` on the
block. Recovery: for `j ≥ M` with `ψ(j+1) ≤ ((c+1)/2) ψ N`, i.e.
`j ≤ J := exp((log N)^{(c+1)/2})` up to lower-order factors,
increments `≥ gap_j·(c−(c+1)/2)ψ N ≍ ((c−1)/2)(log N) ψ N =: η'`.
Number of recovery steps `L ≍ J = exp((log N)^{(c+1)/2})`, and
`(c+1)/2 > 1` gives `Lη'/B → ∞` (since `N^c = exp(c log N)`).
Hence `ℓ_{M+L} > ℓ_{N−1}` for large `N`: tail domination at radius
`exp(c ψ N)` fails despite ratio `>c` on the whole window
`[N,N^c]`. [killed] "`[N,N^c]` block ratio `>c` revives Rouché",
for every fixed `c>1` and fixed block ratio bound `ρ`. (Ratio
unbounded on the block could in principle pay `B ≳ Lη'`, i.e.
`ρ ≳ exp((log N)^{(c+1)/2})/N^c`; that is a different, much
stronger hypothesis, not block decay at fixed threshold.)

**Correct window.** Recovery increments stay positive while
`ratio_j ψ(j+1) < c ψ N`. With baseline ratio `1` this persists
until `ψ j ≈ c ψ N`, i.e. `log log j ≈ c log log N`,
`j ≈ exp((log N)^c)`. So a block revival needs one of:
(i) `liminf ratio > c` (§2); (ii) ratio `> c` on
`[N, exp((log N)^c)]` (block endpoint double-exponential in `ψ N`,
not polynomial in `N`); or (iii) decaying threshold
`ratio_j > c ψ N/ψ(j+1)` for all `j ≥ N`. Forms (ii)/(iii) with
`c>1` infinitely often are the corrected finite-fiber targets;
(i) is their uniform strengthening. Plus section lower bound on
the polylog circle in all forms [input, open].

Not killed: candidate 1 under finite fiber; liminf/block decay as
necessary conditions; main statement. The spiked/blocked series
are not exhibited as `P·e^g` with finite fiber.

Quantifier check: the single-block estimate above kills the
infinitely-often form too — place blocks `[N_k, N_k^c]` with ratio
`ρ` at rapidly increasing `N_k` (recovery interval
`[N_k^c, exp((log N_k)^{(c+1)/2})]` ends before `N_{k+1}`), ratio
`1` elsewhere; then ratio `> c` on a polynomial window infinitely
often, yet at every `N_k` a recovery tail term beats `ℓ_{N_k-1}`,
so tail domination at `exp(c ψ N_k)` fails along the whole
subsequence. [proved-written; Lean interface is
`term_gt_of_block_recovery`]

## 4. Residual / next flip [open, exact]

Prove or refute: `F=P·e^g`, `g` transcendental, barrier support
⟹ `liminf_j ratio_j > 1`, or ratio `>c>1` on
`[N, exp((log N)^c)]` infinitely often. Proof revives candidate 1
modulo section lower bound; finite-fiber model with
`liminf ratio = 1` and no such block is a counterexample candidate.
Single-step (limsup, #32) and polynomial-window (§3) revivals are
both dead; the spike/block adversary must now be beaten at
`ψ`-scale, which is where finite-fiber input has to act.

Bridge intersections: math.CV (Rouché, lacunary/Fabry 30B10) ×
math.CA (relative coefficient decay, `log log` scale) × math.SP
(sparse spike vs polynomial block vs `ψ`-scale block) × 30D15
(entire fibers) × 68V15 (Lean telescoping/geometric core).
No Palomar/upstream submission in this PR.
