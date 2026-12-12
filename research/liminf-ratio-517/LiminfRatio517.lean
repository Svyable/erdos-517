/-
Erdős #517 — liminf-ratio dichotomy, section bound, and the
finite-fiber anti-decay constraint (research, internal).

Status: the unrestricted Fabry statement is NOT proved; the main
statement remains open and untouched.  Fejér variant proved
(merged #26/#28); barrier + main ⟺ divergent case (#29);
support-only killed (#30); decay-only tail domination killed
(#31); limsup relative decay killed (#32); polynomial block
`[N, N^c]` killed, correct block scale `exp((log N)^c)` /
`liminf ratio > 1` pinned (#33/#34); finite-fiber gap `d + s`
conditional (#35).

This file formalizes the exact flip interface left by #33–#35,
in the abstract term-log model of `research/block-decay-517`:
`ℓ j` is the log of the `j`-th term modulus on the circle of
radius `exp(c ψ N)`, with increments

  `ℓ (j+1) - ℓ j = gap j * (C - ratio j * ψ j)`,   `C = c ψ N`,

`gap j ≈ log j`, `ψ j = log log (j+16)`, and `ratio j` the
relative-decay ratio `(D_{j+1} - D_j) / ((b_{j+1} - b_j) ψ j)`,
`D j = -log ‖a j‖`, on the barrier support `b j = ⌈j log (j+2)⌉₊`.
(Instantiation estimates are proved-written in the companion
note; the Lean core is the exact interface.)

Proved here (Lean, abstract `ℓ` / coefficients):

1. `tail_lt_section_of_ratio_ge` — the section bound.
   If `ratio j ≥ ρ` for all `j ≥ a` (the `liminf ratio ≥ ρ`
   form), `ψ j ≥ Ψ`, `gap j ≥ g > 0`, and `C < ρ Ψ`, then every
   increment from `a` on is `≤ -η`, `η = g (ρ Ψ - C) > 0`, the
   finite tail sum is geometric, and once
   `exp (-η) ≤ θ / (2 + θ)` it is `< section` whenever the
   section lower bound `θ exp (ℓ a) ≤ section` holds.  This is
   Rouché-ready strict tail domination: `liminf ratio > 1`
   (take `1 < c < ρ`, `Ψ = ψ N`, `C = c ψ N`,
   `g ≈ log N`, so `η ≈ (ρ - c) ψ N log N → ∞` and the
   `exp (-η)` condition holds eventually) revives candidate 1
   modulo exactly the section lower bound.  Neither
   `liminf ratio > 1` nor the section lower bound is proved
   here; both remain the finite-fiber inputs.

2. `term_gt_of_ratio_le_one` — sharpness at ratio `1`.
   If instead `ratio j ≤ 1` on a recovery block `[M, M+L)`,
   `ψ j ≤ Ψ`, `gap j ≥ g`, `C = c Ψ`, `c > 1`, then increments
   are `≥ g (c-1) Ψ > 0` there, and if `L` recovery steps
   outweigh the total block decay `B` then a tail term strictly
   beats the last section term `ℓ a`.  The threshold `1` in
   (1) is exact in this model: a `liminf ratio = 1` model
   (ratio `≡ 1`, the #31 coefficients) defeats tail domination
   at every `c > 1`, and no section lower bound of the form
   `θ exp (ℓ a)` with fixed `θ` rescues it once recovery
   outweighs `log (1/θ)`-scale slack (note §3).

3. `cumulative_break_or_antidecay` — the finite-fiber
   constraint on the `liminf = 1` model.  Suppose the
   logarithmic-derivative coefficient equation holds at a
   support exponent `b j` whose successor exponent is
   off-support (so for `F = P e^g`, `h = F'/F` up to the
   rational part, `∑_{i≤j} h (b j - b i) a i = 0`, i.e.
   `∑_{i<j} h (b j - b i) a i = -h 0 * a j`; the equation is a
   named hypothesis here, not derived).  Then either the
   cumulative ratio breaks the level `Λ` somewhere before `j`
   (`‖a j‖ < exp (-Λ (b j - b i)) ‖a i‖` for some `i < j`,
   i.e. `D j - D i > Λ (b j - b i)`), or `h` has an
   anti-decay coefficient on a difference of support points:
   `‖h (b j - b i)‖ ≥ (‖h 0‖ / j) exp (-Λ (b j - b i))` for
   some `i < j`.  With `Λ = ρ ψ j`: a finite-fiber model whose
   cumulative ratio stays `≤ ρ ψ j` before every large `j`
   forces `h`-coefficients that decay no faster than
   `exp (-ρ ψ j · n)` (up to the `1/j` factor) at some
   difference `n = b j - b i ≤ b j`, for every such `j`.
   Entire `h` can satisfy this (it forces fast growth of `h`,
   not a contradiction); ruling it out — or exhibiting such
   an `h`, a #517 counterexample candidate — is the residual.

Not proved: `liminf ratio > 1` from finite fiber, the section
lower bound, impossibility of the anti-decay model, and the
main statement.  No Palomar/upstream/external submission.
-/
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Push

namespace LiminfRatio517

open Finset

/-- Increment bound above threshold: `ratio ≥ ρ`, `ψ ≥ Ψ`,
`gap ≥ g ≥ 0`, `C < ρ Ψ` give `ℓ (j+1) - ℓ j ≤ -g (ρ Ψ - C)`. -/
theorem increment_le_of_ratio_ge {ℓ gap ratio ψ : ℕ → ℝ}
    {C ρ Ψ g : ℝ} {j : ℕ}
    (hinc : ℓ (j + 1) - ℓ j = gap j * (C - ratio j * ψ j))
    (hratio : ρ ≤ ratio j) (hψ : Ψ ≤ ψ j) (hgap : g ≤ gap j)
    (hg : 0 ≤ g) (hρ : 0 ≤ ρ) (hΨ : 0 ≤ Ψ) (hC : C < ρ * Ψ) :
    ℓ (j + 1) - ℓ j ≤ -g * (ρ * Ψ - C) := by
  have hprod : ρ * Ψ ≤ ratio j * ψ j :=
    mul_le_mul hratio hψ hΨ (le_trans hρ hratio)
  have hgap0 : 0 ≤ gap j := le_trans hg hgap
  rw [hinc]
  nlinarith [mul_nonneg hgap0 (sub_nonneg.mpr hprod),
    mul_nonneg (sub_nonneg.mpr hgap) (sub_pos.mpr hC).le]

/-- Telescoping upper bound (as in `BlockDecay517`). -/
theorem termLog_le_of_increment_le {ℓ : ℕ → ℝ} {η : ℝ} {a : ℕ}
    (h : ∀ j, a ≤ j → ℓ (j + 1) - ℓ j ≤ -η) (k : ℕ) :
    ℓ (a + k) ≤ ℓ a - k * η := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep := h (a + k) (by omega)
    have heq : a + (k + 1) = (a + k) + 1 := by omega
    rw [heq]
    push_cast
    linarith

/-- Geometric tail bound (as in `BlockDecay517`): increments
`≤ -η < 0` from `a` on bound every finite partial tail sum by
`exp (ℓ a) * exp (-η) / (1 - exp (-η))`. -/
theorem tail_sum_le_of_increment_le {ℓ : ℕ → ℝ} {η : ℝ} (hη : 0 < η)
    {a : ℕ} (h : ∀ j, a ≤ j → ℓ (j + 1) - ℓ j ≤ -η) (L : ℕ) :
    ∑ k ∈ Finset.range L, Real.exp (ℓ (a + 1 + k))
      ≤ Real.exp (ℓ a) * (Real.exp (-η) / (1 - Real.exp (-η))) := by
  have hr : Real.exp (-η) < 1 := by
    rw [Real.exp_lt_one_iff]
    linarith
  have hr0 : 0 ≤ Real.exp (-η) := (Real.exp_pos _).le
  have hterm : ∀ k : ℕ, Real.exp (ℓ (a + 1 + k))
      ≤ Real.exp (ℓ a) * Real.exp (-η) ^ (k + 1) := by
    intro k
    have hle : ℓ (a + 1 + k) ≤ ℓ a - (k + 1) * η := by
      have h1 := termLog_le_of_increment_le h (k + 1)
      have heq : a + (k + 1) = a + 1 + k := by omega
      rw [heq] at h1
      convert h1 using 2
      push_cast
      ring
    calc Real.exp (ℓ (a + 1 + k))
        ≤ Real.exp (ℓ a - (k + 1) * η) := Real.exp_le_exp.mpr hle
      _ = Real.exp (ℓ a) * Real.exp (-η) ^ (k + 1) := by
          rw [show ℓ a - (k + 1) * η = ℓ a + ((k + 1 : ℕ) : ℝ) * (-η) by
            push_cast; ring, Real.exp_add, Real.exp_nat_mul]
  calc ∑ k ∈ Finset.range L, Real.exp (ℓ (a + 1 + k))
      ≤ ∑ k ∈ Finset.range L,
          Real.exp (ℓ a) * Real.exp (-η) ^ (k + 1) :=
        Finset.sum_le_sum fun k _ => hterm k
    _ = Real.exp (ℓ a) * (Real.exp (-η)
          * ∑ k ∈ Finset.range L, Real.exp (-η) ^ k) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k _
        rw [pow_succ]
        ring
    _ ≤ Real.exp (ℓ a) * (Real.exp (-η) / (1 - Real.exp (-η))) := by
        apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
        rw [geom_sum_eq (ne_of_lt hr) L]
        have hr1 : (0 : ℝ) < 1 - Real.exp (-η) := by linarith
        have heq : (Real.exp (-η) ^ L - 1) / (Real.exp (-η) - 1)
            = (1 - Real.exp (-η) ^ L) / (1 - Real.exp (-η)) := by
          rw [div_eq_div_iff (by linarith [hr]) (by linarith [hr])]
          ring
        rw [heq, ← mul_div_assoc]
        apply div_le_div_of_nonneg_right _ hr1.le
        nlinarith [mul_nonneg hr0 (pow_nonneg hr0 L)]

/-- **Section bound from `liminf ratio ≥ ρ`.**  If the ratio
stays `≥ ρ` from `a` on, `ψ ≥ Ψ`, `gap ≥ g > 0`, `C < ρ Ψ`,
the decay `η = g (ρ Ψ - C)` satisfies
`exp (-η) ≤ θ / (2 + θ)`, and the section lower bound
`θ exp (ℓ a) ≤ section` holds (`θ > 0`), then every finite
tail sum is `< section` — in fact `≤ section / 2`.
Instantiation: `liminf ratio = ρ > c > 1`, `Ψ = ψ N`,
`C = c ψ N`, `g ≈ log N` gives `η ≈ (ρ - c) ψ N log N → ∞`,
so the `exp (-η)` hypothesis holds eventually; the section
lower bound is the remaining Biernacki root-escape input. -/
theorem tail_lt_section_of_ratio_ge {ℓ gap ratio ψ : ℕ → ℝ}
    {C ρ Ψ g θ sec : ℝ} {a L : ℕ}
    (hinc : ∀ j, a ≤ j →
      ℓ (j + 1) - ℓ j = gap j * (C - ratio j * ψ j))
    (hratio : ∀ j, a ≤ j → ρ ≤ ratio j)
    (hψ : ∀ j, a ≤ j → Ψ ≤ ψ j)
    (hgap : ∀ j, a ≤ j → g ≤ gap j)
    (hg : 0 < g) (hρ : 0 ≤ ρ) (hΨ : 0 ≤ Ψ) (hC : C < ρ * Ψ)
    (hθ : 0 < θ)
    (hη : Real.exp (-(g * (ρ * Ψ - C))) ≤ θ / (2 + θ))
    (hsection : θ * Real.exp (ℓ a) ≤ sec) :
    ∑ k ∈ Finset.range L, Real.exp (ℓ (a + 1 + k)) < sec := by
  set η := g * (ρ * Ψ - C) with hηdef
  have hηpos : 0 < η := mul_pos hg (sub_pos.mpr hC)
  have hincr : ∀ j, a ≤ j → ℓ (j + 1) - ℓ j ≤ -η := by
    intro j hj
    have h1 := increment_le_of_ratio_ge (hinc j hj) (hratio j hj)
      (hψ j hj) (hgap j hj) hg.le hρ hΨ hC
    rw [hηdef]
    linarith [h1]
  have htail := tail_sum_le_of_increment_le hηpos hincr L
  set x := Real.exp (-η) with hxdef
  have hx0 : 0 < x := Real.exp_pos _
  have hx1 : x < 1 := by
    rw [hxdef, Real.exp_lt_one_iff]
    linarith
  have hxθ : x ≤ θ / (2 + θ) := hη
  have hfrac : x / (1 - x) ≤ θ / 2 := by
    rw [div_le_iff₀ (by linarith : (0 : ℝ) < 1 - x)]
    have h2θ : (0 : ℝ) < 2 + θ := by linarith
    have hle := (le_div_iff₀ h2θ).mp hxθ
    nlinarith [hle, hθ, hx0]
  have hsecpos : 0 < sec :=
    lt_of_lt_of_le (mul_pos hθ (Real.exp_pos _)) hsection
  calc ∑ k ∈ Finset.range L, Real.exp (ℓ (a + 1 + k))
      ≤ Real.exp (ℓ a) * (x / (1 - x)) := htail
    _ ≤ Real.exp (ℓ a) * (θ / 2) :=
        mul_le_mul_of_nonneg_left hfrac (Real.exp_pos _).le
    _ = (θ * Real.exp (ℓ a)) / 2 := by ring
    _ ≤ sec / 2 := by linarith [hsection]
    _ < sec := by linarith [hsecpos]

/-- Increment lower bound at ratio `≤ 1`: `0 ≤ ratio ≤ 1`,
`0 ≤ ψ ≤ Ψ`, `gap ≥ g ≥ 0`, `C = c Ψ`, `c > 1` give
`ℓ (j+1) - ℓ j ≥ g (c - 1) Ψ`. -/
theorem increment_ge_of_ratio_le_one {ℓ gap ratio ψ : ℕ → ℝ}
    {c Ψ g : ℝ} {j : ℕ}
    (hinc : ℓ (j + 1) - ℓ j = gap j * (c * Ψ - ratio j * ψ j))
    (_hratio0 : 0 ≤ ratio j) (hratio1 : ratio j ≤ 1)
    (hψ0 : 0 ≤ ψ j) (hψ : ψ j ≤ Ψ) (hgap : g ≤ gap j)
    (hg : 0 ≤ g) (hΨ : 0 ≤ Ψ) (hc : 1 < c) :
    g * ((c - 1) * Ψ) ≤ ℓ (j + 1) - ℓ j := by
  have hprod : ratio j * ψ j ≤ Ψ := by
    calc ratio j * ψ j ≤ 1 * Ψ :=
          mul_le_mul hratio1 hψ hψ0 (by norm_num)
      _ = Ψ := one_mul Ψ
  have hgap0 : 0 ≤ gap j := le_trans hg hgap
  rw [hinc]
  nlinarith [mul_nonneg hgap0 (sub_nonneg.mpr hprod),
    mul_nonneg (sub_nonneg.mpr hgap)
      (mul_nonneg (sub_pos.mpr hc).le hΨ)]

/-- **Sharpness at ratio `1` (recovery).**  If `ratio ≤ 1` on
the recovery block `[M, M+L)`, the block up to `M` decayed by
at most `B` from the last section term `ℓ a`, and
`B < L * (g (c-1) Ψ)`, then the tail term at `M + L` strictly
beats the last section term.  Hence the threshold `1` in
`tail_lt_section_of_ratio_ge` is exact in this model: the
ratio-`≡ 1` model defeats tail domination at every `c > 1`
once recovery outweighs the block decay. -/
theorem term_gt_of_ratio_le_one {ℓ gap ratio ψ : ℕ → ℝ}
    {c Ψ g B : ℝ} {a M L : ℕ}
    (hinc : ∀ j, M ≤ j → j < M + L →
      ℓ (j + 1) - ℓ j = gap j * (c * Ψ - ratio j * ψ j))
    (hratio0 : ∀ j, M ≤ j → j < M + L → 0 ≤ ratio j)
    (hratio1 : ∀ j, M ≤ j → j < M + L → ratio j ≤ 1)
    (hψ0 : ∀ j, M ≤ j → j < M + L → 0 ≤ ψ j)
    (hψ : ∀ j, M ≤ j → j < M + L → ψ j ≤ Ψ)
    (hgap : ∀ j, M ≤ j → j < M + L → g ≤ gap j)
    (hg : 0 ≤ g) (hΨ : 0 ≤ Ψ) (hc : 1 < c)
    (hblock : ℓ a - B ≤ ℓ M)
    (hLB : B < L * (g * ((c - 1) * Ψ))) :
    ℓ a < ℓ (M + L) := by
  have key : ∀ L : ℕ, (∀ j, M ≤ j → j < M + L →
        g * ((c - 1) * Ψ) ≤ ℓ (j + 1) - ℓ j) →
      ℓ M + L * (g * ((c - 1) * Ψ)) ≤ ℓ (M + L) := by
    intro L
    induction L with
    | zero => intro _; simp
    | succ L ih =>
      intro hrec
      have ih' : ℓ M + L * (g * ((c - 1) * Ψ)) ≤ ℓ (M + L) :=
        ih (fun j hj1 hj2 => hrec j hj1 (by omega))
      have hstep := hrec (M + L) (by omega) (by omega)
      have heq : M + (L + 1) = (M + L) + 1 := by omega
      rw [heq]
      push_cast
      linarith
  have hrec : ∀ j, M ≤ j → j < M + L →
      g * ((c - 1) * Ψ) ≤ ℓ (j + 1) - ℓ j := by
    intro j hj1 hj2
    exact increment_ge_of_ratio_le_one (hinc j hj1 hj2)
      (hratio0 j hj1 hj2) (hratio1 j hj1 hj2)
      (hψ0 j hj1 hj2) (hψ j hj1 hj2) (hgap j hj1 hj2) hg hΨ hc
  have hge : ℓ M + L * (g * ((c - 1) * Ψ)) ≤ ℓ (M + L) := key L hrec
  linarith

/-- **Finite-fiber anti-decay.**  Given the logarithmic-
derivative coefficient equation at support index `j ≥ 1`,
`∑_{i<j} h (b j - b i) * a i = -h 0 * a j` (the coefficient
form of `F' = h F` at exponent `b j` when `b j + 1` is
off-support; a named hypothesis, not derived here), with
`h 0 ≠ 0`, `a j ≠ 0`, and the cumulative-ratio bound
`exp (-Λ (b j - b i)) ‖a i‖ ≤ ‖a j‖` for all `i < j`
(i.e. `D j - D i ≤ Λ (b j - b i)`), some difference
`n = b j - b i` carries an anti-decay coefficient
`‖h n‖ ≥ (‖h 0‖ / j) exp (-Λ n)`. -/
theorem exists_antidecay_of_equation {a h : ℕ → ℂ} {b : ℕ → ℕ}
    {Λ : ℝ} {j : ℕ} (hj : 0 < j) (hh0 : h 0 ≠ 0) (haj : a j ≠ 0)
    (heq : ∑ i ∈ Finset.range j, h (b j - b i) * a i = -h 0 * a j)
    (hcum : ∀ i, i < j →
      Real.exp (-Λ * ((b j - b i : ℕ) : ℝ)) * ‖a i‖ ≤ ‖a j‖) :
    ∃ i, i < j ∧ (‖h 0‖ / j)
      * Real.exp (-Λ * ((b j - b i : ℕ) : ℝ)) ≤ ‖h (b j - b i)‖ := by
  by_contra hcon
  push Not at hcon
  have hpos : 0 < ‖h 0‖ * ‖a j‖ / j := by
    apply div_pos _ (by exact_mod_cast hj)
    exact mul_pos (norm_pos_iff.mpr hh0) (norm_pos_iff.mpr haj)
  have hterm : ∀ i ∈ Finset.range j,
      ‖h (b j - b i) * a i‖ < ‖h 0‖ * ‖a j‖ / j := by
    intro i hi
    rw [Finset.mem_range] at hi
    have hlt : ‖h (b j - b i)‖
        < (‖h 0‖ / j) * Real.exp (-Λ * ((b j - b i : ℕ) : ℝ)) :=
      hcon i hi
    by_cases hai : a i = 0
    · rw [hai, mul_zero, norm_zero]
      exact hpos
    · calc ‖h (b j - b i) * a i‖
          = ‖h (b j - b i)‖ * ‖a i‖ := norm_mul _ _
        _ < ((‖h 0‖ / j)
              * Real.exp (-Λ * ((b j - b i : ℕ) : ℝ))) * ‖a i‖ :=
            mul_lt_mul_of_pos_right hlt (norm_pos_iff.mpr hai)
        _ = (‖h 0‖ / j)
              * (Real.exp (-Λ * ((b j - b i : ℕ) : ℝ)) * ‖a i‖) := by
            ring
        _ ≤ (‖h 0‖ / j) * ‖a j‖ :=
            mul_le_mul_of_nonneg_left (hcum i hi)
              (div_nonneg (norm_nonneg _) (by positivity))
        _ = ‖h 0‖ * ‖a j‖ / j := by ring
  have hsumlt : ∑ i ∈ Finset.range j, ‖h (b j - b i) * a i‖
      < ∑ _i ∈ Finset.range j, ‖h 0‖ * ‖a j‖ / j :=
    Finset.sum_lt_sum_of_nonempty
      (Finset.nonempty_range_iff.mpr (by omega)) hterm
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsumlt
  have hjR : (j : ℝ) ≠ 0 := by exact_mod_cast (by omega : j ≠ 0)
  rw [mul_div_cancel₀ _ hjR] at hsumlt
  have hnorm : ‖∑ i ∈ Finset.range j, h (b j - b i) * a i‖
      ≤ ∑ i ∈ Finset.range j, ‖h (b j - b i) * a i‖ :=
    norm_sum_le _ _
  rw [heq] at hnorm
  have heqnorm : ‖-h 0 * a j‖ = ‖h 0‖ * ‖a j‖ := by
    rw [norm_mul, norm_neg]
  rw [heqnorm] at hnorm
  linarith

/-- **Cumulative break or anti-decay (the flip dichotomy).**
Under the finite-fiber coefficient equation at `j`, either
the cumulative ratio breaks level `Λ` before `j`, or `h` has
an anti-decay coefficient on a support difference.  In
particular a finite-fiber model with cumulative ratio
`≤ Λ = ρ ψ j` before every large `j` forces anti-decay
`h`-coefficients at every such `j`; excluding that model (or
exhibiting it) is exactly the residual after #33–#35. -/
theorem cumulative_break_or_antidecay {a h : ℕ → ℂ} {b : ℕ → ℕ}
    {Λ : ℝ} {j : ℕ} (hj : 0 < j) (hh0 : h 0 ≠ 0) (haj : a j ≠ 0)
    (heq : ∑ i ∈ Finset.range j, h (b j - b i) * a i = -h 0 * a j) :
    (∃ i, i < j ∧ ‖a j‖
        < Real.exp (-Λ * ((b j - b i : ℕ) : ℝ)) * ‖a i‖)
    ∨ (∃ i, i < j ∧ (‖h 0‖ / j)
        * Real.exp (-Λ * ((b j - b i : ℕ) : ℝ))
        ≤ ‖h (b j - b i)‖) := by
  by_cases hcum : ∀ i, i < j →
      Real.exp (-Λ * ((b j - b i : ℕ) : ℝ)) * ‖a i‖ ≤ ‖a j‖
  · exact Or.inr (exists_antidecay_of_equation hj hh0 haj heq hcum)
  · push Not at hcum
    obtain ⟨i, hij, hlt⟩ := hcum
    exact Or.inl ⟨i, hij, hlt⟩

end LiminfRatio517

#print axioms LiminfRatio517.increment_le_of_ratio_ge
#print axioms LiminfRatio517.tail_lt_section_of_ratio_ge
#print axioms LiminfRatio517.term_gt_of_ratio_le_one
#print axioms LiminfRatio517.exists_antidecay_of_equation
#print axioms LiminfRatio517.cumulative_break_or_antidecay
