module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Degree.TrailingDegree
public import Mathlib.Algebra.BigOperators.NatAntidiagonal
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Tactic.LinearCombination

/-!
# The coefficient recurrence behind Pólya's finite-order case of Erdős 517

Let `f(z) = ∑ cₘ zᵐ` satisfy `P f' - (P' + P Q') f = -w (P' + P Q')` for polynomials
`P ≠ 0`, `Q` and a constant `w`. Comparing the coefficients of `zᴺ` gives
`∑_{i+j=N} (pᵢ (j+1) c_{j+1} - bᵢ cⱼ) = -w b_N`, where `b = P' + P Q'`.

The coefficient with the largest index in this identity is `c_t`, `t = N + 1 - i₀`, where
`i₀` is the trailing degree of `P`, and its factor is `p_{i₀} (t - i₀) ≠ 0`. All other
coefficients have indices in a window of fixed length below `t`. So if `c` vanishes on that
window, `c_t = 0`. This is all that is used about the recurrence.
-/

@[expose] public section

open Polynomial Finset

namespace Erdos517.Polya

variable (P Q : ℂ[X])

/-- The polynomial `P' + P Q'`, the logarithmic-derivative factor of `P exp Q`. -/
noncomputable def bPoly : ℂ[X] := derivative P + P * derivative Q

lemma bPoly_coeff_lt (i : ℕ) (hi : i + 1 < P.natTrailingDegree) : (bPoly P Q).coeff i = 0 := by
  rw [bPoly, coeff_add, coeff_derivative, coeff_mul]
  rw [coeff_eq_zero_of_lt_natTrailingDegree hi, zero_mul, zero_add]
  refine Finset.sum_eq_zero fun x hx => ?_
  rw [mem_antidiagonal] at hx
  rw [coeff_eq_zero_of_lt_natTrailingDegree (by omega), zero_mul]

lemma bPoly_coeff_pred (h : 0 < P.natTrailingDegree) :
    (bPoly P Q).coeff (P.natTrailingDegree - 1) =
      P.coeff P.natTrailingDegree * (P.natTrailingDegree : ℂ) := by
  rw [bPoly, coeff_add, coeff_derivative, coeff_mul, Nat.sub_add_cancel h]
  have : ∑ x ∈ antidiagonal (P.natTrailingDegree - 1), P.coeff x.1 * (derivative Q).coeff x.2
      = 0 := by
    refine Finset.sum_eq_zero fun x hx => ?_
    rw [mem_antidiagonal] at hx
    rw [coeff_eq_zero_of_lt_natTrailingDegree (by omega), zero_mul]
  rw [this, add_zero]
  push_cast [Nat.cast_sub h]
  ring

/-- The coefficient identity of `P f' - (P' + P Q') f = -w (P' + P Q')` at `zᴺ`. -/
def CoeffIdentity (w : ℂ) (c : ℕ → ℂ) : Prop :=
  ∀ N : ℕ, ∑ x ∈ antidiagonal N,
      (P.coeff x.1 * ((x.2 + 1 : ℕ) : ℂ) * c (x.2 + 1) - (bPoly P Q).coeff x.1 * c x.2) =
    -w * (bPoly P Q).coeff N

/-- A run of vanishing coefficients just below a large index `t` forces `c t = 0`. -/
theorem eq_zero_of_window (hP : P ≠ 0) (w : ℂ) (c : ℕ → ℂ) (hc : CoeffIdentity P Q w c) :
    ∃ D T : ℕ, ∀ t ≥ T, (∀ j, t ≤ j + D → j < t → c j = 0) → c t = 0 := by
  set i₀ := P.natTrailingDegree with hi₀
  set d := max P.natDegree (bPoly P Q).natDegree
  refine ⟨d + 1, d + i₀ + 2, fun t ht hwin => ?_⟩
  -- Choose `N` with `N + 1 = t + i₀`.
  obtain ⟨N, hN⟩ : ∃ N, N + 1 = t + i₀ := ⟨t + i₀ - 1, by omega⟩
  have hid := hc N
  have hRHS : (bPoly P Q).coeff N = 0 :=
    coeff_eq_zero_of_natDegree_lt (by omega)
  rw [hRHS, mul_zero] at hid
  -- Every term other than those carrying `c t` vanishes.
  have hterm : ∀ x ∈ antidiagonal N,
      (P.coeff x.1 * ((x.2 + 1 : ℕ) : ℂ) * c (x.2 + 1) - (bPoly P Q).coeff x.1 * c x.2) =
        (if x.1 = i₀ then P.coeff i₀ * (t : ℂ) * c t else 0) -
          (if x.1 + 1 = i₀ then (bPoly P Q).coeff x.1 * c t else 0) := by
    intro x hx
    rw [mem_antidiagonal] at hx
    have hA : P.coeff x.1 * ((x.2 + 1 : ℕ) : ℂ) * c (x.2 + 1) =
        if x.1 = i₀ then P.coeff i₀ * (t : ℂ) * c t else 0 := by
      split_ifs with h
      · have : x.2 + 1 = t := by omega
        rw [h, this]
      · rcases lt_or_gt_of_ne h with h | h
        · rw [coeff_eq_zero_of_lt_natTrailingDegree h, zero_mul, zero_mul]
        · by_cases hd : x.1 ≤ P.natDegree
          · rw [hwin (x.2 + 1) (by omega) (by omega), mul_zero]
          · rw [coeff_eq_zero_of_natDegree_lt (by omega), zero_mul, zero_mul]
    have hB : (bPoly P Q).coeff x.1 * c x.2 =
        if x.1 + 1 = i₀ then (bPoly P Q).coeff x.1 * c t else 0 := by
      split_ifs with h
      · have : x.2 = t := by omega
        rw [this]
      · rcases lt_or_gt_of_ne h with h | h
        · rw [bPoly_coeff_lt P Q _ h, zero_mul]
        · by_cases hd : x.1 ≤ (bPoly P Q).natDegree
          · rw [hwin x.2 (by omega) (by omega), mul_zero]
          · rw [coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]
    rw [hA, hB]
  rw [Finset.sum_congr rfl hterm] at hid
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i _ => (if i = i₀ then P.coeff i₀ * (t : ℂ) * c t else 0) -
      (if i + 1 = i₀ then (bPoly P Q).coeff i * c t else 0)), Finset.sum_sub_distrib,
    Finset.sum_ite_eq' (range (N + 1)) i₀, if_pos (mem_range.mpr (by omega))] at hid
  have hp : P.coeff i₀ ≠ 0 := by
    exact (trailingCoeff_nonzero_iff_nonzero (p := P)).mpr hP
  have ht0 : ((t : ℂ) - (i₀ : ℂ)) ≠ 0 := by
    rw [sub_ne_zero]; exact_mod_cast (by omega : t ≠ i₀)
  have key : P.coeff i₀ * ((t : ℂ) - i₀) * c t = 0 := by
    rcases Nat.eq_zero_or_pos i₀ with h0 | h0
    · have : ∑ i ∈ range (N + 1),
          (if i + 1 = i₀ then (bPoly P Q).coeff i * c t else 0) = 0 :=
        Finset.sum_eq_zero fun i _ => if_neg (by omega)
      rw [this, sub_zero] at hid
      rw [h0] at hid ⊢; simpa using hid
    · have : ∑ i ∈ range (N + 1),
          (if i + 1 = i₀ then (bPoly P Q).coeff i * c t else 0) =
            (bPoly P Q).coeff (i₀ - 1) * c t := by
        rw [Finset.sum_eq_single (i₀ - 1)]
        · rw [if_pos (by omega)]
        · intro i _ hi; rw [if_neg (by omega)]
        · intro h; exact absurd (mem_range.mpr (by omega)) h
      rw [this, hi₀, bPoly_coeff_pred P Q h0, ← hi₀] at hid
      linear_combination hid
  rcases mul_eq_zero.mp key with h | h
  · exact absurd h (mul_ne_zero hp ht0)
  · exact h

end Erdos517.Polya
