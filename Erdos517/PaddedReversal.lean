module

public import Erdos517.RootEscape
public import Erdos517.MahlerDerivativeSharp

@[expose] public section

open Polynomial

namespace Erdos517

/-! Fixed-degree reflection connects the sharp derivative theorem to the
existing Mahler elimination and root-escape interfaces. -/

/-- Reflection at a prescribed degree, retaining padding when cancellation
lowers the actual degree. -/
noncomputable def paddedReverse (n : ℕ) (P : ℂ[X]) : ℂ[X] :=
  X^(n-P.natDegree) * P.reverse

theorem coeff_shift_X (P : ℂ[X]) (k j : ℕ) :
    (X^k * P).coeff j = if k ≤ j then P.coeff (j-k) else 0 := by
  induction k generalizing j with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_assoc]
    cases j with
    | zero => simp [Polynomial.coeff_X_mul_zero]
    | succ j =>
      rw [Polynomial.coeff_X_mul, ih]
      simp only [Nat.succ_le_succ_iff, Nat.succ_sub_succ_eq_sub]

theorem coeff_paddedReverse (n : ℕ) (P : ℂ[X]) (hd : P.natDegree ≤ n) (j : ℕ) :
    (paddedReverse n P).coeff j = if j ≤ n then P.coeff (n-j) else 0 := by
  rw [paddedReverse, coeff_shift_X]
  by_cases hj : n-P.natDegree ≤ j
  · rw [if_pos hj, Polynomial.coeff_reverse]
    by_cases hjn : j ≤ n
    · rw [if_pos hjn, Polynomial.revAt_le (by omega : j-(n-P.natDegree) ≤ P.natDegree)]
      rw [show P.natDegree-(j-(n-P.natDegree)) = n-j by omega]
    · rw [if_neg hjn, Polynomial.revAt_eq_self_of_lt (by omega : P.natDegree < j-(n-P.natDegree))]
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  · rw [if_neg hj, if_pos (by omega : j ≤ n)]
    symm
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)

theorem natDegree_paddedReverse_le (n : ℕ) (P : ℂ[X]) (hd : P.natDegree ≤ n) :
    (paddedReverse n P).natDegree ≤ n := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro j hj
  rw [coeff_paddedReverse n P hd, if_neg (by omega : ¬ j ≤ n)]

theorem mahlerMeasure_paddedReverse (n : ℕ) (P : ℂ[X]) :
    (paddedReverse n P).mahlerMeasure = P.mahlerMeasure := by
  rw [paddedReverse, mahlerMeasure_X_pow_mul, mahlerMeasure_reverse]

/-- Exact conjugation of elimination by fixed-degree reflection. The X factor
is essential: the derivative has lost its constant slot under reflection. -/
theorem paddedReverse_elimStep (Q : ℂ[X]) (n : ℕ) (hn : n = Q.natDegree)
    (hn0 : 0 < n) :
    paddedReverse n (elimStep Q n) =
      C ((n : ℂ)⁻¹) * (X * (paddedReverse n Q).derivative) := by
  have hd : (elimStep Q n).natDegree ≤ n :=
    (natDegree_elimStep_le Q hn0 hn).trans (by omega)
  have hQd : Q.natDegree ≤ n := hn.ge
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn0.ne'
  ext j
  rw [coeff_paddedReverse n (elimStep Q n) hd, Polynomial.coeff_C_mul]
  cases j with
  | zero =>
    rw [Polynomial.coeff_X_mul_zero, mul_zero, if_pos (Nat.zero_le n), Nat.sub_zero,
      coeff_elimStep, div_self hnC, sub_self, mul_zero]
  | succ j =>
    rw [Polynomial.coeff_X_mul, Polynomial.coeff_derivative,
      coeff_paddedReverse n Q hQd]
    by_cases hj : j+1 ≤ n
    · simp only [Nat.succ_eq_add_one, if_pos hj]
      rw [coeff_elimStep, Nat.cast_sub hj]
      field_simp [hnC] <;> ring
    · simp [Nat.succ_eq_add_one, hj]

/-- The previously open contraction, now using the pinned sharp derivative
theorem and fixed-degree reflection. Includes the degree-zero case. -/
theorem elimStep_mahlerMeasure_le (Q : ℂ[X]) (n : ℕ) (_hQ : Q ≠ 0)
    (hn : n = Q.natDegree) :
    (elimStep Q n).mahlerMeasure ≤ Q.mahlerMeasure := by
  by_cases hn0 : n = 0
  · subst n
    -- n is zero here by hn0; use its equation instead of degree reasoning.
    simp [elimStep, hn0]
  · have hnpos : 0 < n := Nat.pos_of_ne_zero hn0
    have hnR : 0 < (n : ℝ) := by exact_mod_cast hnpos
    let R := paddedReverse n Q
    have hdeg : (R.natDegree : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast natDegree_paddedReverse_le n Q hn.ge
    have hM : 0 ≤ R.mahlerMeasure := by
      by_cases h : R = 0
      · simp [h]
      · exact (Polynomial.mahlerMeasure_pos_of_ne_zero h).le
    have hder := (Erdos517Sharp.mahlerMeasure_derivative_le_sharp R).trans
      (mul_le_mul_of_nonneg_right hdeg hM)
    have hX : (X * R.derivative).mahlerMeasure = R.derivative.mahlerMeasure := by
      simpa only [pow_one] using mahlerMeasure_X_pow_mul 1 R.derivative
    calc
      _ = (paddedReverse n (elimStep Q n)).mahlerMeasure :=
        (mahlerMeasure_paddedReverse n (elimStep Q n)).symm
      _ = (C ((n : ℂ)⁻¹) * (X * R.derivative)).mahlerMeasure := by
        rw [paddedReverse_elimStep Q n hn hnpos]
      _ = (n : ℝ)⁻¹ * R.derivative.mahlerMeasure := by
        rw [Polynomial.mahlerMeasure_mul, hX]
        simp [norm_inv, Complex.norm_natCast]
      _ ≤ (n : ℝ)⁻¹ * ((n : ℝ) * R.mahlerMeasure) :=
        mul_le_mul_of_nonneg_left hder (inv_nonneg.mpr hnR.le)
      _ = Q.mahlerMeasure := by
        rw [← mul_assoc, inv_mul_cancel₀ hnR.ne', one_mul]
        exact mahlerMeasure_paddedReverse n Q

/-- The tagged coefficient bound without a contraction premise. -/
theorem mahlerMeasure_ge_sharp (Q : ℂ[X]) (m : ℕ)
    (hm : m < Q.natDegree) (hbm : Q.coeff m ≠ 0) :
    ‖Q.coeff m‖ * ∏ j ∈ Q.support.filter (fun j ↦ m < j), (1 - (m : ℝ) / (j : ℝ))
      ≤ Q.mahlerMeasure :=
  mahlerMeasure_ge_of_contraction elimStep_mahlerMeasure_le Q m hm hbm

/-- The polynomial root-escape bound with its contraction hypothesis discharged.
This is not the entire-function assembly or the unrestricted Fabry theorem. -/
theorem root_escape_bound_sharp
    (P : ℂ[X]) (hP : P ≠ 0) (D m : ℕ) (hDm : D < m)
    (hsD : P.natTrailingDegree ≤ D) (hbm : P.coeff m ≠ 0)
    (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hδ : ∀ α ∈ P.roots, α ≠ 0 → δ ≤ ‖α‖)
    (S : ℝ) (hS : ∑ j ∈ P.support.filter (fun j ↦ m < j), (j : ℝ)⁻¹ ≤ S) :
    rootModulus P D ≤ rootEscapeConstant P D m δ
      * Real.exp ((m : ℝ) * S / ((m : ℝ) - D)) :=
  root_escape_bound elimStep_mahlerMeasure_le P hP D m hDm hsD hbm δ hδ0 hδ1 hδ S hS

#print axioms coeff_shift_X
#print axioms coeff_paddedReverse
#print axioms natDegree_paddedReverse_le
#print axioms mahlerMeasure_paddedReverse
#print axioms paddedReverse_elimStep
#print axioms elimStep_mahlerMeasure_le
#print axioms mahlerMeasure_ge_sharp
#print axioms root_escape_bound_sharp

end Erdos517
