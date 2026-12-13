import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-! Finite scalar cores for the local escape-budget note.
These do not formalize Mahler measure, the entropy estimate, or the infinite construction. -/

namespace LocalEscapeBudget517

theorem near_factor_cross (n x y : ℝ) (hn : 0 ≤ n) (hxy : x ≤ y) :
    (x - n) * y ≤ (y - n) * x := by
  nlinarith [mul_nonneg hn (sub_nonneg.mpr hxy)]

theorem far_factor_cross (B n j : ℝ) (h : B * n ≤ j) :
    (B - 1) * j ≤ B * (j - n) := by
  nlinarith

theorem packet_step (q : ℝ) (hq : q ≠ 0) (hq1 : q + 1 ≠ 0) :
    (1 / q) * (q / (q + 1)) = 1 / (q + 1) := by
  field_simp

theorem lag_rearrange (d e c ell : ℝ) (he : e < 1)
    (h : c ≤ (1 - e)⁻¹ * d * (1 + ell)) :
    (1 - e) * c - d ≤ d * ell := by
  have hp : 0 < 1 - e := by linarith
  have h' : (1 - e) * c ≤ d * (1 + ell) := by
    calc
      (1 - e) * c ≤ (1 - e) * ((1 - e)⁻¹ * d * (1 + ell)) :=
        mul_le_mul_of_nonneg_left h hp.le
      _ = ((1 - e) * (1 - e)⁻¹) * d * (1 + ell) := by ring
      _ = d * (1 + ell) := by rw [mul_inv_cancel₀ hp.ne', one_mul]
  nlinarith

#print axioms near_factor_cross
#print axioms far_factor_cross
#print axioms packet_step
#print axioms lag_rearrange

end LocalEscapeBudget517
