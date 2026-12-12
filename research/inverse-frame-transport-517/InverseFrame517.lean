import Mathlib

/-! Scalar cores for the written inverse-frame repair transport.
The analytic frame, matching and entire-function arguments are separate. -/
namespace InverseFrame517

theorem absorb_transport (a b x c : ℝ) (hab : b < a)
    (h : a * x ≤ b * x + c) : x ≤ c / (a - b) := by
  apply (le_div_iff₀ (sub_pos.mpr hab)).2
  nlinarith only [h]

theorem radial_power_defect (u : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (k : ℕ) :
    1 - u ^ k ≤ (k : ℝ) * (1 - u) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hnon : 0 ≤ (k : ℝ) * (1 - u) :=
      mul_nonneg (Nat.cast_nonneg k) (sub_nonneg.mpr hu1)
    have hstep := mul_le_mul_of_nonneg_left ih hu0
    have hbound : u * ((k : ℝ) * (1 - u)) ≤ (k : ℝ) * (1 - u) := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hu1 hnon
    rw [pow_succ, Nat.cast_succ]
    nlinarith only [hstep, hbound]

end InverseFrame517

#print axioms InverseFrame517.absorb_transport
#print axioms InverseFrame517.radial_power_defect
