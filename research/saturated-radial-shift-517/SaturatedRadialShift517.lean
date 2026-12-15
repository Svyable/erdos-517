import Mathlib

namespace SaturatedRadialShift517

/-- An upward sign crossing survives a positive backward difference. -/
theorem upward_crossing (x y c : ℝ) (hx : x < 0) (hy : 0 < y)
    (hc : 0 < c) : 0 < y - c * x := by
  have hp := mul_neg_of_pos_of_neg hc hx
  linarith

/-- A downward sign crossing survives a positive backward difference. -/
theorem downward_crossing (x y c : ℝ) (hx : 0 < x) (hy : y < 0)
    (hc : 0 < c) : y - c * x < 0 := by
  have hp := mul_pos hc hx
  linarith

/-- A normalized saturated multiplier is bounded by the inverse denominator. -/
theorem factor_saturation (x y : ℝ) (hx : 0 < x) (hy : y ≤ 1) :
    y / x ≤ 1 / x := by
  exact div_le_div_of_nonneg_right hy hx.le

/-- The affine scalar charge for a weighted defect and a terminal interval. -/
theorem terminal_split (w b t M : ℝ) (ht : 0 < t)
    (hb : t * b ≤ w) : b + M * t ≤ w / t + M * t := by
  apply add_le_add_right
  apply (le_div_iff₀ ht).2
  simpa [mul_comm] using hb

end SaturatedRadialShift517

#print axioms SaturatedRadialShift517.upward_crossing
#print axioms SaturatedRadialShift517.downward_crossing
#print axioms SaturatedRadialShift517.factor_saturation
#print axioms SaturatedRadialShift517.terminal_split
