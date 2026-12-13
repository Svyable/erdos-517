import Mathlib

namespace OversampledRotation517

theorem variance_factor (q k s : ℝ) (hs : s ≠ 0) (hq : q - k ≠ 0) :
    1 - q * (s - k) / (s * (q - k)) =
      k * (q - s) / (s * (q - k)) := by
  field_simp [hs, hq] <;> ring

theorem residual_charge (s d b a : ℝ) (hs : 0 < s) (hd : 0 < d)
    (ha : 0 ≤ a) (h : d ≤ s * b) :
    a / s ≤ b * a / d := by
  apply (div_le_div_iff₀ hs hd).2
  calc
    a * d ≤ a * (s * b) := mul_le_mul_of_nonneg_left h ha
    _ = b * a * s := by ring

end OversampledRotation517

#print axioms OversampledRotation517.variance_factor
#print axioms OversampledRotation517.residual_charge
