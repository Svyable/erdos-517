import Mathlib

namespace PositiveShiftPhase517

/-- The positive inward-translation factor kills its designated mode. -/
theorem near_root (a : ℝ) :
    ((-a) + a) / (1 + a) = 0 := by
  simp

/-- The symmetric angular factor kills its designated mode. -/
theorem far_root (a : ℝ) :
    (a + ((-a) + (-a)) / 2) / (1 + a) = 0 := by
  have h : a + ((-a) + (-a)) / 2 = 0 := by ring
  rw [h, zero_div]

/-- A near index pays at least the reciprocal slope scale. -/
theorem near_count (y d : ℝ) (hy : 0 < y) (hd : d ^ 2 ≤ y ^ 2) :
    1 ≤ y * (2 * y / (y ^ 2 + d ^ 2)) := by
  have hpos : 0 < y ^ 2 + d ^ 2 := by positivity
  calc
    1 ≤ (y * (2 * y)) / (y ^ 2 + d ^ 2) := by
      apply (le_div_iff₀ hpos).2
      nlinarith only [hd]
    _ = y * (2 * y / (y ^ 2 + d ^ 2)) := by rw [mul_div_assoc]

/-- The far squared-step cost is bounded by the Lorentzian slope. -/
theorem far_variance (y d : ℝ) (hy : 0 < y) (hd : y ^ 2 < d ^ 2) :
    y / d ^ 2 ≤ 2 * y / (y ^ 2 + d ^ 2) := by
  have hpos : 0 < y ^ 2 + d ^ 2 := by positivity
  have hdpos : 0 < d ^ 2 := lt_of_le_of_lt (sq_nonneg y) hd
  apply (div_le_div_iff₀ hdpos hpos).2
  have hmul := mul_le_mul_of_nonneg_left hd.le hy.le
  nlinarith only [hmul]

/-- The optimized exponential tail exponent, before applying the exponential. -/
theorem tilt_exponent (y V delta : ℝ) (hV : V ≠ 0) :
    (delta / V)^2 * V / 2 - (delta / V - y) * delta =
      y * delta - delta^2 / (2 * V) := by
  field_simp
  ring

end PositiveShiftPhase517

#print axioms PositiveShiftPhase517.near_root
#print axioms PositiveShiftPhase517.far_root
#print axioms PositiveShiftPhase517.near_count
#print axioms PositiveShiftPhase517.far_variance
#print axioms PositiveShiftPhase517.tilt_exponent
