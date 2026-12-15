import Mathlib

namespace EnergyTiltedHankelTransport517

/-- The divisor-incidence budget separates into two nonnegative block weights. -/
theorem block_pair (j k : ℕ) : j + k + 1 ≤ (j + 1) * (k + 1) := by
  calc
    j + k + 1 ≤ j * k + (j + k + 1) := by omega
    _ = (j + 1) * (k + 1) := by ring

/-- A lower bound for the actual normalizing energy gives a uniform ratio bound. -/
theorem gram_normalization (e B den err : ℝ)
    (he : 0 ≤ e) (he1 : e < 1) (hB : 0 ≤ B)
    (hd : 1 - e ≤ den) (herr : err ≤ e * (1 + B)) :
    err / den ≤ e * (1 + B) / (1 - e) := by
  have hp : 0 < 1 - e := sub_pos.mpr he1
  have hden : 0 < den := lt_of_lt_of_le hp hd
  have hnum : 0 ≤ e * (1 + B) := mul_nonneg he (by linarith)
  apply (div_le_div_iff₀ hden hp).2
  exact le_trans (mul_le_mul_of_nonneg_right herr hp.le)
    (mul_le_mul_of_nonneg_left hd hnum)

/-- The two-point unnormalized variance equals its cross-rectangle charge. -/
theorem two_point_variance (p q x y : ℝ) :
    (p + q) * (p * x^2 + q * y^2) - (p * x + q * y)^2 =
      p * q * (x - y)^2 := by ring

/-- A bounded positive defect and a per-atom cap imply a count of actual positions. -/
theorem positive_count (v B δ mass count : ℝ)
    (hB : 0 < B) (hδ : 0 < δ)
    (hmean : v / 4 ≤ v / 8 + 2 * mass)
    (hcap : mass ≤ 16 * B * δ * count) :
    v / (256 * B * δ) ≤ count := by
  have hp : 0 < 256 * B * δ := mul_pos (mul_pos (by norm_num) hB) hδ
  apply (div_le_iff₀ hp).2
  nlinarith only [hmean, hcap]

end EnergyTiltedHankelTransport517

#print axioms EnergyTiltedHankelTransport517.block_pair
#print axioms EnergyTiltedHankelTransport517.gram_normalization
#print axioms EnergyTiltedHankelTransport517.two_point_variance
#print axioms EnergyTiltedHankelTransport517.positive_count
