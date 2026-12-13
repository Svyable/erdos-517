import Mathlib

namespace PrefixRotation517

theorem weighted_square_bound (p x : ℝ) (hp : 0 ≤ p)
    (hx : x ^ 2 ≤ 1) : p * x ^ 2 ≤ p :=
  calc
    p * x ^ 2 ≤ p * 1 := mul_le_mul_of_nonneg_left hx hp
    _ = p := mul_one p

theorem inverse_weight_floor (k : ℕ) (w : ℝ) (hk : 0 < k)
    (h : 1 ≤ (k : ℝ) * w) : 1 / (k : ℝ) ≤ w := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  exact (div_le_iff₀ hk').2 (by simpa [mul_comm] using h)

end PrefixRotation517

#print axioms PrefixRotation517.weighted_square_bound
#print axioms PrefixRotation517.inverse_weight_floor
