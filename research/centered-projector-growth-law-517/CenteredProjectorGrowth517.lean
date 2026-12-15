import Mathlib

namespace CenteredProjectorGrowth517

/-- The geometric Laplace charge is at most two when its slope is at most half the disk budget. -/
theorem laplace_charge (delta k : ℝ) (hd : 0 < delta)
    (hk : k ≤ delta / 2) : delta / (delta - k) ≤ 2 := by
  apply (div_le_iff₀ (by linarith : 0 < delta - k)).2
  linarith

/-- The centered harmonic budget forces a fixed fractional index movement. -/
theorem movement_floor (a d D Delta J : ℝ) (ha : 0 < a)
    (hD : 8 * D ≤ d) (hJ : 24 * J ≤ a * d)
    (hbudget : a * (d - D) ≤ 3 * (2 * a * Delta + J)) :
    d / 8 ≤ Delta := by
  have hD' := mul_le_mul_of_nonneg_left hD ha.le
  by_contra! h
  have hpos : 0 < a * (d / 8 - Delta) := mul_pos ha (sub_pos.mpr h)
  nlinarith only [hD', hJ, hbudget, hpos]

/-- A centered movement on a nested interval forces one-sided multiplicative growth. -/
theorem window_growth (d e l r y : ℝ)
    (h₁ : d ≤ l) (h₂ : l ≤ e) (h₃ : e ≤ r) (h₄ : r ≤ y)
    (hmove : e / 8 ≤ max (r - e) (e - l)) :
    9 * d / 8 ≤ y := by
  rcases le_total (r - e) (e - l) with h | h
  · rw [max_eq_right h] at hmove
    linarith
  · rw [max_eq_left h] at hmove
    linarith

end CenteredProjectorGrowth517

#print axioms CenteredProjectorGrowth517.laplace_charge
#print axioms CenteredProjectorGrowth517.movement_floor
#print axioms CenteredProjectorGrowth517.window_growth
