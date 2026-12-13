import Mathlib

namespace ConfluentRepair517

/-- Scalar cost of the reciprocal-degree filter. -/
theorem filter_charge (C x : ℝ) (hx : x < 1)
    (h : (2 * C + 1) * x ≤ 1) : C * x / (1 - x) ≤ 1 / 2 := by
  apply (div_le_iff₀ (sub_pos.mpr hx)).2
  nlinarith only [h]

/-- Squaring the half-value estimate and applying the energy budget. -/
theorem square_budget (v l E K : ℝ) (hv : 0 ≤ v)
    (hl : v / 2 ≤ l) (hcs : l * l ≤ E * K) : v * v ≤ 4 * E * K := by
  have hh : 0 ≤ (l - v / 2) * (l + v / 2) :=
    mul_nonneg (sub_nonneg.mpr hl) (by linarith)
  nlinarith only [hh, hcs]

end ConfluentRepair517

#print axioms ConfluentRepair517.filter_charge
#print axioms ConfluentRepair517.square_budget
