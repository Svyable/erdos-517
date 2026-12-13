import Mathlib

namespace AnnularEnvelope517

/-- Combine the nonnegative inner-circle mean with the strip Harnack mean budget. -/
theorem width_cancel (a d D v C L : ℝ) (ha : 0 < a)
    (hinner : 0 ≤ v - (d - D) * a) (hmean : v ≤ a * (C * L)) :
    d - D ≤ C * L := by
  apply (mul_le_mul_right ha).mp
  have h : (d - D) * a ≤ a * (C * L) := by linarith only [hinner, hmean]
  simpa only [mul_comm a (C * L)] using h

/-- Extract the necessary envelope movement from an upper bound on log mass. -/
theorem dispersion_floor (d D C h delta u L : ℝ)
    (hC : 0 < C) (hh : 0 < h)
    (hbudget : d - D ≤ C * L) (hmass : L ≤ h * delta + u) :
    ((d - D) / C - u) / h ≤ delta := by
  have h₁ : (d - D) / C ≤ L := (div_le_iff₀ hC).2 (by
    simpa only [mul_comm L C] using hbudget)
  apply (div_le_iff₀ hh).2
  have h₂ : (d - D) / C - u ≤ h * delta := by linarith only [h₁, hmass]
  simpa only [mul_comm h delta] using h₂

/-- A strict upper bound on the mass budget falsifies the plateau conditions. -/
theorem strict_budget_obstruction (a d D v C L : ℝ) (ha : 0 < a)
    (hinner : 0 ≤ v - (d - D) * a) (hmean : v ≤ a * (C * L))
    (hstrict : C * L < d - D) : False :=
  (not_lt_of_ge (width_cancel a d D v C L ha hinner hmean)) hstrict

end AnnularEnvelope517

#print axioms AnnularEnvelope517.width_cancel
#print axioms AnnularEnvelope517.dispersion_floor
#print axioms AnnularEnvelope517.strict_budget_obstruction
