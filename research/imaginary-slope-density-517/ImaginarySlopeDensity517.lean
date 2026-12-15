import Mathlib

namespace ImaginarySlopeDensity517

open scoped BigOperators

/-- An imaginary shift changes the sign of each centered quadratic factor. -/
theorem imaginary_factor {R : Type*} [CommRing R] (i b x : R)
    (hi : i * i = -1) :
    1 - b * (i * x)^2 = 1 + b * x^2 := by
  calc
    1 - b * (i * x)^2 = 1 - b * (i * i) * x^2 := by ring
    _ = 1 + b * x^2 := by rw [hi]; ring

/-- The factor alignment is simultaneous, including repeated factors. -/
theorem imaginary_product {α R : Type*} [CommRing R] (s : Finset α)
    (i x : R) (b : α → R) (hi : i * i = -1) :
    (∏ a ∈ s, (1 - b a * (i * x)^2)) =
      ∏ a ∈ s, (1 + b a * x^2) := by
  apply Finset.prod_congr rfl
  intro a _
  exact imaginary_factor i (b a) x hi

/-- Removing the constant term of the operator gives the stronger slope charge. -/
theorem norm_charge (delta eta E : ℝ) (hδ : 0 < delta) (hE : 0 ≤ E)
    (h : eta < delta → delta - eta ≤ E * eta) :
    delta ≤ (1 + E) * eta := by
  by_cases hh : eta < delta
  · have hsmall := h hh
    nlinarith only [hsmall]
  · have hlarge : delta ≤ eta := le_of_not_gt hh
    have hpos : 0 ≤ eta := le_trans hδ.le hlarge
    have hprod : 0 ≤ E * eta := mul_nonneg hE hpos
    nlinarith only [hlarge, hprod]

/-- The slope upper bound translates the analytic charge into a cardinality floor. -/
theorem density_bridge (delta eta E C rho : ℝ)
    (hE : 0 ≤ E) (hC : 0 < C)
    (hcharge : delta ≤ (1 + E) * eta) (hupper : eta ≤ C * rho) :
    delta / ((1 + E) * C) ≤ rho := by
  have hp : 0 < 1 + E := by linarith
  apply (div_le_iff₀ (mul_pos hp hC)).2
  calc
    delta ≤ (1 + E) * eta := hcharge
    _ ≤ (1 + E) * (C * rho) := mul_le_mul_of_nonneg_left hupper hp.le
    _ = rho * ((1 + E) * C) := by ring

end ImaginarySlopeDensity517

#print axioms ImaginarySlopeDensity517.imaginary_factor
#print axioms ImaginarySlopeDensity517.imaginary_product
#print axioms ImaginarySlopeDensity517.norm_charge
#print axioms ImaginarySlopeDensity517.density_bridge
