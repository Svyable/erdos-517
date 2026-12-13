import Mathlib

open scoped BigOperators

namespace CommonTailBlaschke517

/-- At each root, all non-owner multiplicities are charged to their
pairwise overlaps with an index of maximal multiplicity. -/
theorem owner_overlap {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (m : ι → ℕ) (o : ι) (ho : o ∈ s)
    (hm : ∀ i ∈ s, m i ≤ m o) :
    (∑ i ∈ s, m i) = m o + ∑ i ∈ s.erase o, min (m i) (m o) := by
  have he : (∑ i ∈ s.erase o, min (m i) (m o)) =
      ∑ i ∈ s.erase o, m i := by
    apply Finset.sum_congr rfl
    intro i hi
    exact min_eq_left (hm i (Finset.mem_of_mem_erase hi))
  rw [he, add_comm (m o)]
  exact (Finset.sum_erase_add s m ho).symm

/-- Reverse norm budget after support projection. The actual projected
correlation norm bound is an explicit hypothesis. -/
theorem supported_defect_floor {H : Type*} [SeminormedAddCommGroup H]
    (x y : H) (p : ℝ) (hy : ‖y‖ ≤ p * ‖x‖) :
    (1 - p) * ‖x‖ ≤ ‖x - y‖ := by
  have htri : ‖x‖ ≤ ‖x - y‖ + ‖y‖ := by
    simpa only [sub_add_cancel] using (norm_add_le (x - y) y)
  nlinarith only [hy, htri]

/-- The finite-window budget allows an explicit separate future leakage. -/
theorem window_defect_floor {H : Type*} [SeminormedAddCommGroup H]
    (x y z : H) (p t : ℝ)
    (hy : ‖y‖ ≤ p * ‖x‖) (hz : ‖z‖ ≤ p * t) :
    (1 - p) * ‖x‖ - p * t ≤ ‖x - (y + z)‖ := by
  have h₁ : ‖x‖ ≤ ‖x - (y + z)‖ + ‖y + z‖ := by
    simpa only [sub_add_cancel] using (norm_add_le (x - (y + z)) (y + z))
  have h₂ : ‖y + z‖ ≤ ‖y‖ + ‖z‖ := norm_add_le y z
  nlinarith only [hy, hz, h₁, h₂]

/-- Small supported defects force a future norm budget. -/
theorem recovery_norm_charge (p eta a b d : ℝ) (hp : 0 < p)
    (hfloor : (1 - p) * a - p * b ≤ d) (hsmall : d ≤ eta * a) :
    ((1 - p - eta) / p) * a ≤ b := by
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ hp).2
  nlinarith only [hfloor, hsmall]

end CommonTailBlaschke517

#print axioms CommonTailBlaschke517.owner_overlap
#print axioms CommonTailBlaschke517.supported_defect_floor
#print axioms CommonTailBlaschke517.window_defect_floor
#print axioms CommonTailBlaschke517.recovery_norm_charge
