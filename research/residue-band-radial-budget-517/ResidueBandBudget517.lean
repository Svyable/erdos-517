import Mathlib

open scoped BigOperators

namespace ResidueBandBudget517

/-- Nonnegative root costs pay the positive part of each signed defect. -/
theorem sum_positive_exposure_le_charge {ι : Type*} (I : Finset ι)
    (E cost : ι → ℝ) (hn : ∀ i ∈ I, 0 ≤ cost i)
    (h : ∀ i ∈ I, E i ≤ cost i) :
    (∑ i ∈ I, max 0 (E i)) ≤ ∑ i ∈ I, cost i := by
  apply Finset.sum_le_sum
  intro i hi
  exact max_le (hn i hi) (h i hi)

/-- The two sides of a radial recovery window have one joint energy budget. -/
theorem two_energy_budget (a b c d : ℝ) :
    (a * c + b * d)^2 ≤ (a^2 + b^2) * (c^2 + d^2) := by
  nlinarith only [sq_nonneg (a * d - b * c)]

/-- Cross-multiplied average bound from a deterministic unordered-pair charge. -/
theorem quadratic_pair_average (N B K Z : ℝ)
    (hN : 0 ≤ N) (hB : 0 ≤ B) (hK : 0 ≤ K)
    (hZ : 2 * N * Z ≤ B * K * (K - 1)) :
    2 * N^2 * Z ≤ B * K^2 * (N + 1) := by
  have h₁ := mul_le_mul_of_nonneg_right hZ hN
  have h₂ := mul_nonneg (mul_nonneg hB hK) hN
  have h₃ := mul_nonneg hB (sq_nonneg K)
  nlinarith only [h₁, h₂, h₃]

end ResidueBandBudget517

#print axioms ResidueBandBudget517.sum_positive_exposure_le_charge
#print axioms ResidueBandBudget517.two_energy_budget
#print axioms ResidueBandBudget517.quadratic_pair_average
