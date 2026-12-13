import Mathlib

/-! Finite balance of the logarithmic shifts. The root product, angular
limit and entire-function construction are not formalized here. -/
namespace AnnularBudget517

theorem depthSum (s : Finset ℕ) (x : ℕ → ℝ) (U : ℝ)
    (hzero : ∑ i ∈ s, x i = 0) :
    (∑ i ∈ s, (U - x i)) = (s.card : ℝ) * U := by
  rw [Finset.sum_sub_distrib, hzero, sub_zero]
  simp [nsmul_eq_mul]

end AnnularBudget517
#print axioms AnnularBudget517.depthSum
