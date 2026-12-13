import Mathlib

open scoped BigOperators

namespace SupportComplement517

theorem weighted_incidence (Q I : Finset ℕ) (w : ℕ → ℝ)
    (m : ℕ → ℕ → ℝ) (K : ℝ)
    (hw : ∀ i ∈ I, 0 ≤ w i)
    (hc : ∀ i ∈ I, (∑ q ∈ Q, m q i) ≤ K) :
    (∑ q ∈ Q, ∑ i ∈ I, w i * m q i) ≤ K * (∑ i ∈ I, w i) := by
  rw [Finset.sum_comm]
  calc
    _ = ∑ i ∈ I, w i * (∑ q ∈ Q, m q i) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
    _ ≤ ∑ i ∈ I, w i * K := by
      apply Finset.sum_le_sum
      intro i hi
      exact mul_le_mul_of_nonneg_left (hc i hi) (hw i hi)
    _ = K * (∑ i ∈ I, w i) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      exact mul_comm _ _

theorem rank_two_cauchy (a b x y : ℝ) :
    (a*x+b*y)^2 ≤ (a^2+b^2)*(x^2+y^2) := by
  nlinarith [sq_nonneg (a*y-b*x)]

end SupportComplement517

#print axioms SupportComplement517.weighted_incidence
#print axioms SupportComplement517.rank_two_cauchy
