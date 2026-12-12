import Mathlib

/-! Finite symmetric row-budget inequalities used in the written joint root-sample
transport. This does not formalize the analytic sampling or the Erdős conjecture. -/

namespace JointRepair517

theorem pair_bound {q a b : ℝ} (hq : 0 ≤ q) :
    2 * (q * a * b) ≤ q * a^2 + q * b^2 := by
  have h := mul_nonneg hq (sq_nonneg (a - b))
  nlinarith only [h]

theorem row_budget {ι : Type*} (s : Finset ι) (q : ι → ι → ℝ)
    (v : ι → ℝ) (L : ℝ)
    (hq : ∀ i ∈ s, ∀ j ∈ s, 0 ≤ q i j)
    (hsym : ∀ i ∈ s, ∀ j ∈ s, q i j = q j i)
    (hrow : ∀ i ∈ s, (∑ j ∈ s, q i j) ≤ L) :
    (∑ i ∈ s, ∑ j ∈ s, q i j * v i * v j) ≤ L * ∑ i ∈ s, v i^2 := by
  have hflip :
      (∑ i ∈ s, ∑ j ∈ s, q i j * (v j)^2) =
        ∑ i ∈ s, ∑ j ∈ s, q i j * (v i)^2 := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    rw [hsym j hj i hi]
  have hc :
      (∑ i ∈ s, ∑ j ∈ s, q i j * (v i)^2) =
        ∑ i ∈ s, (∑ j ∈ s, q i j) * (v i)^2 := by
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_mul]
  have hb :
      (∑ i ∈ s, (∑ j ∈ s, q i j) * (v i)^2) ≤ L * ∑ i ∈ s, v i^2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    exact mul_le_mul_of_nonneg_right (hrow i hi) (sq_nonneg (v i))
  have h :
      2 * (∑ i ∈ s, ∑ j ∈ s, q i j * v i * v j) ≤
        2 * (∑ i ∈ s, (∑ j ∈ s, q i j) * (v i)^2) := by
    calc
      _ = ∑ i ∈ s, ∑ j ∈ s, 2 * (q i j * v i * v j) := by
        simp only [Finset.mul_sum]
      _ ≤ ∑ i ∈ s, ∑ j ∈ s, (q i j * (v i)^2 + q i j * (v j)^2) := by
        apply Finset.sum_le_sum
        intro i hi
        apply Finset.sum_le_sum
        intro j hj
        exact pair_bound (hq i hi j hj)
      _ = _ := by
        simp only [Finset.sum_add_distrib, hflip, hc]
        ring
  linarith only [h, hb]

end JointRepair517

#print axioms JointRepair517.pair_bound
#print axioms JointRepair517.row_budget
