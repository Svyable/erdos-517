import Mathlib

/-! Finite scalar and tangent cores for partitioned pressure transport. -/
namespace PartitionedPressure517

theorem variance_decomposition (p a b vi vo : ℝ) :
    p * (vi + (a - (p*a+(1-p)*b))^2) +
      (1-p) * (vo + (b - (p*a+(1-p)*b))^2) =
      p*vi+(1-p)*vo+p*(1-p)*(a-b)^2 := by
  ring

theorem trimmed_variance_bound (p a b vi vo : ℝ) (hp : 0 ≤ p)
    (hq : p ≤ 1) (hvi : 0 ≤ vi) (hvo : 0 ≤ vo) :
    p * ((p*a+(1-p)*b)-a)^2 ≤
      (1-p)*(p*vi+(1-p)*vo+p*(1-p)*(a-b)^2) := by
  have h : 0 ≤ 1-p := sub_nonneg.mpr hq
  have h1 : 0 ≤ p*vi := mul_nonneg hp hvi
  have h2 : 0 ≤ (1-p)*vo := mul_nonneg h hvo
  calc
    p * ((p*a+(1-p)*b)-a)^2 = (1-p)*(p*(1-p)*(a-b)^2) := by ring
    _ ≤ (1-p)*(p*vi+(1-p)*vo+p*(1-p)*(a-b)^2) :=
      mul_le_mul_of_nonneg_left (by linarith) h

theorem weighted_tangent {ι : Type*} (s : Finset ι) (p x l : ι → ℝ)
    (hp : ∀ i ∈ s, 0 ≤ p i)
    (ht : ∀ i ∈ s, l i ≤ x i - 1)
    (hn : ∑ i ∈ s, p i = 1)
    (hx : ∑ i ∈ s, p i * x i = 1) :
    ∑ i ∈ s, p i * l i ≤ 0 := by
  calc
    ∑ i ∈ s, p i * l i ≤ ∑ i ∈ s, p i * (x i - 1) :=
      Finset.sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left (ht i hi) (hp i hi))
    _ = 0 := by simp only [mul_sub, mul_one, Finset.sum_sub_distrib, hx, hn, sub_self]

end PartitionedPressure517

#print axioms PartitionedPressure517.variance_decomposition
#print axioms PartitionedPressure517.trimmed_variance_bound
#print axioms PartitionedPressure517.weighted_tangent
