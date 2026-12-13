import Mathlib

open scoped BigOperators

namespace LogSelfCoherence517

theorem low_mode_transport (u h : ℕ → ℂ) (N d n : ℕ)
    (hlo : N + d ≤ n) (hhi : n ≤ 2 * N) :
    (∑ i ∈ Finset.range (n + 1),
      u i * (if N ≤ n - i ∧ n - i ≤ 2 * N then 0 else h (n - i))) =
    ∑ i ∈ Finset.range (n + 1),
      (if d < i ∧ n - i < N then u i * h (n - i) else 0) := by
  apply Finset.sum_congr rfl
  intro i _
  by_cases hh : n - i < N
  · have hdi : d < i := by omega
    have hnot : ¬ (N ≤ n - i ∧ n - i ≤ 2 * N) := by omega
    simp [hnot, hdi, hh]
  · have hband : N ≤ n - i ∧ n - i ≤ 2 * N := by omega
    simp [hband, hh]

theorem disjoint_square_budget (x y A B : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hA : x ≤ A) (hB : y ≤ B) :
    x ^ 2 + y ^ 2 ≤ A ^ 2 + B ^ 2 := by
  have h₁ := mul_nonneg (sub_nonneg.mpr hA) (add_nonneg (hx.trans hA) hx)
  have h₂ := mul_nonneg (sub_nonneg.mpr hB) (add_nonneg (hy.trans hB) hy)
  nlinarith only [h₁, h₂]

end LogSelfCoherence517

#print axioms LogSelfCoherence517.low_mode_transport
#print axioms LogSelfCoherence517.disjoint_square_budget
