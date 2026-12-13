import Mathlib

open scoped BigOperators

namespace SharedCancellation517

theorem interior_shift (N d n i : ℕ) (hi : i ≤ d)
    (hlo : N + d ≤ n) (hhi : n ≤ 2 * N) :
    N ≤ n - i ∧ n - i ≤ 2 * N := by
  omega

theorem interior_convolution (u h : ℕ → ℂ) (N d n : ℕ)
    (hlo : N + d ≤ n) (hhi : n ≤ 2 * N) :
    (∑ i ∈ Finset.range (d + 1),
      u i * (if N ≤ n - i ∧ n - i ≤ 2 * N then h (n - i) else 0)) =
    ∑ i ∈ Finset.range (d + 1), u i * h (n - i) := by
  apply Finset.sum_congr rfl
  intro i hi
  have hi' : i < d + 1 := Finset.mem_range.mp hi
  have hc := interior_shift N d n i (by omega) hlo hhi
  rw [if_pos hc]

end SharedCancellation517

#print axioms SharedCancellation517.interior_shift
#print axioms SharedCancellation517.interior_convolution
