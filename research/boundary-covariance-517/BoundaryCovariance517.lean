import Mathlib

/-! Finite arithmetic cores for the written boundary covariance obstruction.
The analytic covariance limit and nested entire construction are separate. -/
namespace BoundaryCovariance517

theorem span_of_steps (n : ℕ → ℕ) (d : ℕ)
    (h : ∀ i, n i + (d + 1) ≤ n (i + 1)) (j : ℕ) :
    n 0 + j * (d + 1) ≤ n j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.succ_mul]
    have hj := h j
    omega

theorem positive_fraction_count (d m q n : ℕ) (hm : 1 < m)
    (hn : m * d + (m - 1) ≤ n) (hf : n ≤ q * d) :
    m < q := by
  by_contra! h
  have hmul : q * d ≤ m * d := Nat.mul_le_mul_right d h
  omega

theorem kernel_collision (u : ℝ) (L : ℕ) (hu : u ≠ 1) :
    (1 - u) * (u ^ L / (1 - u)) = u ^ L := by
  have h : 1 - u ≠ 0 := sub_ne_zero.mpr (Ne.symm hu)
  field_simp

end BoundaryCovariance517

#print axioms BoundaryCovariance517.span_of_steps
#print axioms BoundaryCovariance517.positive_fraction_count
#print axioms BoundaryCovariance517.kernel_collision
