import Mathlib

namespace ResidueWronskian517

/-- A sequence that at least doubles at every step grows geometrically. -/
theorem doubled_growth (u : ℕ → ℝ) (h : ∀ k, 2 * u k ≤ u (k + 1)) (k : ℕ) :
    2 ^ k * u 0 ≤ u k := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      2 ^ (k + 1) * u 0 = 2 * (2 ^ k * u 0) := by rw [pow_succ]; ring
      _ ≤ 2 * u k := by linarith
      _ ≤ u (k + 1) := h k

/-- The reciprocal increment of a doubled positive quantity shrinks. -/
theorem reciprocal_step (a b : ℝ) (ha : 0 < a) (h : 2 * a ≤ b) :
    1 / b ≤ 1 / (2 * a) := by
  have hpos : 0 < 2 * a := by positivity
  exact one_div_le_one_div_of_le hpos h

end ResidueWronskian517

#print axioms ResidueWronskian517.doubled_growth
#print axioms ResidueWronskian517.reciprocal_step
