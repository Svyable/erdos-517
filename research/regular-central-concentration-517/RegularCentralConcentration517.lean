import Mathlib

namespace RegularCentralConcentration517

/-- Exact square sum for the unnormalized triangular coefficients. -/
theorem square_sum (n : ℕ) :
    6 * (∑ i ∈ Finset.range n, ((i : ℝ) + 1)^2) =
      (n : ℝ) * ((n : ℝ) + 1) * (2 * (n : ℝ) + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    push_cast
    calc
      6 * ((∑ i ∈ Finset.range n, ((i : ℝ) + 1)^2) + ((n : ℝ) + 1)^2) =
          6 * (∑ i ∈ Finset.range n, ((i : ℝ) + 1)^2) + 6 * ((n : ℝ) + 1)^2 := by ring
      _ = ((n : ℝ) + 1) * ((n : ℝ) + 1 + 1) * (2 * ((n : ℝ) + 1) + 1) := by
        rw [ih]
        ring

/-- A bounded envelope error is paid only at the two ends of a secant. -/
theorem secant_error (f₀ f₁ L₀ L₁ a b E : ℝ)
    (h₀ : L₀ - E ≤ f₀) (h₁ : f₀ ≤ L₀)
    (h₂ : L₁ - E ≤ f₁) (h₃ : f₁ ≤ L₁)
    (hl : a ≤ L₁ - L₀) (hu : L₁ - L₀ ≤ b) :
    a - E ≤ f₁ - f₀ ∧ f₁ - f₀ ≤ b + E := by
  constructor <;> linarith

/-- Two-sided calibration at successive radii ensures the regular doubling test. -/
theorem calibrated_doubling (A d e : ℝ)
    (h₁ : A / 3 ≤ d) (h₂ : e ≤ 2 * A / 3) :
    e ≤ 2 * d := by
  linarith

end RegularCentralConcentration517

#print axioms RegularCentralConcentration517.square_sum
#print axioms RegularCentralConcentration517.secant_error
#print axioms RegularCentralConcentration517.calibrated_doubling
