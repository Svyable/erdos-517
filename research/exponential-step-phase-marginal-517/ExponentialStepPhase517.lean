import Mathlib

/-! Finite algebra for exponential-step marginal completion. -/

namespace ExponentialStepPhase517

theorem residual_numerator (s : ℝ) :
    4 * s ^ 2 * (1 + s) ^ 3 - s ^ 2 * (s + 2) ^ 2 * (1 + 2 * s) =
      s ^ 4 * (2 * s + 3) := by
  ring

theorem complete_square (a b u : ℝ) :
    a - 4 * b * u + 2 * u ^ 2 =
      (a - 2 * b ^ 2) + 2 * (u - b) ^ 2 := by
  ring

theorem ratio_numerator (s : ℝ) (hs : 0 ≤ s) :
    4 * (2 * s + 3) ≤ 3 * (s + 2) ^ 2 * (1 + 2 * s) := by
  have h₁ : 2 * s + 3 ≤ 3 * (1 + 2 * s) := by linarith
  have h₂ : 4 ≤ (s + 2) ^ 2 := by nlinarith [sq_nonneg s]
  have h₃ : 0 ≤ 3 * (1 + 2 * s) := by linarith
  calc
    4 * (2 * s + 3) ≤ 4 * (3 * (1 + 2 * s)) :=
      mul_le_mul_of_nonneg_left h₁ (by norm_num)
    _ ≤ (s + 2) ^ 2 * (3 * (1 + 2 * s)) :=
      mul_le_mul_of_nonneg_right h₂ h₃
    _ = 3 * (s + 2) ^ 2 * (1 + 2 * s) := by ring

theorem moment_floor (V W T : ℝ) (hV : 0 < V) (hW : 0 ≤ W)
    (h : V ^ 2 ≤ (V + W) * T) :
    V ^ 2 / (V + W) ≤ T := by
  apply (div_le_iff₀ (by linarith : 0 < V + W)).2
  simpa [mul_comm] using h

end ExponentialStepPhase517

#print axioms ExponentialStepPhase517.residual_numerator
#print axioms ExponentialStepPhase517.complete_square
#print axioms ExponentialStepPhase517.ratio_numerator
#print axioms ExponentialStepPhase517.moment_floor
