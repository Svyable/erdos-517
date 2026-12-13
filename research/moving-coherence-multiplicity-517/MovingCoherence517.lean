import Mathlib

namespace MovingCoherence517

/-- Normalizing a real autocorrelation by its perturbed energy. -/
theorem normalized_error (E M c C b : ℝ)
    (hE : 0 < E) (hM : 0 < M) (hc : 0 ≤ c)
    (hC : |C - c| ≤ b * c) (hEM : |E - M| ≤ b * M) :
    |C / E - c / M| ≤ 2 * b * c / E := by
  obtain ⟨hCl, hCu⟩ := abs_le.mp hC
  obtain ⟨hEl, hEu⟩ := abs_le.mp hEM
  have l₁ := mul_le_mul_of_nonneg_left hCl hM.le
  have u₁ := mul_le_mul_of_nonneg_left hCu hM.le
  have l₂ := mul_le_mul_of_nonneg_left hEl hc
  have u₂ := mul_le_mul_of_nonneg_left hEu hc
  have hn : |C * M - c * E| ≤ 2 * b * c * M := by
    apply abs_le.mpr
    constructor
    · nlinarith only [l₁, u₂]
    · nlinarith only [u₁, l₂]
  have heq : C / E - c / M = (C * M - c * E) / (E * M) := by
    field_simp <;> ring
  rw [heq, abs_div, abs_of_pos (mul_pos hE hM)]
  apply (div_le_iff₀ (mul_pos hE hM)).2
  calc
    |C * M - c * E| ≤ 2 * b * c * M := hn
    _ = (2 * b * c / E) * (E * M) := by field_simp

end MovingCoherence517

#print axioms MovingCoherence517.normalized_error
