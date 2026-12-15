import Mathlib

namespace TwoFrequencyTransport517

theorem chord_transport (x y z : ℂ) (hy : ‖y‖ = 1) (h : z * y = x) :
    ‖z - 1‖ ≤ ‖x - 1‖ + ‖y - 1‖ := by
  have hxy : (z - 1) * y = (x - 1) + (1 - y) := by
    calc
      (z - 1) * y = z * y - y := by ring
      _ = (x - 1) + (1 - y) := by rw [h]; ring
  have hn : (1 - y : ℂ) = -(y - 1) := by ring
  calc
    ‖z - 1‖ = ‖(z - 1) * y‖ := by rw [norm_mul, hy, mul_one]
    _ = ‖(x - 1) + (1 - y)‖ := by rw [hxy]
    _ ≤ ‖x - 1‖ + ‖1 - y‖ := norm_add_le _ _
    _ = ‖x - 1‖ + ‖y - 1‖ := by rw [hn, norm_neg]

theorem squared_chord_envelope (a b : ℝ) :
    (a + b)^2 ≤ 2 * (a^2 + b^2) := by
  nlinarith [sq_nonneg (a - b)]

end TwoFrequencyTransport517

#print axioms TwoFrequencyTransport517.chord_transport
#print axioms TwoFrequencyTransport517.squared_chord_envelope
