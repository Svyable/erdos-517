import Mathlib

namespace CircularShift517

theorem unit_power_chord_linear (z : ℂ) (hz : ‖z‖ = 1) (n : ℕ) :
    ‖z ^ n - 1‖ ≤ (n : ℝ) * ‖z - 1‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have heq : z ^ (n + 1) - 1 = (z ^ n - 1) * z + (z - 1) := by
      rw [pow_succ]
      ring
    rw [heq, Nat.cast_succ]
    calc
      ‖(z ^ n - 1) * z + (z - 1)‖ ≤ ‖(z ^ n - 1) * z‖ + ‖z - 1‖ :=
        norm_add_le _ _
      _ = ‖z ^ n - 1‖ + ‖z - 1‖ := by rw [norm_mul, hz, mul_one]
      _ ≤ ((n : ℝ) + 1) * ‖z - 1‖ := by linarith

theorem unit_power_chord_cap (z : ℂ) (hz : ‖z‖ = 1) (n : ℕ) :
    ‖z ^ n - 1‖ ≤ min 2 ((n : ℝ) * ‖z - 1‖) := by
  apply le_min
  · calc
      ‖z ^ n - 1‖ ≤ ‖z ^ n‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by
        rw [norm_pow, hz, one_pow, norm_one]
        norm_num
  · exact unit_power_chord_linear z hz n

end CircularShift517

#print axioms CircularShift517.unit_power_chord_linear
#print axioms CircularShift517.unit_power_chord_cap
