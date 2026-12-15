import Mathlib

namespace FiniteShift517

theorem power_gap (x : ℝ) (hx : 1 ≤ x) (n : ℕ) :
    1 + (n : ℝ) * (x - 1) ≤ x ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hnon : 0 ≤ (n : ℝ) * (x - 1) :=
      mul_nonneg (by positivity) (sub_nonneg.mpr hx)
    have hn : 1 ≤ x ^ n := by linarith
    have ht : x - 1 ≤ x ^ n * (x - 1) := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hn (sub_nonneg.mpr hx)
    rw [Nat.cast_succ, pow_succ]
    calc
      1 + ((n : ℝ) + 1) * (x - 1) =
          (1 + (n : ℝ) * (x - 1)) + (x - 1) := by ring
      _ ≤ x ^ n + x ^ n * (x - 1) := add_le_add ih ht
      _ = x ^ n * x := by ring

theorem shifted_gap (x : ℝ) (hx : 1 ≤ x) (i d : ℕ) :
    (d : ℝ) * (x - 1) * x ^ i ≤ x ^ (i + d) - x ^ i := by
  have hi : 1 ≤ x ^ i := by
    have h := power_gap x hx i
    have hn : 0 ≤ (i : ℝ) * (x - 1) :=
      mul_nonneg (by positivity) (sub_nonneg.mpr hx)
    linarith
  have hd : (d : ℝ) * (x - 1) ≤ x ^ d - 1 := by
    have h := power_gap x hx d
    linarith
  calc
    (d : ℝ) * (x - 1) * x ^ i ≤ (x ^ d - 1) * x ^ i :=
      mul_le_mul_of_nonneg_right hd (by linarith)
    _ = x ^ (i + d) - x ^ i := by rw [pow_add]; ring

end FiniteShift517

#print axioms FiniteShift517.power_gap
#print axioms FiniteShift517.shifted_gap
