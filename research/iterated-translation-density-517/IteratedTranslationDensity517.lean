import Mathlib

namespace IteratedTranslationDensity517

/-- Normalized small- and large-Laplace-piece charges add to at most 52. -/
theorem cutoff_charge (e s : ℝ) (he : 0 ≤ e) (he1 : e ≤ 1) (hs : s ≤ 1) :
    24 * (1 + e) * s + 2 * (1 + e) ≤ 52 := by
  have hp : 0 ≤ 24 * (1 + e) := by linarith
  have hmul := mul_le_mul_of_nonneg_left hs hp
  linarith

/-- A local disk transport inequality can be iterated with the same defect. -/
theorem transport_iterate (M : ℕ → ℝ) (q : ℝ) (hq : 0 ≤ q)
    (h0 : M 0 = 1) (hstep : ∀ n, M n ≤ q * M (n + 1)) (m : ℕ) :
    1 ≤ q ^ m * M m := by
  induction m with
  | zero => simp [h0]
  | succ n ih =>
    calc
      1 ≤ q ^ n * M n := ih
      _ ≤ q ^ n * (q * M (n + 1)) :=
        mul_le_mul_of_nonneg_left (hstep n) (pow_nonneg hq n)
      _ = q ^ (n + 1) * M (n + 1) := by rw [pow_succ]; ring

/-- At the near-threshold disk radius, the squared transport distances add. -/
theorem curvature_scale (e eta sigma : ℝ) (hs0 : 0 ≤ sigma) (hs : sigma ≤ eta) :
    ((1 + e) * eta) ^ 2 + sigma ^ 2 ≤ ((1 + e) ^ 2 + 1) * eta ^ 2 := by
  have hp : 0 ≤ eta - sigma := sub_nonneg.mpr hs
  have hq : 0 ≤ eta + sigma := by linarith
  have h := mul_nonneg hp hq
  nlinarith only [h]

/-- Algebraic core of the harmonic squared-density bound. -/
theorem harmonic_square (H x : ℝ) (h : 1 - x ^ 4 ≤ 4 * H * x ^ 2) :
    1 + 4 * H ^ 2 ≤ (x ^ 2 + 2 * H) ^ 2 := by
  nlinarith only [h]

end IteratedTranslationDensity517

#print axioms IteratedTranslationDensity517.cutoff_charge
#print axioms IteratedTranslationDensity517.transport_iterate
#print axioms IteratedTranslationDensity517.curvature_scale
#print axioms IteratedTranslationDensity517.harmonic_square
