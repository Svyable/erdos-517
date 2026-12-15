import Mathlib

namespace SupportAdaptiveArc517

/-- Scalar reverse triangle step for the retained arc and the entire tail. -/
theorem retained_norm_floor (p q m : ℝ) (hsmall : 2 * q ≤ p)
    (htriangle : p - q ≤ m) : p / 2 ≤ m := by
  linarith only [hsmall, htriangle]

/-- The upper and lower entropy budgets cannot coexist under the small-movement hypotheses. -/
theorem entropy_budget_conflict (X A J W R C : ℝ) (hX : 0 < X)
    (hJ : J ≤ X / 32) (hW : W ≤ X / 64)
    (hR : R ≤ X / 64) (hC : C ≤ X / 64)
    (hLower : X / 4 - 2 * J - W ≤ A)
    (hUpper : A ≤ C + 2 * R) : False := by
  linarith only [hX, hJ, hW, hR, hC, hLower, hUpper]

/-- A degree subinterval of width N/128 cannot pay the forced movement. -/
theorem occupation_conflict (N d lo hi : ℝ) (hN : 0 < N)
    (hd : N ≤ d) (hband : hi - lo ≤ N / 128)
    (hmovement : d / 64 < hi - lo) : False := by
  linarith only [hN, hd, hband, hmovement]

end SupportAdaptiveArc517

#print axioms SupportAdaptiveArc517.retained_norm_floor
#print axioms SupportAdaptiveArc517.entropy_budget_conflict
#print axioms SupportAdaptiveArc517.occupation_conflict
