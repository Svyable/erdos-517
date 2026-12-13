import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-! Scalar cores only: no analytic transport or infinite-extension certificate. -/
namespace NormalizedTransport517

theorem step_numerator (i x : ℝ) :
    (1 - i * x) * (1 - x) - (1 - (i + 1) * x) = i * x ^ 2 := by
  ring

theorem product_deficit (a b : ℝ) (ha : a ≤ 1) (hb : b ≤ 1) :
    1 - a * b ≤ (1 - a) + (1 - b) := by
  nlinarith [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)]

theorem first_jet (x : ℝ) (hx : x ≠ 1) :
    (1 - x) / (1 - x) = 1 := by
  exact div_self (sub_ne_zero.mpr (Ne.symm hx))

#print axioms step_numerator
#print axioms product_deficit
#print axioms first_jet
end NormalizedTransport517
