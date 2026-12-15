import Mathlib

namespace RadialPhaseRolleJensen517

/-- Increasing a positive distance from the tagged degree decreases its Euler weight. -/
theorem gap_factor_le (j a b : ℝ) (hj : 0 ≤ j) (ha : 0 < a) (hab : a ≤ b) :
    1 + j / b ≤ 1 + j / a := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have h : j / b ≤ j / a :=
    (div_le_div_iff₀ hb ha).2 (mul_le_mul_of_nonneg_left hab hj)
  linarith

/-- Root-depth charge bounds a count at an inner radius. -/
theorem inner_count_charge (a n J : ℝ) (ha : 0 < a)
    (h : n * a ≤ J) : n ≤ J / a :=
  (le_div_iff₀ ha).2 h

/-- The explicit phase budget can be inverted as an actual support-count floor. -/
theorem phase_count_floor (v k b : ℝ) (hb : 0 ≤ b)
    (h : v ≤ k + (k + 1) * b) : (v - b) / (1 + b) ≤ k := by
  apply (div_le_iff₀ (by linarith : 0 < 1 + b)).2
  nlinarith only [h]

/-- A deeper interval inherits an unweighted budget from a weighted phase charge. -/
theorem weighted_inner_charge (a v Q : ℝ) (ha : 0 < a)
    (h : a * v ≤ Q) : v ≤ Q / a := by
  apply (le_div_iff₀ ha).2
  simpa only [mul_comm] using h

end RadialPhaseRolleJensen517

#print axioms RadialPhaseRolleJensen517.gap_factor_le
#print axioms RadialPhaseRolleJensen517.inner_count_charge
#print axioms RadialPhaseRolleJensen517.phase_count_floor
#print axioms RadialPhaseRolleJensen517.weighted_inner_charge
