import Mathlib

/-! Scalar cores for the written clipped Jensen inequality.
The analytic transport, capacity recursion, and full Erdős 517 are not formalized here. -/
namespace ClippedRank517

theorem split_bound {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) :
    min ((a + b) * c / a) ((a + b) * d / b) ≤ c + d := by
  by_contra! h
  have hL := (lt_div_iff₀ ha).mp (lt_of_lt_of_le h (min_le_left _ _))
  have hR := (lt_div_iff₀ hb).mp (lt_of_lt_of_le h (min_le_right _ _))
  have hs := add_lt_add hL hR
  nlinarith

theorem variance_inversion {v l x : ℝ} (hv : 0 ≤ v) (hl : 0 ≤ l) (hx : 0 ≤ x)
    (h : x ≤ (Real.sqrt (v + l ^ 2) - l) / 2) :
    4 * x * (l + x) ≤ v := by
  have hs : 0 ≤ v + l ^ 2 := by positivity
  have hsq := Real.sq_sqrt hs
  have hle : 2 * x + l ≤ Real.sqrt (v + l ^ 2) := by linarith
  have hn : 0 ≤ 2 * x + l := by positivity
  have h₁ : 0 ≤ Real.sqrt (v + l ^ 2) - (2 * x + l) := sub_nonneg.mpr hle
  have h₂ : 0 ≤ Real.sqrt (v + l ^ 2) + (2 * x + l) :=
    add_nonneg (Real.sqrt_nonneg _) hn
  have hp := mul_nonneg h₁ h₂
  nlinarith only [hsq, hp]

end ClippedRank517

#print axioms ClippedRank517.split_bound
#print axioms ClippedRank517.variance_inversion
