import Mathlib

/-! Finite scalar cores for the inverse covariance matching certificate. -/
namespace CovarianceMatching517

theorem distance_identity (x y a b : ℝ) :
    (1 - (x*a+y*b))^2 + (y*a-x*b)^2 =
      (x-a)^2 + (y-b)^2 + (1-(x^2+y^2))*(1-(a^2+b^2)) := by
  ring

theorem disk_distance_le (x y a b : ℝ)
    (hx : x^2+y^2 ≤ 1) (ha : a^2+b^2 ≤ 1) :
    (x-a)^2 + (y-b)^2 ≤ (1-(x*a+y*b))^2 + (y*a-x*b)^2 := by
  rw [distance_identity]
  have h : 0 ≤ (1-(x^2+y^2))*(1-(a^2+b^2)) :=
    mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr ha)
  linarith

theorem matching_budget (pressure far weight row col count : ℝ)
    (hcross : pressure ≤ weight + far)
    (hcover : weight ≤ count * (row + col)) :
    pressure - far ≤ count * (row + col) := by
  linarith

end CovarianceMatching517

#print axioms CovarianceMatching517.distance_identity
#print axioms CovarianceMatching517.disk_distance_le
#print axioms CovarianceMatching517.matching_budget
