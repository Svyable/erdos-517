import Mathlib

/-! Arithmetic identities for joint analytic interpolation and repair certificates.
The analytic interpolation and energy duality are proved separately in writing. -/
namespace JointInterpolation517

theorem disk_defect (a b x y : ℝ) :
    (1 + a*x + b*y)^2 + (a*y - b*x)^2 -
      ((a+x)^2 + (b+y)^2) =
    (1-(a^2+b^2)) * (1-(x^2+y^2)) := by
  ring

theorem projection_energy (a b c d L : ℝ) (hL : 0 ≤ L)
    (ha : L ≤ a) (hc : L ≤ c) :
    4*L^2 ≤ (a+c)^2+(b+d)^2 := by
  have h : 0 ≤ (a+c-2*L)*(a+c+2*L) :=
    mul_nonneg (by linarith) (by linarith)
  nlinarith [sq_nonneg (b+d)]

theorem finite_mask_margin :
    (4 * (12000 : ℚ)) / 16711680 < 1 / 81 := by
  norm_num

end JointInterpolation517

#print axioms JointInterpolation517.disk_defect
#print axioms JointInterpolation517.projection_energy
#print axioms JointInterpolation517.finite_mask_margin
