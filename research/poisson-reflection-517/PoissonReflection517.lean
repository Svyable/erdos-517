import Mathlib

/-! Algebraic cross-multiplication cores of the Poisson reflection bound.
The analytic transport and infinite-limit steps are not formalized here. -/
namespace PoissonReflection517

theorem poissonRatioCross (r s c : ℝ) (hr : 0 ≤ r) (hrs : r ≤ s)
    (hs : s ≤ 1) (hc : c ≤ 1) :
    (1 + r^2 - 2*r*c)*(1-s)^2 ≤ (1 + s^2 - 2*s*c)*(1-r)^2 := by
  have hs0 : 0 ≤ s := hr.trans hrs
  have hm : r*s ≤ 1 := calc
    r*s ≤ 1*s := mul_le_mul_of_nonneg_right (hrs.trans hs) hs0
    _ ≤ 1 := by simpa using hs
  have h : 0 ≤ 2*(1-c)*(s-r)*(1-r*s) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hc))
      (sub_nonneg.mpr hrs)) (sub_nonneg.mpr hm)
  calc
    _ ≤ (1+r^2-2*r*c)*(1-s)^2 + 2*(1-c)*(s-r)*(1-r*s) :=
      le_add_of_nonneg_right h
    _ = _ := by ring

theorem scaleRatioCross (r s b : ℝ) (hr : 0 ≤ r) (hrs : r ≤ s)
    (hb : 1 ≤ b) :
    (1+b*r)*(1-r)*((1-b*s)*(1+s)) ≤
      (1+b*s)*(1-s)*((1-b*r)*(1+r)) := by
  have hs0 : 0 ≤ s := hr.trans hrs
  have hb0 : 0 ≤ b := (by norm_num : (0 : ℝ) ≤ 1).trans hb
  have hpos : 0 ≤ 1+b*s*r :=
    add_nonneg zero_le_one (mul_nonneg (mul_nonneg hb0 hs0) hr)
  have h : 0 ≤ 2*(s-r)*(b-1)*(1+b*s*r) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hrs))
      (sub_nonneg.mpr hb)) hpos
  calc
    _ ≤ (1+b*r)*(1-r)*((1-b*s)*(1+s)) + 2*(s-r)*(b-1)*(1+b*s*r) :=
      le_add_of_nonneg_right h
    _ = _ := by ring

end PoissonReflection517
#print axioms PoissonReflection517.poissonRatioCross
#print axioms PoissonReflection517.scaleRatioCross
