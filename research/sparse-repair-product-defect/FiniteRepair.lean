module
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

@[expose] public section

namespace Erdos517.SparseRepair

/-- Averaging a pair increases its product at fixed sum. -/
theorem pair_product (x y : ℝ) :
    x*y ≤ ((x+y)/2)*((x+y)/2) := by
  nlinarith [sq_nonneg (x-y)]

/-- The two-entry smoothing step for an elementary symmetric sum,
with all other entries fixed. -/
theorem pair_smoothing (x y c d e : ℝ) (hc : 0 ≤ c) :
    c*(x*y)+d*(x+y)+e ≤ c*(((x+y)/2)*((x+y)/2))+d*(x+y)+e := by
  have h := mul_le_mul_of_nonneg_left (pair_product x y) hc
  linarith

/-- If the repaired product approximates the reference polynomial
at an exact root of the original product, it has a nonzero defect. -/
theorem root_defect (w p : ℂ) (h : ‖w-p‖ < ‖p‖/2) :
    ‖p‖/2 < ‖w‖ := by
  have ht : ‖p‖ ≤ ‖w‖ + ‖w-p‖ := by
    calc
      ‖p‖ = ‖w-(w-p)‖ := by rw [show w-(w-p)=p by ring]
      _ ≤ ‖w‖ + ‖w-p‖ := norm_sub_le _ _
  linarith

/-- The top logarithmic-derivative coefficient cancels exactly
under the single repair of size 1/q. -/
theorem single_repair_cancel (n q : ℚ) (hq : q ≠ 0) :
    -n+(q*n)*(1/q)=0 := by
  field_simp [hq] <;> ring

/-- A half-size perturbation of the repair gives the exact residual. -/
theorem single_repair_perturb (n q : ℚ) (hq : q ≠ 0) :
    -n+(q*n)*(3/(2*q))=n/2 := by
  field_simp [hq] <;> ring

#print axioms pair_product
#print axioms pair_smoothing
#print axioms root_defect
#print axioms single_repair_cancel
#print axioms single_repair_perturb

end Erdos517.SparseRepair
