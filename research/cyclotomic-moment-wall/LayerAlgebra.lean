import Mathlib

namespace Erdos517.CyclotomicMomentWall

/-- The two radial layers can independently fit the two scaled real
coordinates. Apply once to real and once to imaginary coordinates. -/
theorem solve_pair (a b u v : ℝ) (h : b - a ≠ 0) :
    ∃ x y : ℝ, x + a * y = u ∧ x + b * y = v := by
  let y := (v - u) / (b - a)
  have hy : (b - a) * y = v - u := by
    dsimp [y]
    field_simp [h] <;> ring
  refine ⟨u - a * y, y, ?_, ?_⟩
  · ring
  · calc
      u - a * y + b * y = u + (b - a) * y := by ring
      _ = v := by rw [hy]; ring

/-- Two unit vectors can have a prescribed nonzero midpoint in the
closed disk. The square root is used only after proving nonnegativity. -/
theorem two_unit_vectors (x y : ℝ) (hp : 0 < x ^ 2 + y ^ 2)
    (h : x ^ 2 + y ^ 2 ≤ 1) :
    ∃ u v a b : ℝ, u + a = 2 * x ∧ v + b = 2 * y ∧
      u ^ 2 + v ^ 2 = 1 ∧ a ^ 2 + b ^ 2 = 1 := by
  let t := Real.sqrt ((1 - (x ^ 2 + y ^ 2)) / (x ^ 2 + y ^ 2))
  have ht : t ^ 2 = (1 - (x ^ 2 + y ^ 2)) / (x ^ 2 + y ^ 2) :=
    Real.sq_sqrt (div_nonneg (sub_nonneg.mpr h) hp.le)
  have hunit : (1 + t ^ 2) * (x ^ 2 + y ^ 2) = 1 := by
    rw [ht]
    field_simp [ne_of_gt hp] <;> ring
  refine ⟨x - t * y, y + t * x, x + t * y, y - t * x, ?_, ?_, ?_, ?_⟩
  · ring
  · ring
  · calc
      (x - t * y) ^ 2 + (y + t * x) ^ 2 =
          (1 + t ^ 2) * (x ^ 2 + y ^ 2) := by ring
      _ = 1 := hunit
  · calc
      (x + t * y) ^ 2 + (y - t * x) ^ 2 =
          (1 + t ^ 2) * (x ^ 2 + y ^ 2) := by ring
      _ = 1 := hunit

theorem zero_midpoint :
    ∃ u v a b : ℝ, u + a = 0 ∧ v + b = 0 ∧
      u ^ 2 + v ^ 2 = 1 ∧ a ^ 2 + b ^ 2 = 1 := by
  exact ⟨1, 0, -1, 0, by norm_num, by norm_num, by norm_num, by norm_num⟩

#print axioms solve_pair
#print axioms two_unit_vectors
#print axioms zero_midpoint

end Erdos517.CyclotomicMomentWall
