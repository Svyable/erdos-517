import Mathlib

/-! Finite algebraic cores of the root-sample transport argument.
The analytic Poisson frame, section roots and infinite tail transport are separate written steps. -/

namespace RootSample517

def dot : List (ℝ × ℝ) → ℝ
  | [] => 0
  | p :: ps => p.1 * p.2 + dot ps

def leftEnergy : List (ℝ × ℝ) → ℝ
  | [] => 0
  | p :: ps => p.1 ^ 2 + leftEnergy ps

def rightEnergy : List (ℝ × ℝ) → ℝ
  | [] => 0
  | p :: ps => p.2 ^ 2 + rightEnergy ps

theorem cross_bound (x y : ℝ) (ps : List (ℝ × ℝ)) :
    2 * x * y * dot ps ≤ x ^ 2 * rightEnergy ps + y ^ 2 * leftEnergy ps := by
  induction ps with
  | nil => simp [dot, leftEnergy, rightEnergy]
  | cons p ps ih =>
    simp only [dot, leftEnergy, rightEnergy]
    nlinarith only [ih, sq_nonneg (x * p.2 - y * p.1)]

theorem finite_block_cs (ps : List (ℝ × ℝ)) :
    (dot ps) ^ 2 ≤ leftEnergy ps * rightEnergy ps := by
  induction ps with
  | nil => simp [dot, leftEnergy, rightEnergy]
  | cons p ps ih =>
    simp only [dot, leftEnergy, rightEnergy]
    nlinarith only [ih, cross_bound p.1 p.2 ps]

def geom (u : ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => geom u n + u ^ n

theorem geometric_budget (u : ℝ) (n : ℕ) :
    (1 - u) * geom u n = 1 - u ^ n := by
  induction n with
  | zero => simp [geom]
  | succ n ih =>
    calc
      (1 - u) * geom u (n + 1) =
          (1 - u) * geom u n + (1 - u) * u ^ n := by
        rw [geom]
        ring
      _ = 1 - u ^ (n + 1) := by
        rw [ih, pow_succ]
        ring

theorem energy_required {b e x : ℝ} (hb : 0 ≤ b) (he : 0 ≤ e) (hx : 0 ≤ x)
    (h : x ≤ Real.sqrt (b * e)) : x ^ 2 ≤ b * e := by
  have hs := Real.sq_sqrt (mul_nonneg hb he)
  have h₁ : 0 ≤ Real.sqrt (b * e) - x := sub_nonneg.mpr h
  have h₂ : 0 ≤ Real.sqrt (b * e) + x := add_nonneg (Real.sqrt_nonneg _) hx
  nlinarith only [hs, mul_nonneg h₁ h₂]

end RootSample517

#print axioms RootSample517.cross_bound
#print axioms RootSample517.finite_block_cs
#print axioms RootSample517.geometric_budget
#print axioms RootSample517.energy_required
