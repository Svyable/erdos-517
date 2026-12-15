module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace Erdos517

def rot (a u z : ℂ) : ℂ := u * z + (1 - u) * a

theorem rotation_commutator_difference (a b u v z : ℂ) :
    rot a u (rot b v z) =
      rot b v (rot a u z) + (1 - u) * (1 - v) * (a - b) := by
  unfold rot
  ring

theorem period_from_distinct_rotations {g : ℂ → ℂ} {a b u v : ℂ}
    (hu : u ≠ 0) (hv : v ≠ 0)
    (hA : ∀ z, g (rot a u z) = g z) (hB : ∀ z, g (rot b v z) = g z) :
    Function.Periodic g ((1 - u) * (1 - v) * (a - b)) := by
  intro z
  let w := (z - v * ((1 - u) * a) - (1 - v) * b) / (v * u)
  have hw : rot b v (rot a u w) = z := by
    unfold rot w
    field_simp
    ring
  calc
    g (z + (1 - u) * (1 - v) * (a - b)) = g (rot a u (rot b v w)) := by
      rw [rotation_commutator_difference, hw]
    _ = g w := by rw [hA, hB]
    _ = g z := by rw [← hw, hB, hA]

theorem rotated_period {g : ℂ → ℂ} {a u t : ℂ} (hu : u ≠ 0)
    (hr : ∀ z, g (rot a u z) = g z) (ht : Function.Periodic g t) :
    Function.Periodic g (u * t) := by
  intro z
  let w := (z - (1 - u) * a) / u
  have hw : rot a u w = z := by
    unfold rot w
    field_simp
    ring
  have hwt : rot a u (w + t) = z + u * t := by
    rw [← hw]
    unfold rot
    ring
  rw [← hwt, hr, ht, ← hw, hr]

open Polynomial in
theorem constant_polynomial_of_nonzero_period (P : ℂ[X]) {t : ℂ}
    (ht : t ≠ 0) (hper : Function.Periodic P.eval t) :
    P = C (P.eval 0) := by
  have hinj : Function.Injective (fun n : ℕ => (n : ℂ) * t) := by
    intro m n h
    exact Nat.cast_injective (mul_right_cancel₀ ht h)
  have hz (n : ℕ) : P.eval ((n : ℂ) * t) = P.eval 0 := by
    induction n with
    | zero => simp
    | succ n =>
      rw [Nat.cast_succ, add_mul, one_mul]
      exact (hper ((n : ℂ) * t)).trans ‹P.eval ((n : ℂ) * t) = P.eval 0›
  have hsub : P - C (P.eval 0) = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply Set.Infinite.mono _ (Set.infinite_range_of_injective hinj)
    rintro _ ⟨n, rfl⟩
    simpa [Polynomial.IsRoot] using sub_eq_zero.mpr (hz n)
  exact sub_eq_zero.mp hsub

open Polynomial in
theorem constant_polynomial_of_two_parities (P : ℂ[X]) {a b s r : ℂ}
    (hab : a ≠ b) (hs : s * s = 1) (hr : r * r = 1)
    (hA : ∀ z, P.eval (2*a-z) = s * P.eval z)
    (hB : ∀ z, P.eval (2*b-z) = r * P.eval z) :
    P = C (P.eval 0) := by
  have h₁ (z : ℂ) : P.eval (z + 2 * (a - b)) = (s*r) * P.eval z := calc
    P.eval (z + 2*(a-b)) = P.eval (2*a-(2*b-z)) := by ring_nf
    _ = (s*r) * P.eval z := by rw [hA, hB]; ring
  have h₀ : 4 * (a-b) ≠ 0 := mul_ne_zero (by norm_num) (sub_ne_zero.mpr hab)
  apply constant_polynomial_of_nonzero_period P h₀
  intro z
  change P.eval (z + 4 * (a-b)) = P.eval z
  rw [show z + 4*(a-b) = (z + 2*(a-b))+2*(a-b) by ring, h₁, h₁]
  rw [← mul_assoc, show (s*r)*(s*r) = (s*s)*(r*r) by ring, hs, hr, one_mul, one_mul]

end Erdos517

#print axioms Erdos517.period_from_distinct_rotations
#print axioms Erdos517.rotated_period
#print axioms Erdos517.constant_polynomial_of_two_parities
