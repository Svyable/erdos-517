import Mathlib.Algebra.Ring.Parity
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.Int.Defs

/-! # Residue lanes for repair values

A rotation by a root of unity is not a new independent evaluation coordinate
for a set of monomials lying in a single residue lane. This module only treats
values, not confluent jet ranks or the global Fabry implication. -/

namespace ResidueLane517

open scoped BigOperators

theorem rootPower_eq_mod {K : Type*} [CommMonoid K] {ζ : K} {q : ℕ}
    (hζ : ζ ^ q = 1) (j : ℕ) : ζ ^ j = ζ ^ (j % q) := by
  conv_lhs => rw [← Nat.mod_add_div j q]
  rw [pow_add, pow_mul, hζ, one_pow, mul_one]

def response {K : Type*} [CommSemiring K] (J : Finset ℕ) (c : ℕ → K) (z : K) : K :=
  ∑ j ∈ J, c j * z ^ j

theorem response_equivariant {K : Type*} [CommSemiring K] {ζ z : K}
    {q a : ℕ} (hζ : ζ ^ q = 1) (J : Finset ℕ) (c : ℕ → K)
    (hJ : ∀ j ∈ J, j % q = a) :
    response J c (ζ * z) = ζ ^ a * response J c z := by
  classical
  unfold response
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [mul_pow, rootPower_eq_mod hζ j, hJ j hj]
  ac_rfl

/-- Even columns cannot realize opposite responses at the two distinct roots of z²=1. -/
theorem even_lane_cannot_separate (J : Finset ℕ) (c : ℕ → ℤ)
    (hJ : ∀ j ∈ J, j % 2 = 0) :
    ¬ (response J c 1 = 1 ∧ response J c (-1) = -1) := by
  rintro ⟨hp, hn⟩
  have h := response_equivariant (K := ℤ) (ζ := -1) (z := 1)
    (q := 2) (a := 0) (by decide) J c hJ
  rw [mul_one, pow_zero, one_mul, hp, hn] at h
  omega

/-- Two assignment slots can be full while the requested evaluations are impossible. -/
theorem two_slots_but_no_separation :
    (∃ f : Fin 2 → ℕ, Function.Injective f ∧ ∀ i, f i ∈ ({2, 4} : Finset ℕ)) ∧
      ¬ ∃ c : ℕ → ℤ,
        response {2, 4} c 1 = 1 ∧ response {2, 4} c (-1) = -1 := by
  constructor
  · refine ⟨fun i => 2 + 2 * i.val, ?_, ?_⟩
    · intro i j h
      apply Fin.ext
      change 2 + 2 * i.val = 2 + 2 * j.val at h
      omega
    · intro i
      have hi : i.val = 0 ∨ i.val = 1 := by omega
      rcases hi with hi | hi <;> simp [hi]
  · rintro ⟨c, hc⟩
    apply even_lane_cannot_separate {2, 4} c _ hc
    intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl <;> decide

#print axioms two_slots_but_no_separation
#print axioms rootPower_eq_mod
#print axioms response_equivariant
#print axioms even_lane_cannot_separate

end ResidueLane517
