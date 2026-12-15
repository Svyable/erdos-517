import Mathlib

namespace InteriorDepth517

open scoped BigOperators

/-- Capping the depth at a fixed positive increment loses at most the
total exterior radial charge. -/
theorem capped_depth_sum {ι : Type*} (I : Finset ι) (s : ℝ) (q : ι → ℝ) :
    (I.card : ℝ) * s - ∑ i ∈ I, q i ≤ ∑ i ∈ I, max 0 (s - q i) := by
  calc
    (I.card : ℝ) * s - ∑ i ∈ I, q i = ∑ i ∈ I, (s - q i) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := Finset.sum_le_sum fun i _ => le_max_right _ _

/-- A polynomially small reflection factor pays the finite-window leakage. -/
theorem half_charge (p d q : ℝ) (hd : 1 ≤ d) (hp : 0 ≤ p)
    (hpd : 4 * d * p ≤ 1) (hqd : q ≤ d) :
    p * (1 + q) ≤ 1 / 2 := by
  have h₁ : p * (1 + q) ≤ p * (1 + d) :=
    mul_le_mul_of_nonneg_left (by linarith) hp
  have h₂ : 0 ≤ p * (d - 1) := mul_nonneg hp (by linarith)
  nlinarith only [h₁, h₂, hpd]

/-- The localized reverse norm inequality with the outer maximum-term bound. -/
theorem localized_floor (p d q V W X : ℝ) (hd : 1 ≤ d) (hp : 0 ≤ p)
    (hpd : 4 * d * p ≤ 1) (hqd : q ≤ d) (hV : 0 ≤ V)
    (hW : W ≤ q * V) (hX : (1 - p) * V - p * W ≤ X) :
    V / 2 ≤ X := by
  have h₁ := mul_le_mul_of_nonneg_left hW hp
  have h₂ := mul_le_mul_of_nonneg_right (half_charge p d q hd hp hpd hqd) hV
  nlinarith only [hX, h₁, h₂]

end InteriorDepth517

#print axioms InteriorDepth517.capped_depth_sum
#print axioms InteriorDepth517.half_charge
#print axioms InteriorDepth517.localized_floor
