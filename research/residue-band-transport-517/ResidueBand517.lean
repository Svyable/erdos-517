import Mathlib

/-! Arithmetic cores for common multiplier-layer transport.
The analytic second moment and infinite construction are proved in writing. -/
namespace ResidueBand517

theorem multiplier_injective (b k : ℕ) (hk : 0 < k) :
    Function.Injective (fun q : ℕ => b + k * q) := by
  intro x y h
  have he : k * x = k * y := Nat.add_left_cancel h
  exact Nat.eq_of_mul_eq_mul_left hk he

theorem baseline_strict (b L : ℕ) :
    StrictMono (fun q : ℕ => b + (L + 1) * q) := by
  intro x y h
  exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left h (Nat.succ_pos L)) b

theorem shared_column_collision (d : ℕ) (c : ℝ) :
    (∑ _i ∈ Finset.range d, c ^ 2) = (d : ℝ) * c ^ 2 := by
  simp

end ResidueBand517

#print axioms ResidueBand517.multiplier_injective
#print axioms ResidueBand517.baseline_strict
#print axioms ResidueBand517.shared_column_collision
