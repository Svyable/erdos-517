import Mathlib

open scoped BigOperators

namespace MultipacketConfluentRank517

/-- The sparse cubic relation persists after any monomial shift. -/
theorem shifted_cubic_relation {R : Type*} [CommRing R] (x : R) (n : ℕ)
    (h : x ^ 3 - 7 * x + 6 = 0) :
    x ^ (n + 3) - 7 * x ^ (n + 1) + 6 * x ^ n = 0 := by
  calc
    x ^ (n + 3) - 7 * x ^ (n + 1) + 6 * x ^ n =
        x ^ n * (x ^ 3 - 7 * x + 6) := by
          simp only [pow_add, pow_one]
          ring
    _ = 0 := by rw [h, mul_zero]

/-- A common dual annihilator eliminates every actual repair column. -/
theorem finite_dual_transport {R ι κ : Type*} [CommRing R]
    (I : Finset ι) (J : Finset κ) (w : ι → R) (A : ι → κ → R)
    (c : κ → R) (y tail : ι → R)
    (hy : ∀ i ∈ I, y i = (∑ j ∈ J, A i j * c j) + tail i)
    (hkill : ∀ j ∈ J, (∑ i ∈ I, w i * A i j) = 0) :
    (∑ i ∈ I, w i * y i) = ∑ i ∈ I, w i * tail i := by
  calc
    (∑ i ∈ I, w i * y i) =
        ∑ i ∈ I, ((∑ j ∈ J, w i * A i j * c j) + w i * tail i) := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [hy i hi, mul_add, Finset.mul_sum]
          congr 1
          apply Finset.sum_congr rfl
          intro j _
          ring
    _ = (∑ j ∈ J, (∑ i ∈ I, w i * A i j) * c j) +
          ∑ i ∈ I, w i * tail i := by
          rw [Finset.sum_add_distrib]
          congr 1
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro j _
          rw [Finset.sum_mul]
    _ = ∑ i ∈ I, w i * tail i := by
          have hz : (∑ j ∈ J, (∑ i ∈ I, w i * A i j) * c j) = 0 := by
            apply Finset.sum_eq_zero
            intro j hj
            rw [hkill j hj, zero_mul]
          rw [hz, zero_add]

/-- A unit phase has a power error at most its exponent times its chord error. -/
theorem unit_power_sub_le (z : ℂ) (hz : ‖z‖ = 1) (n : ℕ) :
    ‖z ^ n - 1‖ ≤ (n : ℝ) * ‖z - 1‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : z ^ (n + 1) - 1 = z * (z ^ n - 1) + (z - 1) := by
      rw [pow_succ]
      ring
    rw [h]
    calc
      ‖z * (z ^ n - 1) + (z - 1)‖ ≤
          ‖z * (z ^ n - 1)‖ + ‖z - 1‖ := norm_add_le _ _
      _ = ‖z ^ n - 1‖ + ‖z - 1‖ := by rw [norm_mul, hz, one_mul]
      _ ≤ (n : ℝ) * ‖z - 1‖ + ‖z - 1‖ := add_le_add_right ih _
      _ = ((n + 1 : ℕ) : ℝ) * ‖z - 1‖ := by
            rw [Nat.cast_succ]
            ring

/-- A uniform per-column incidence cap controls every fixed nonnegative weight. -/
theorem weighted_incidence_charge {ι κ : Type*}
    (Q : Finset ι) (J : Finset κ) (b : ι → κ → ℝ) (w : κ → ℝ)
    (C : ℝ) (hw : ∀ j ∈ J, 0 ≤ w j)
    (hc : ∀ j ∈ J, (∑ q ∈ Q, b q j) ≤ C) :
    (∑ q ∈ Q, ∑ j ∈ J, b q j * w j) ≤ C * (∑ j ∈ J, w j) := by
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j hj
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (hc j hj) (hw j hj)

end MultipacketConfluentRank517

#print axioms MultipacketConfluentRank517.shifted_cubic_relation
#print axioms MultipacketConfluentRank517.finite_dual_transport
#print axioms MultipacketConfluentRank517.unit_power_sub_le
#print axioms MultipacketConfluentRank517.weighted_incidence_charge
