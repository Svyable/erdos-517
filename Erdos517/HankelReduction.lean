module

public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.Tactic.Ring

@[expose] public section

open Finset Matrix PowerSeries

namespace Erdos517.HankelReduction

variable {K : Type*} [CommRing K]

/-- Triangular computation of the coefficients of F'/F, normalized at a₀=1. -/
def logarithmicCoeff (a : ℕ → K) (n : ℕ) : K :=
  (n + 1 : ℕ) * a (n+1) -
    ∑ j : Fin n, a (j.val+1) * logarithmicCoeff a (n-(j.val+1))
termination_by n
decreasing_by have := j.isLt; omega

theorem logarithmicCoeff_spec (a u : ℕ → K)
    (h : ∀ n, u n = (n+1 : ℕ) * a (n+1) -
      ∑ j : Fin n, a (j.val+1) * u (n-(j.val+1))) :
    ∀ n, logarithmicCoeff a n = u n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [logarithmicCoeff, h n]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    rw [ih _ (by have := j.isLt; omega)]

theorem coeff_of_formal_logarithmicDerivative (F U : PowerSeries K)
    (hF : PowerSeries.coeff 0 F = 1)
    (hU : F * U = PowerSeries.derivative K F) :
    ∀ n, logarithmicCoeff (fun j => PowerSeries.coeff j F) n =
      PowerSeries.coeff n U := by
  apply logarithmicCoeff_spec
  intro n
  have hh := congrArg (PowerSeries.coeff n) hU
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_derivative,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ', Nat.sub_zero, hF, one_mul, ← Fin.sum_univ_eq_sum_range] at hh
  rw [eq_sub_iff_add_eq]
  simpa only [Nat.cast_add, Nat.cast_one, add_comm, mul_comm] using hh

def shiftedHankel {k : ℕ} (u : ℕ → K) (n : ℕ) : Matrix (Fin k) (Fin k) K :=
  .of fun i j => u (n+i.val+j.val)

/-- Pure geometric moments factor as a Vandermonde, a diagonal, and a transpose. -/
theorem geometric_hankel_factor {k : ℕ} (b c : Fin k → K) (n : ℕ) :
    shiftedHankel (fun s => ∑ l, c l * b l ^ s) n =
      (vandermonde b)ᵀ * diagonal (fun l => c l * b l ^ n) * vandermonde b := by
  ext i j
  rw [shiftedHankel, Matrix.of_apply, Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro l _
  simp only [Matrix.mul_diagonal, Matrix.transpose_apply,
    vandermonde, Matrix.of_apply, add_assoc, pow_add]
  ring

theorem geometric_hankel_det {k : ℕ} (b c : Fin k → K) (n : ℕ) :
    (shiftedHankel (k := k) (fun s => ∑ l, c l * b l ^ s) n).det =
      (vandermonde b).det ^ 2 * ∏ l, (c l * b l ^ n) := by
  rw [geometric_hankel_factor, Matrix.det_mul, Matrix.det_mul,
    Matrix.det_transpose, Matrix.det_diagonal]
  ring

/-- A fixed recurrence annihilates geometric moments when its characteristic
polynomial vanishes at the geometric bases. -/
theorem geometric_annihilator {k m : ℕ} (b c : Fin k → K) (q : Fin m → K)
    (h : ∀ l, ∑ j : Fin m, q j * b l ^ j.val = 0) (n : ℕ) :
    ∑ j : Fin m, q j * (∑ l : Fin k, c l * b l ^ (n+j.val)) = 0 := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro l _
  calc
    ∑ j : Fin m, q j * (c l * b l ^ (n+j.val)) =
        (c l * b l ^ n) * ∑ j : Fin m, q j * b l ^ j.val := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j _
          rw [pow_add]
          ring
    _ = 0 := by rw [h l, mul_zero]

#print axioms geometric_annihilator
#print axioms logarithmicCoeff_spec
#print axioms coeff_of_formal_logarithmicDerivative
#print axioms geometric_hankel_factor
#print axioms geometric_hankel_det

end Erdos517.HankelReduction
