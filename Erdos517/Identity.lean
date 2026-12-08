module

public import Erdos517.Recurrence
public import Erdos517.Coeff
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# From `f = w + P exp Q` to the coefficient identity

If `f z = w + P(z) exp(Q(z))` for polynomials `P`, `Q`, then
`P f' - (P' + P Q') f + w (P' + P Q') = 0`, and comparing Taylor coefficients at the origin
gives `CoeffIdentity P Q w (taylorCoeff f)`.
-/

@[expose] public section

open Polynomial Finset Nat
open scoped ContDiff

namespace Erdos517.Polya

lemma iterate_deriv_eval (P : ℂ[X]) (i : ℕ) :
    deriv^[i] (fun z => P.eval z) = fun z => (derivative^[i] P).eval z := by
  induction i generalizing P with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    have : deriv (fun z => P.eval z) = fun z => (derivative P).eval z := by
      funext z; exact Polynomial.deriv P
    rw [this, ih]

lemma iteratedDeriv_eval_zero (P : ℂ[X]) (i : ℕ) :
    iteratedDeriv i (fun z => P.eval z) 0 = (i ! : ℂ) * P.coeff i := by
  rw [iteratedDeriv_eq_iterate, iterate_deriv_eval]
  simp only []
  rw [← coeff_zero_eq_eval_zero, coeff_iterate_derivative, zero_add, descFactorial_self, nsmul_eq_mul]

lemma iteratedDeriv_eq_taylorCoeff (f : ℂ → ℂ) (m : ℕ) :
    iteratedDeriv m f 0 = (m ! : ℂ) * taylorCoeff f m := by
  rw [taylorCoeff, ← mul_assoc, mul_inv_cancel₀ (by exact_mod_cast (factorial_pos m).ne'),
    one_mul]

lemma contDiff_eval (P : ℂ[X]) {n : WithTop ℕ∞} : ContDiff ℂ n (fun z => P.eval z) := by
  induction P using Polynomial.induction_on' with
  | add f g fc gc => simpa using fc.add gc
  | monomial k a => simpa using contDiff_const.mul (contDiff_id.pow k)

lemma contDiffAt_of_smooth {g : ℂ → ℂ} (hg : ContDiff ℂ ∞ g) (N : ℕ) (x : ℂ) :
    ContDiffAt ℂ N g x :=
  (hg.of_le (by exact_mod_cast le_top)).contDiffAt

/-- Leibniz's rule for a polynomial times a smooth function, at the origin. -/
lemma iteratedDeriv_poly_mul {g : ℂ → ℂ} (hg : ContDiff ℂ ∞ g) (P : ℂ[X]) (N : ℕ) :
    iteratedDeriv N (fun z => P.eval z * g z) 0 =
      (N ! : ℂ) * ∑ i ∈ range (N + 1),
        P.coeff i * ((N - i)! : ℂ)⁻¹ * iteratedDeriv (N - i) g 0 := by
  have hP : ContDiff ℂ ∞ (fun z => P.eval z) := contDiff_eval P
  have := iteratedDeriv_mul (n := N) (x := (0 : ℂ)) (f := fun z => P.eval z) (g := g)
    (contDiffAt_of_smooth hP N 0) (contDiffAt_of_smooth hg N 0)
  rw [show (fun z => P.eval z * g z) = (fun z => P.eval z) * g from rfl, this, mul_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [mem_range] at hi
  rw [iteratedDeriv_eval_zero]
  have h1 : ((N - i)! : ℂ) ≠ 0 := by exact_mod_cast (factorial_pos _).ne'
  have h2 : (N.choose i : ℂ) * (i ! : ℂ) * ((N - i)! : ℂ) = N ! := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial (by omega : i ≤ N)
  field_simp
  linear_combination (P.coeff i * iteratedDeriv (N - i) g 0) * h2

theorem coeffIdentity_of_eq (P Q : ℂ[X]) (w : ℂ) {f : ℂ → ℂ}
    (hf : ∀ z, f z = w + P.eval z * Complex.exp (Q.eval z)) :
    CoeffIdentity P Q w (taylorCoeff f) := by
  have hfun : f = fun z => w + P.eval z * Complex.exp (Q.eval z) := funext hf
  have hsmooth : ContDiff ℂ ∞ f := by
    rw [hfun]
    exact contDiff_const.add ((contDiff_eval P).mul ((contDiff_eval Q).cexp))
  have hderiv : ∀ z, deriv f z =
      ((derivative P).eval z + P.eval z * (derivative Q).eval z) * Complex.exp (Q.eval z) := by
    intro z
    have h1 := (P.hasDerivAt z).mul ((Q.hasDerivAt z).cexp)
    have h2 := (hasDerivAt_const z w).add h1
    rw [hfun, show (fun z => w + P.eval z * Complex.exp (Q.eval z)) =
      (fun _ => w) + (fun x => P.eval x) * fun x => Complex.exp (Q.eval x) from rfl, h2.deriv]
    ring
  set B := bPoly P Q with hB
  -- The function identity `P f' - B f = -w B`.
  have hG : (fun z => P.eval z * deriv f z) - (fun z => B.eval z * f z) =
      fun z => (Polynomial.C (-w) * B).eval z := by
    funext z
    simp only [Pi.sub_apply, eval_mul, eval_C]
    rw [hderiv, hf, hB, bPoly, eval_add, eval_mul]
    ring
  intro N
  have hsm' : ContDiff ℂ ∞ (deriv f) := by simpa using hsmooth.iterate_deriv 1
  have hc := congrArg (fun F => iteratedDeriv N F 0) hG
  try dsimp only at hc
  rw [iteratedDeriv_sub (contDiffAt_of_smooth ((contDiff_eval P).mul hsm') N 0)
      (contDiffAt_of_smooth ((contDiff_eval B).mul hsmooth) N 0),
    iteratedDeriv_poly_mul hsm', iteratedDeriv_poly_mul hsmooth, iteratedDeriv_eval_zero,
    coeff_C_mul] at hc
  have hN : (N ! : ℂ) ≠ 0 := by exact_mod_cast (factorial_pos N).ne'
  rw [← mul_sub] at hc
  have hc' := mul_left_cancel₀ hN hc
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_sub_distrib, ← hc']
  congr 1
  · refine Finset.sum_congr rfl fun i hi => ?_
    rw [← iteratedDeriv_succ', iteratedDeriv_eq_taylorCoeff, Nat.factorial_succ]
    have h1 : ((N - i)! : ℂ) ≠ 0 := by exact_mod_cast (factorial_pos _).ne'
    push_cast
    field_simp
  · refine Finset.sum_congr rfl fun i hi => ?_
    rw [iteratedDeriv_eq_taylorCoeff]
    have h1 : ((N - i)! : ℂ) ≠ 0 := by exact_mod_cast (factorial_pos _).ne'
    field_simp
    rw [← hB]; ring

end Erdos517.Polya
