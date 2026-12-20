module
public import Erdos517.Identity
public import Erdos517.Biernacki

/-! Every finite list of complex coefficients with nonzero constant
coefficient occurs in a zero-free exponential of a polynomial. Thus a finite
rectangle test has to use information beyond exact signed rows. -/
public section
noncomputable section
open Finset Polynomial Erdos517.Polya
namespace Erdos517.Jets

def row (a : ℕ → ℂ) (Q : ℂ[X]) (k : ℕ) :=
  ∑ j ∈ range (k+1), (derivative Q).coeff j * a (k-j)

lemma exp_row (Q : ℂ[X]) (k : ℕ) :
    let a := taylorCoeff (fun z => Complex.exp (Q.eval z))
    (k+1 : ℂ) * a (k+1) = row a Q k := by
  let a := taylorCoeff (fun z => Complex.exp (Q.eval z))
  have h := coeffIdentity_of_eq 1 Q 0 (f := fun z => Complex.exp (Q.eval z))
    (by intro z; simp) k
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_sub_distrib] at h
  simp only [bPoly, derivative_one, zero_add, one_mul, neg_zero, zero_mul,
    Nat.cast_add, Nat.cast_one] at h
  rw [sub_eq_zero] at h
  rw [sum_eq_single 0] at h
  · simpa [row, a] using h
  · intro j _ hj
    simp [coeff_one, hj]
  · simp

lemma complete_rows (a : ℕ → ℂ) (h0 : a 0 ≠ 0) (N : ℕ) :
    ∃ Q : ℂ[X], Q.eval 0 = Complex.log (a 0) ∧
      ∀ k < N, (k+1 : ℂ) * a (k+1) = row a Q k := by
  induction N with
  | zero => exact ⟨C (Complex.log (a 0)), by simp, by simp⟩
  | succ n ih =>
    obtain ⟨Q,hQ,rows⟩ := ih
    let b := ((n+1 : ℂ)*a (n+1)-row a Q n) / ((n+1 : ℂ)*a 0)
    refine ⟨Q + C b * X^(n+1), by simp [hQ], ?_⟩
    intro k hk
    have e : row a (Q + C b * X^(n+1)) k =
        row a Q k + ∑ j ∈ range (k+1),
          ((if j+1 = n+1 then b else 0) * (j+1 : ℂ)) * a (k-j) := by
      simp only [row, coeff_derivative, coeff_add, coeff_C_mul_X_pow, add_mul,
        sum_add_distrib]
    rw [e]
    rcases (Nat.le_of_lt_succ hk).eq_or_lt with rfl|lt
    · rw [sum_eq_single k]
      · simp only [ite_true, Nat.sub_self]
        have nz : (k+1 : ℂ) ≠ 0 := by exact_mod_cast (show k+1 ≠ 0 by omega)
        unfold b
        field_simp
        ring
      · intro j _ hj
        simp [hj]
      · simp
    · rw [sum_eq_zero, add_zero]
      · exact rows k lt
      · intro j hj
        have h := mem_range.mp hj
        rw [ite_eq_right (by omega), zero_mul, zero_mul]

/-- The same polynomial satisfies every coefficient constraint through N,
including the missing rows and every rectangle in the prefix. -/
theorem zero_free_prefix (a : ℕ → ℂ) (h0 : a 0 ≠ 0) (N : ℕ) :
    ∃ Q : ℂ[X], ∃ b : ℕ → ℂ, (∀ k ≤ N, b k = a k) ∧
      (∀ z, HasSum (fun k => b k * z^k) (Complex.exp (Q.eval z))) ∧
      (∀ z, Complex.exp (Q.eval z) ≠ 0) ∧
      (∀ k : ℕ, (k+1 : ℂ) * b (k+1) = row b Q k) := by
  obtain ⟨Q,hQ,rows⟩ := complete_rows a h0 N
  let f := fun z => Complex.exp (Q.eval z)
  let b := taylorCoeff f
  have hf : Differentiable ℂ f := (show Differentiable ℂ (fun z => Q.eval z)
    from fun z => (Q.hasDerivAt z).differentiableAt).cexp
  refine ⟨Q,b,?_,hasSum_taylorCoeff hf,fun _ => Complex.exp_ne_zero _,exp_row Q⟩
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk
    cases k with
    | zero => simp [b, taylorCoeff, f, hQ, Complex.exp_log h0]
    | succ n =>
      have nz : (n+1 : ℂ) ≠ 0 := by exact_mod_cast (show n+1 ≠ 0 by omega)
      apply mul_left_cancel₀ nz
      have e : (n+1 : ℂ) * b (n+1) = row b Q n := exp_row Q n
      rw [e, rows n hk]
      exact sum_congr rfl fun j _ => congrArg ((derivative Q).coeff j * ·)
        (ih (n-j) (by omega) (by omega))

#print axioms zero_free_prefix
end Erdos517.Jets
