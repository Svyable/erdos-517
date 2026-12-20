module

public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Data.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

@[expose] public section

open scoped BigOperators

namespace Erdos517.AnnulusTransport

/-- Numerical barrier after taking the positive power of the resultant bound. -/
theorem half_le_of_power_bound (u : ℝ) (k : ℕ) (hk : 0 < k)
    (hu : 0 ≤ u) (h : (1-u)^k ≤ u^k) : (1/2 : ℝ) ≤ u := by
  by_contra! hsmall
  have hlt : u < 1-u := by linarith
  exact (not_lt_of_ge h) (pow_lt_pow_left₀ hlt hu (Nat.ne_of_gt hk))

/-- Double-product transport: the column inequalities are supplied by the
gap-filtered logarithmic product bound, and the row inequalities by evaluating
the next section at the old roots. These analytic hypotheses remain explicit. -/
theorem matrix_barrier (n m : ℕ) (hn : 0 < n) (hm : 0 < m)
    (u : ℝ) (hu : 0 ≤ u) (hu1 : u ≤ 1) (A : Fin n → Fin m → ℝ)
    (hA : ∀ i j, 0 ≤ A i j)
    (hcol : ∀ j, (1-u)^n ≤ ∏ i : Fin n, A i j)
    (hrow : ∀ i, (∏ j : Fin m, A i j) ≤ u^m) :
    (1/2 : ℝ) ≤ u := by
  have hl : ((1-u)^n)^m ≤ ∏ j : Fin m, ∏ i : Fin n, A i j := by
    calc
      _ = ∏ _j : Fin m, (1-u)^n := by simp
      _ ≤ _ := Finset.prod_le_prod
        (fun _ _ => pow_nonneg (sub_nonneg.mpr hu1) _) (fun j _ => hcol j)
  have hr : (∏ i : Fin n, ∏ j : Fin m, A i j) ≤ (u^m)^n := by
    calc
      _ ≤ ∏ _i : Fin n, u^m := Finset.prod_le_prod
        (fun i _ => Finset.prod_nonneg (fun j _ => hA i j)) (fun i _ => hrow i)
      _ = _ := by simp
  have hs : (∏ j : Fin m, ∏ i : Fin n, A i j) =
      ∏ i : Fin n, ∏ j : Fin m, A i j := by rw [Finset.prod_comm]
  apply half_le_of_power_bound u (n*m) (Nat.mul_pos hn hm) hu
  calc
    _ = ((1-u)^n)^m := by rw [pow_mul]
    _ ≤ (u^m)^n := hl.trans (hs.le.trans hr)
    _ = _ := by rw [← pow_mul, Nat.mul_comm m n]

/-- The abstract matrix bound has an exact equality example. -/
theorem matrix_sharp (n m : ℕ) :
    (∀ _j : Fin m, (1-(1/2 : ℝ))^n ≤ ∏ _i : Fin n, (1/2 : ℝ)) ∧
    (∀ _i : Fin n, (∏ _j : Fin m, (1/2 : ℝ)) ≤ (1/2 : ℝ)^m) := by
  constructor
  · intro j
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    norm_num
  · intro i
    simp

#print axioms half_le_of_power_bound
#print axioms matrix_barrier
#print axioms matrix_sharp

end Erdos517.AnnulusTransport
