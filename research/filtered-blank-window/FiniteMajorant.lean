module

public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Data.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public section

namespace Erdos517.FilteredBlankWindow

/-- Scaled exponential coefficient majorant. The preceding coefficient
    recurrence and its scaling are analytic inputs to this finite lemma. -/
theorem normalized_exp_majorant (a : ℕ → ℝ) (N : ℕ) (h0 : a 0 ≤ 1)
    (hrec : ∀ m < N, (m + 1 : ℝ) * a (m+1) ≤ ∑ i ∈ Finset.range (m+1), a i) :
    ∀ j ≤ N, a j ≤ 1 := by
  intro j
  induction j using Nat.strongRecOn with
  | ind j ih =>
    intro hj
    cases j with
    | zero => exact h0
    | succ m =>
      have hr := hrec m (by omega)
      have hs : (∑ i ∈ Finset.range (m+1), a i) ≤ (m+1 : ℝ) := by
        calc
          _ ≤ ∑ i ∈ Finset.range (m+1), (1 : ℝ) := by
            apply Finset.sum_le_sum
            intro i hi
            have hi' := Finset.mem_range.mp hi
            exact ih i hi' (by omega)
          _ = _ := by simp
      have hp : 0 < (m+1 : ℝ) := by positivity
      by_contra! hb
      have hh := mul_lt_mul_of_pos_left hb hp
      rw [mul_one] at hh
      exact (not_lt_of_ge (hr.trans hs)) hh

/-- Finite geometric sum with its exact endpoint correction. -/
theorem geometric_tail (t : ℝ) (n : ℕ) :
    (1-t) * (∑ i ∈ Finset.range n, t^(i+1)) = t - t^(n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih, pow_succ t (n+1)]
    ring

/-- Strict finite majorant, including the empty tail. -/
theorem geometric_tail_lt (t : ℝ) (n : ℕ) (ht : 0 < t) (ht1 : t < 1) :
    (∑ i ∈ Finset.range n, t^(i+1)) < t / (1-t) := by
  have hh := geometric_tail t n
  have hp : 0 < t^(n+1) := pow_pos ht _
  apply (lt_div_iff₀ (sub_pos.mpr ht1)).2
  rw [mul_comm]
  linarith

#print axioms normalized_exp_majorant
#print axioms geometric_tail
#print axioms geometric_tail_lt

end Erdos517.FilteredBlankWindow
