module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Data.Finset.Card

@[expose] public section
namespace Erdos517.SynchronizedGaps
open Polynomial

/-- Divisibility by a shifted power preserves the Taylor jet at that center. -/
theorem shiftedJetPreserved {R : Type*} [CommRing R] (p q : R[X]) (a : R)
    (K n : ℕ) (hn : n < K) (h : (X - C a)^K ∣ p - q) :
    (p.comp (X + C a)).coeff n = (q.comp (X + C a)).coeff n := by
  obtain ⟨s, hs⟩ := h
  have hz : ((p - q).comp (X + C a)).coeff n = 0 := by
    rw [hs, mul_comp, pow_comp, sub_comp, X_comp, C_comp, add_sub_cancel_right,
      coeff_X_pow_mul']
    simp [Nat.not_le.mpr hn]
  rwa [sub_comp, coeff_sub, sub_eq_zero] at hz

/-- A common prefix blocker yields the same sparse-count bound at every center. -/
theorem count_le_of_blank_window {R : Type*} [Zero R] [DecidableEq R]
    (c : ℕ → R) (N K : ℕ) (h : ∀ n, N < n → n ≤ K → c n = 0) :
    ((Finset.range (K + 1)).filter (fun n => c n ≠ 0)).card ≤ N + 1 := by
  rw [← Finset.card_range (N + 1)]
  apply Finset.card_le_card
  intro n hn
  obtain ⟨hm, hne⟩ := Finset.mem_filter.mp hn
  rw [Finset.mem_range] at hm ⊢
  by_contra! hh
  exact hne (h n (by omega) (by omega))

/-- A full block bounds the number of holes, independently of lower coefficients. -/
theorem holes_le_of_full_window {R : Type*} [Zero R] [DecidableEq R]
    (c : ℕ → R) (D N : ℕ) (h : ∀ n, D ≤ n → n ≤ N → c n ≠ 0) :
    ((Finset.range (N + 1)).filter (fun n => c n = 0)).card ≤ D := by
  rw [← Finset.card_range D]
  apply Finset.card_le_card
  intro n hn
  obtain ⟨hm, he⟩ := Finset.mem_filter.mp hn
  rw [Finset.mem_range] at hm ⊢
  by_contra! hh
  exact h n hh (by omega) he

#print axioms shiftedJetPreserved
#print axioms count_le_of_blank_window
#print axioms holes_le_of_full_window
end Erdos517.SynchronizedGaps
