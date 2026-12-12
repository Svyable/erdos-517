/-
Erdős #517 — finite-fiber gap bound and Taylor-section count
(research, internal; REDUCTION / conditional finite core).

Context (inputs, not re-proved here): `research/DISTINCT-FIBER-GAP-BOUND.md`
proves in writing that a transcendental entire `f` of finite lower order
`d ≥ 1` whose `w`-fiber has `s` distinct nonzero points satisfies
`a_{i+1} - a_i ≤ d + s` for the nonzero Taylor support `a₀ < a₁ < ⋯` of
`f - w`, via the logarithmic-derivative identity `D(z) z g'(z) = B(z) g(z)`
with `deg D = s`, `deg B = d + s`, `D(0) ≠ 0`.  Its "Lean next step" was:
package the coefficient recurrence for independent `D, B` with a common
degree bound.  This file is that package, at sequence level:

  1. `gap_le_of_recurrence`: if `D₀ ≠ 0`, `m < n`, and
     `D₀ * (n - m) * c n = Σ_{j=1}^{K} e j n * c (n - j)` with `c n ≠ 0`,
     then some `c (n - j) ≠ 0` with `1 ≤ j ≤ K`.  Hence consecutive
     support points above `m` differ by at most `K` (`support_gap_le`).
     With `K = d + s` this is the finite-fiber gap bound, conditional on
     the factorization/identity inputs above.
  2. `section_count`: iterating the gap bound, an enumerated support
     `a : ℕ → ℕ` with gaps `≤ K` satisfies `a i ≤ a 0 + i * K`; hence
     every index `i ≤ (N - a 0) / K` lies in the Taylor section
     `[0, N]`, i.e. the section contains at least `⌊(N - a 0)/K⌋ + 1`
     support points (density `≥ 1/K` in finite form).  With `K = d + s`
     this is the `1/(d+s)` lower density of the note, as a finite
     section bound with no limit taken.

This does NOT prove Erdős #517 (unrestricted Fabry gaps), does NOT prove
the finite-lower-order factorization or the identity `D z g' = B g`
(those are named hypotheses / inputs), and claims no priority.  The
spectral blank-window strengthening (`SPECTRAL-BLANK-WINDOWS.md`, at most
`m` blank `d`-windows) is not proved here; this is the elementary
`d + s` gap and its section consequence.  No Palomar/upstream/external
submission.
-/
import Mathlib.Basic.Complex.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Push

namespace FiniteFiberSection

open Finset

/-- Backward window: a nonzero coefficient above `m` satisfying the
width-`K` recurrence `D₀ (n-m) c n = Σ_{j=1}^K e j n * c (n-j)`,
`D₀ ≠ 0`, forces a nonzero coefficient in the preceding `K` places.
This is the coefficient form of `D(z) z g'(z) = B(z) g(z)` with
`K = deg B = d + s` in the finite-fiber setting. -/
theorem exists_nonzero_in_window {c : ℕ → ℂ} {e : ℕ → ℕ → ℂ}
    {D₀ : ℂ} {m K n : ℕ} (hD : D₀ ≠ 0) (hmn : m < n) (hcn : c n ≠ 0)
    (hrec : D₀ * (((n - m : ℕ)) : ℂ) * c n
      = ∑ j ∈ Finset.Icc 1 K, e j n * c (n - j)) :
    ∃ j ∈ Finset.Icc 1 K, c (n - j) ≠ 0 := by
  by_contra h
  push Not at h
  have hsum : ∑ j ∈ Finset.Icc 1 K, e j n * c (n - j) = 0 :=
    Finset.sum_eq_zero fun j hj => by rw [h j hj, mul_zero]
  rw [hsum] at hrec
  have hnm : ((n - m : ℕ) : ℂ) ≠ 0 := by
    exact_mod_cast Nat.sub_ne_zero_of_lt hmn
  exact hcn (by
    have := mul_eq_zero.mp hrec
    rcases this with h1 | h1
    · rcases mul_eq_zero.mp h1 with h2 | h2
      · exact absurd h2 hD
      · exact absurd h2 (by exact_mod_cast hnm)
    · exact h1)

/-- Gap bound: if `a < b` are support points, `m < b`, no support point
lies strictly between them, and the width-`K` recurrence holds at `b`,
then `b - a ≤ K`.  Specializing `K = d + s` gives the finite-fiber bound
`a_{i+1} - a_i ≤ d + s` (conditional on the recurrence input). -/
theorem support_gap_le {c : ℕ → ℂ} {e : ℕ → ℕ → ℂ}
    {D₀ : ℂ} {m K a b : ℕ} (hD : D₀ ≠ 0) (hm : m < b) (hab : a < b)
    (hcb : c b ≠ 0)
    (hbetween : ∀ x, a < x → x < b → c x = 0)
    (hrec : D₀ * (((b - m : ℕ)) : ℂ) * c b
      = ∑ j ∈ Finset.Icc 1 K, e j b * c (b - j)) :
    b - a ≤ K := by
  obtain ⟨j, hj, hcj⟩ := exists_nonzero_in_window hD hm hcb hrec
  rw [Finset.mem_Icc] at hj
  by_contra hgt
  push Not at hgt
  -- `b - j` lies strictly between `a` and `b`, contradiction.
  have h1 : a < b - j := by omega
  have h2 : b - j < b := by omega
  exact hcj (hbetween (b - j) h1 h2)

/-- Iterated gap bound: an enumerated support with successive gaps
`≤ K` grows at most linearly, `a i ≤ a 0 + i * K`. -/
theorem support_le_linear {a : ℕ → ℕ} {K : ℕ}
    (hgap : ∀ i, a (i + 1) ≤ a i + K) (i : ℕ) :
    a i ≤ a 0 + i * K := by
  induction i with
  | zero => simp
  | succ i ih =>
      calc a (i + 1) ≤ a i + K := hgap i
        _ ≤ (a 0 + i * K) + K := by omega
        _ = a 0 + (i + 1) * K := by ring

/-- Finite Taylor-section bound: if the support enumeration has gaps
`≤ K` (`K ≥ 1`), then every index `i` with `a 0 + i * K ≤ N` satisfies
`a i ≤ N`.  In particular the section `[0, N]` contains the support
points `a 0, …, a ⌊(N - a 0)/K⌋`, at least `⌊(N - a 0)/K⌋ + 1` points:
the finite form of lower density `≥ 1/K`, here `K = d + s`. -/
theorem section_count {a : ℕ → ℕ} {K N i : ℕ}
    (hgap : ∀ i, a (i + 1) ≤ a i + K)
    (hi : a 0 + i * K ≤ N) :
    a i ≤ N :=
  le_trans (support_le_linear hgap i) hi

/-- Section bound in density form (real): for `K ≥ 1` and `N ≥ a 0`,
there are at least `(N - a 0)/K` steps of support inside `[0, N]`,
witnessed by the index `i = ⌊(N - a 0)/K⌋` with `a i ≤ N` and
`(i : ℝ) ≥ (N - a 0)/K - 1`.  No limit, no density claim beyond this
finite inequality. -/
theorem section_density_finite {a : ℕ → ℕ} {K N : ℕ} (hK : 0 < K)
    (hgap : ∀ i, a (i + 1) ≤ a i + K) (hN : a 0 ≤ N) :
    ∃ i : ℕ, a i ≤ N ∧ (N : ℝ) - a 0 ≤ (i + 1) * K := by
  refine ⟨(N - a 0) / K, ?_, ?_⟩
  · apply section_count hgap
    have h := Nat.div_mul_le_self (N - a 0) K
    omega
  · -- `N - a 0 < ((N - a 0)/K + 1) * K` in naturals; cast to reals.
    have h' : N - a 0 ≤ ((N - a 0) / K + 1) * K := by
      have h1 := Nat.div_add_mod (N - a 0) K
      have h2 := Nat.mod_lt (N - a 0) hK
      nlinarith [h1, h2]
    have hcast : ((N - a 0 : ℕ) : ℝ) ≤ (((N - a 0) / K + 1) * K : ℕ) := by
      exact_mod_cast h'
    push_cast at hcast
    have ha0 : (a 0 : ℝ) ≤ N := by exact_mod_cast hN
    have hsub : ((N - a 0 : ℕ) : ℝ) = (N : ℝ) - a 0 := by
      rw [Nat.cast_sub hN]
    rw [hsub] at hcast
    have : ((N - a 0) / K + 1 : ℝ) * K = (((N - a 0) / K : ℝ) + 1) * K := by ring
    linarith [hcast]

/-- Combined finite-fiber statement (conditional): given the width
`K = d + s` recurrence at every support point above `m`, consecutive
enumerated support points above `m` have gap `≤ d + s`.  The recurrence
itself (from `D z g' = B g`, `deg B = d + s`) and the factorization
`g = P exp Q` are inputs, not proved here. -/
theorem finite_fiber_gap {c : ℕ → ℂ} {e : ℕ → ℕ → ℂ} {D₀ : ℂ}
    {m d s a b : ℕ} (hD : D₀ ≠ 0) (hm : m < b) (hab : a < b)
    (hcb : c b ≠ 0)
    (hbetween : ∀ x, a < x → x < b → c x = 0)
    (hrec : D₀ * (((b - m : ℕ)) : ℂ) * c b
      = ∑ j ∈ Finset.Icc 1 (d + s), e j b * c (b - j)) :
    b - a ≤ d + s :=
  support_gap_le hD hm hab hcb hbetween hrec

#print axioms exists_nonzero_in_window
#print axioms support_gap_le
#print axioms support_le_linear
#print axioms section_count
#print axioms section_density_finite
#print axioms finite_fiber_gap

end FiniteFiberSection
