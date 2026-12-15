/-
Erdős #517 — block relative decay: correct window scale and the
liminf sufficient criterion (research, internal).

Status: the unrestricted Fabry statement is NOT proved; the main
statement remains unproved and untouched.  Fejér variant proved
(merged #26/#28); barrier + main ⟺ divergent case (#29);
support-only killed (#30); decay-only tail domination killed
(#31); limsup relative decay killed as a Rouché revival (#32).

PR #32 left the residual: finite fiber must force relative decay
on a block, e.g. `liminf ratio > 1`, or ratio `> c > 1` on a
window `[N, N^c]` infinitely often.  This file + companion note
show the window `[N, N^c]` is mis-scaled and pin the correct
interface, in an abstract term-log model that isolates exactly
the quantity Rouché tail domination consumes:

  `ℓ j` = log of the `j`-th term modulus on the circle of radius
  `exp(c ψ N)`, `ψ j = log log (j+16)` on the barrier;
  increments `ℓ (j+1) - ℓ j = gap j * (c ψ N - ratio j * ψ j)`
  with `gap j ≈ log j`, `ratio j` the relative-decay ratio of
  #31/#32.  (Instantiation estimates are proved-written in the
  note; the Lean core is the telescoping/geometric interface.)

Proved here (Lean, abstract `ℓ`):
  1. `tail_sum_le_of_increment_le`: uniform negative increments
     `ℓ (j+1) - ℓ j ≤ -η` for `j ≥ N-1` give geometric tail
     decay: every finite partial tail sum is at most
     `exp (ℓ (N-1)) * exp (-η) / (1 - exp (-η))`.
     Instantiation (note): `liminf ratio = ρ > c` gives
     `η ≈ (ρ-c) (log N) ψ N → ∞`, so liminf block decay IS
     sufficient for tail domination modulo a section lower bound
     (section ≥ last term for positive coefficients; in general
     the Biernacki root-escape input).  Finite fiber forcing
     `liminf ratio > 1` remains open.
  2. `term_gt_of_block_recovery`: if a block `[N, M]` decays by
     at most `B` in total (`ℓ M ≥ ℓ (N-1) - B`) and afterwards
     increments are at least `η > 0` for `L` steps with
     `L * η > B`, then `ℓ (M+L) > ℓ (N-1)`: a later tail term
     beats the last section term, so tail domination at this
     radius fails (for positive coefficients, beats the whole
     section comparison of #31/#32).
     Instantiation (note): ratio `= ρ > c` fixed on `[N, N^c]`
     and ratio `= 1` afterwards has `B = O(N^c log N ψ N)` but
     recovery steps `L ≈ exp((log N)^{(c+1)/2})` with
     `η ≍ (c-1) (log N) ψ N`, so `L η ≫ B`: the `[N, N^c]`
     window does NOT revive Rouché.  The correct block endpoint
     is where `ψ j` reaches `c ψ N`, i.e.
     `j ≈ exp((log N)^c)`, or ratio `> c ψ N / ψ j` for all
     `j ≥ N` (decaying threshold), or `liminf ratio > c`.

Not killed: candidate 1 under finite fiber; liminf ratio > 1 as a
necessary condition; the main statement.  No finite-fiber claim
is made for any coefficient sequence here.
-/
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace BlockDecay517

open Finset

/-- Telescoping upper bound: uniform negative increments give
linear decay of term logs. -/
theorem termLog_le_of_increment_le {ℓ : ℕ → ℝ} {η : ℝ} {a : ℕ}
    (h : ∀ j, a ≤ j → ℓ (j + 1) - ℓ j ≤ -η) (k : ℕ) :
    ℓ (a + k) ≤ ℓ a - k * η := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep := h (a + k) (by omega)
    have : a + (k + 1) = (a + k) + 1 := by omega
    rw [this]
    push_cast
    linarith

/-- Geometric tail bound: if increments from `a` on are at most
`-η < 0`, every finite partial tail sum
`∑_{k<L} exp (ℓ (a+1+k))` is at most
`exp (ℓ a) * exp (-η) / (1 - exp (-η))`.
With `a = N-1` this is tail domination modulo section ≥ last
term. -/
theorem tail_sum_le_of_increment_le {ℓ : ℕ → ℝ} {η : ℝ} (hη : 0 < η)
    {a : ℕ} (h : ∀ j, a ≤ j → ℓ (j + 1) - ℓ j ≤ -η) (L : ℕ) :
    ∑ k ∈ Finset.range L, Real.exp (ℓ (a + 1 + k))
      ≤ Real.exp (ℓ a) * (Real.exp (-η) / (1 - Real.exp (-η))) := by
  have hr : Real.exp (-η) < 1 := by
    rw [Real.exp_lt_one_iff]
    linarith
  have hr0 : 0 ≤ Real.exp (-η) := (Real.exp_pos _).le
  have hterm : ∀ k : ℕ, Real.exp (ℓ (a + 1 + k))
      ≤ Real.exp (ℓ a) * Real.exp (-η) ^ (k + 1) := by
    intro k
    have hle : ℓ (a + 1 + k) ≤ ℓ a - (k + 1) * η := by
      have := termLog_le_of_increment_le h (k + 1)
      have heq : a + (k + 1) = a + 1 + k := by omega
      rw [heq] at this
      convert this using 2
      push_cast
      ring
    calc Real.exp (ℓ (a + 1 + k))
        ≤ Real.exp (ℓ a - (k + 1) * η) := Real.exp_le_exp.mpr hle
      _ = Real.exp (ℓ a) * Real.exp (-η) ^ (k + 1) := by
          rw [show ℓ a - (k + 1) * η = ℓ a + ((k + 1 : ℕ) : ℝ) * (-η) by
            push_cast; ring, Real.exp_add, Real.exp_nat_mul]
  calc ∑ k ∈ Finset.range L, Real.exp (ℓ (a + 1 + k))
      ≤ ∑ k ∈ Finset.range L,
          Real.exp (ℓ a) * Real.exp (-η) ^ (k + 1) :=
        Finset.sum_le_sum fun k _ => hterm k
    _ = Real.exp (ℓ a) * (Real.exp (-η)
          * ∑ k ∈ Finset.range L, Real.exp (-η) ^ k) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k _
        rw [pow_succ]
        ring
    _ ≤ Real.exp (ℓ a) * (Real.exp (-η) / (1 - Real.exp (-η))) := by
        apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
        rw [geom_sum_eq (ne_of_lt hr) L]
        have hr1 : (0:ℝ) < 1 - Real.exp (-η) := by linarith
        have heq : (Real.exp (-η) ^ L - 1) / (Real.exp (-η) - 1)
            = (1 - Real.exp (-η) ^ L) / (1 - Real.exp (-η)) := by
          rw [div_eq_div_iff (by linarith [hr]) (by linarith [hr])]
          ring
        rw [heq, ← mul_div_assoc]
        apply div_le_div_of_nonneg_right _ hr1.le
        nlinarith [mul_nonneg hr0 (pow_nonneg hr0 L)]

/-- Telescoping lower bound: uniform positive increments give
linear growth of term logs (recovery after a block). -/
theorem termLog_ge_of_increment_ge {ℓ : ℕ → ℝ} {η : ℝ} {a : ℕ}
    (h : ∀ j, a ≤ j → η ≤ ℓ (j + 1) - ℓ j) (k : ℕ) :
    ℓ a + k * η ≤ ℓ (a + k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep := h (a + k) (by omega)
    have : a + (k + 1) = (a + k) + 1 := by omega
    rw [this]
    push_cast
    linarith

/-- Block-recovery obstruction: if the block up to `M` decays by
at most `B` from the last section term log `ℓ a`
(`ℓ a - B ≤ ℓ M`) and increments afterwards are at least
`η > 0` for `L` steps with `B < L * η`, then the tail term at
`M + L` strictly beats the last section term:
`ℓ a < ℓ (M + L)`.  Hence no tail domination at this radius
can follow from block decay on `[a, M]` alone; the block must
extend until recovery increments cease to be positive. -/
theorem termLog_ge_of_increment_ge_range {ℓ : ℕ → ℝ} {η : ℝ}
    {M : ℕ} (h : ∀ j, M ≤ j → η ≤ ℓ (j + 1) - ℓ j) (k : ℕ) :
    ℓ M + k * η ≤ ℓ (M + k) :=
  termLog_ge_of_increment_ge h k

theorem term_gt_of_block_recovery {ℓ : ℕ → ℝ} {η B : ℝ}
    {a M L : ℕ} (hblock : ℓ a - B ≤ ℓ M)
    (hrec : ∀ j, M ≤ j → j < M + L → η ≤ ℓ (j + 1) - ℓ j)
    (hLB : B < L * η) :
    ℓ a < ℓ (M + L) := by
  have key : ∀ L : ℕ, (∀ j, M ≤ j → j < M + L →
        η ≤ ℓ (j + 1) - ℓ j) → ℓ M + L * η ≤ ℓ (M + L) := by
    intro L
    induction L with
    | zero => intro _; simp
    | succ L ih =>
      intro hrec
      have ih' : ℓ M + L * η ≤ ℓ (M + L) :=
        ih (fun j hj1 hj2 => hrec j hj1 (by omega))
      have hstep := hrec (M + L) (by omega) (by omega)
      have heq : M + (L + 1) = (M + L) + 1 := by omega
      rw [heq]
      push_cast
      linarith
  have hge : ℓ M + L * η ≤ ℓ (M + L) := key L hrec
  linarith

/-- Correct-window criterion, abstract form: tail domination via
term-log decay requires negative increments at every step from
`a` on (liminf form), not merely on a finite block.  Precisely:
if increments are `≤ -η` on a block `[a, M]` but `≥ η' > 0` for
`L` steps after `M` with `L * η'` exceeding the total block
decay `(M - a) * η + B₀` allowed by any additional slack `B₀`,
then some tail term beats `ℓ a`.  The note instantiates
`M = N^c`, `L ≈ exp((log N)^{(c+1)/2})`. -/
theorem block_decay_not_sufficient {ℓ : ℕ → ℝ} {η' B : ℝ}
    {a M L : ℕ}
    (hdecay_at_most : ℓ a - B ≤ ℓ M)
    (hrec : ∀ j, M ≤ j → j < M + L → η' ≤ ℓ (j + 1) - ℓ j)
    (hLB : B < L * η') :
    ℓ a < ℓ (M + L) :=
  term_gt_of_block_recovery hdecay_at_most hrec hLB

end BlockDecay517

#print axioms BlockDecay517.termLog_le_of_increment_le
#print axioms BlockDecay517.tail_sum_le_of_increment_le
#print axioms BlockDecay517.termLog_ge_of_increment_ge
#print axioms BlockDecay517.term_gt_of_block_recovery
#print axioms BlockDecay517.block_decay_not_sufficient
