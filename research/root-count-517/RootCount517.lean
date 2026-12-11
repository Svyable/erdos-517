/-
Erdős #517 — polylog-radius root-count barrier (research, obstruction).

Status: this file does NOT prove the unrestricted (Fabry) statement,
and does NOT prove a root-count upper bound for Taylor sections of a
finite-fiber entire function.  It proves the opposite for the
support-only form of candidate 1 in `research/barrier-517/BARRIER-517.md`
§4: root count in a fixed (hence polylog) disc cannot be controlled
using only the sparsity/Fabry shape of the support, even with bounded
coefficients.  The two-term section `X^n - 1` — support `{0, n}`, which
is a section shape for every Fabry support containing `0` and `n`
(in particular the barrier support `b j = ⌈j log (j+2)⌉₊` at `n = b j`)
— has exactly `n` roots, all on the unit circle.  So any
`≤ D*` root-count bound for sections `P_N` must use coefficient
information coming from the finite-fiber hypothesis on the whole
entire function (e.g. Rouché tail domination on the disc), not merely
Fabry gaps.  The degree bound on root count is sharp already for
two-term sections.
-/
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Roots

open Polynomial

namespace RootCount517

/-- The two-term sparse section `X^n - 1`. -/
noncomputable def sparseSection (n : ℕ) : ℂ[X] := X ^ n - 1

theorem sparseSection_natDegree {n : ℕ} (_hn : 0 < n) :
    (sparseSection n).natDegree = n := by
  unfold sparseSection
  have h : (1 : ℂ[X]) = C 1 := (C_1).symm
  rw [h]
  exact natDegree_X_pow_sub_C

/-- Support of the section is contained in `{0, n}`: every other
coefficient vanishes.  This is the sparsity/Fabry shape alone. -/
theorem sparseSection_coeff_eq_zero {n k : ℕ} (hk : k ≠ 0) (hkn : k ≠ n) :
    (sparseSection n).coeff k = 0 := by
  unfold sparseSection
  simp [coeff_sub, coeff_X_pow, coeff_one, hk, hkn]

/-- Every root lies on the unit circle, hence in every disc of
radius `≥ 1`, in particular every polylog-radius disc. -/
theorem sparseSection_root_norm {n : ℕ} (hn : 0 < n) {z : ℂ}
    (hz : z ∈ (sparseSection n).roots) : ‖z‖ = 1 := by
  have hne : sparseSection n ≠ 0 := by
    intro h0
    have := sparseSection_natDegree hn
    rw [h0] at this
    simp at this
    omega
  have hroot : z ^ n = 1 := by
    have h := (mem_roots hne).mp hz
    unfold IsRoot sparseSection at h
    simp at h
    exact sub_eq_zero.mp h
  have hnorm : ‖z‖ ^ n = 1 := by
    have := congrArg (fun w : ℂ => ‖w‖) hroot
    simpa [norm_pow] using this
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg z) hn.ne').mp hnorm

/-- Root count (with multiplicity) of the two-term section is exactly
`n`: the trivial degree bound is attained at sparsity two. -/
theorem sparseSection_card_roots {n : ℕ} (hn : 0 < n) :
    (sparseSection n).roots.card = n := by
  rw [IsAlgClosed.card_roots_eq_natDegree, sparseSection_natDegree hn]

/-- **Obstruction.**  No constant `D` bounds the root count in the
unit disc of all two-term sparse sections.  Hence a root-count upper
bound `≤ D*` for Taylor sections at polylog radius cannot follow
from Fabry/sparsity of the support (nor bounded coefficients: here
they are `±1`); it must use the finite-fiber coefficient constraints
on the whole function. -/
theorem not_bounded_root_count_of_support_only :
    ¬ ∃ D : ℕ, ∀ n : ℕ, 0 < n → (sparseSection n).roots.card ≤ D := by
  rintro ⟨D, hD⟩
  have h := hD (D + 1) (by omega)
  rw [sparseSection_card_roots (by omega)] at h
  omega

/-- Quantified form: for every `D` there is a two-term section, all of
whose roots lie in the closed unit disc, with more than `D` roots. -/
theorem exists_sparse_section_many_roots_in_unit_disc (D : ℕ) :
    ∃ n : ℕ, 0 < n ∧ D < (sparseSection n).roots.card ∧
      ∀ z ∈ (sparseSection n).roots, ‖z‖ ≤ 1 := by
  refine ⟨D + 1, by omega, ?_, ?_⟩
  · rw [sparseSection_card_roots (by omega)]
    omega
  · intro z hz
    exact le_of_eq (sparseSection_root_norm (by omega) hz)

/-- The only support-only root-count bound is the degree bound, and
the two-term example shows it is sharp: no `o(degree)` improvement
is available from sparsity. -/
theorem root_count_le_natDegree (p : ℂ[X]) :
    p.roots.card ≤ p.natDegree :=
  card_roots' p

#print axioms sparseSection_coeff_eq_zero
#print axioms sparseSection_root_norm
#print axioms sparseSection_card_roots
#print axioms not_bounded_root_count_of_support_only
#print axioms exists_sparse_section_many_roots_in_unit_disc
#print axioms root_count_le_natDegree

end RootCount517
