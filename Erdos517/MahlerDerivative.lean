module

public import Mathlib.Analysis.Polynomial.MahlerMeasure

/-!
# Mahler measure of a derivative (weak form) and the sharp-form obstruction

## Literature check (verified Dec 10, 2026, before any Lean was written)

The sharp inequality `M(Q') ≤ deg Q * M(Q)` for a nonzero complex polynomial `Q` is TRUE,
with best-possible constant `deg Q`, and needs no extra hypothesis (no condition on the
leading coefficient, no `max 1` normalisation; both sides are homogeneous under scaling,
and the zero polynomial satisfies it trivially since `M(0) = M(0') = 0`).
Sharpness: `Q(z) = (1 + z)^n` has `M(Q) = 1` and `M(Q') = n`; likewise `Q(z) = z^n - 1`.

* N. G. de Bruijn and T. A. Springer proved the general Szegő-composition inequality
  `M(ΛP) ≤ M(Λ) * M(P)` (1948); the derivative inequality is its Corollary, with
  `Λₙ(z) = n * z * (1 + z)^(n-1)`, `M(Λₙ) = n`, `Λₙ P = z * P'`.
  K. Mahler proved the derivative inequality later (1961); it is usually attributed to him.
  See I. E. Pritsker, "Polynomial inequalities, Mahler's measure, and multipliers",
  in *Number Theory and Polynomials* (LMS Lecture Notes 352, 2008), §1, Theorem 1.1
  and Corollary 1.2.
* The reference `doi:10.1112/blms/bdp104` cited in `research/mahler-fejer-root-escape/PROOF.md`
  is NOT the general theorem: it is "On Mahler measures of a selfinversive polynomial and
  its derivative", *Bull. London Math. Soc.* 42 (2010), 195–209 — a special case for
  self-inversive polynomials. It does not establish the general inequality.
* The proof sketch "symmetric-function comparison `ẽₖ = ((n-k)/n) * eₖ` plus root
  majorization" is correct as far as it goes, but the symmetric-function comparison alone
  does NOT give the sharp constant: it bounds `∏ max(1, |wⱼ|)` by `∏ (1 + |wⱼ|)`, which
  loses a factor up to `2^n`. The sharp constant lives entirely in the majorization step,
  i.e. in the theorem that the critical points of `Q` are majorized by its zeros
  (G. Schmeisser; see also the D-companion-matrix proof of that majorization).
  That majorization is NOT in Mathlib, and neither is the alternative route,
  the subharmonic maximum-principle argument sketched in §6 of the note
  (Mathlib has no subharmonic-function API). What Mathlib DOES have and is used here:
  the Jensen/root formula for Mahler measure, Gauss–Lucas, and the Mahler coefficient
  bound (`‖aₖ‖ ≤ C(n,k) * M(Q)`).

## What this file proves

The weak bound `M(Q') ≤ deg Q * 2 ^ (deg Q) * M(Q)`, proved from the coefficient bound
plus Landau's estimate `M(Q') ≤ ∑ ‖coeffs of Q'‖`. This is a stepping stone only: it is
NOT a substitute for the sharp inequality. The downstream reversal/derivative contract
(`M(Tₙ Q) ≤ M(Q)` for `Tₙ Q = Q - z * Q' / n`, used in §1 of the note) needs the sharp
constant `n`, because any constant slack would be raised to the number of elimination
steps, which grows with the truncation and so cannot be absorbed into the `O(1)` term
of the root-escape estimate (3). Do not weaken the target statement on the basis of
this file.

## Exact obstruction to the sharp form

To get `M(Q') ≤ n * M(Q)` one still needs, in Lean, one of:
(a) Schmeisser majorization of critical points (partial products of sorted critical-point
    moduli bounded by those of the zeros), from which the root formula gives the result;
    its known proofs go through companion matrices / Grace–Walsh–Szegő, none in Mathlib;
(b) the subharmonic maximum-principle argument of §6 (log `M(Q')` subharmonic in the
    reflected-root parameters, maximum on the boundary where Gauss–Lucas applies);
    needs subharmonic functions + maximum principle, none in Mathlib;
(c) the de Bruijn–Springer inequality `M(ΛP) ≤ M(Λ) * M(P)` for general `Λ`, which
    subsumes (b) in difficulty.
Gauss–Lucas alone does not imply the counting/majorization: it only places each
critical point in the convex hull of the zeros, which does not control the product
`∏ max(1, |wⱼ|)` against `∏ max(1, |zᵢ|)`.
-/

@[expose] public section

open Polynomial

namespace Erdos517

/-- **Weak Mahler derivative bound.** For any complex polynomial `Q`, the Mahler measure
of its derivative is at most `deg Q * 2 ^ (deg Q)` times the Mahler measure of `Q`.
This is proved from the Mahler coefficient bound and Landau's estimate; the sharp
constant is `deg Q` (see the module docstring), and this weak form is a stepping stone
only — it does not discharge the sharp inequality the Biernacki route needs. -/
theorem mahlerMeasure_derivative_le_weak (Q : ℂ[X]) :
    Q.derivative.mahlerMeasure
      ≤ (Q.natDegree : ℝ) * 2 ^ Q.natDegree * Q.mahlerMeasure := by
  classical
  set n := Q.natDegree with hn
  -- Landau's estimate: `M(Q') ≤ ∑ ‖coeffs of Q'‖`.
  have hsum : Q.derivative.mahlerMeasure
      ≤ ∑ k ∈ Q.derivative.support, ‖Q.derivative.coeff k‖ := by
    have h := Polynomial.mahlerMeasure_le_sum_norm_coeff Q.derivative
    rwa [Polynomial.sum_def] at h
  -- The support of `Q'` lies in `range n`: if `Q'.coeff k ≠ 0` then `Q.coeff (k+1) ≠ 0`,
  -- so `k + 1 ≤ natDegree Q = n`.
  have hsupp : Q.derivative.support ⊆ Finset.range n := by
    intro k hk
    rw [Polynomial.mem_support_iff, Polynomial.coeff_derivative] at hk
    have hck : Q.coeff (k + 1) ≠ 0 := by
      intro h0
      rw [h0] at hk
      simp at hk
    have hle : k + 1 ≤ n := Polynomial.le_natDegree_of_ne_zero hck
    exact Finset.mem_range.mpr (by omega)
  -- The binomial tail sums to `2 ^ n - 1`.
  have hchoose : (∑ k ∈ Finset.range n, (n.choose (k + 1) : ℝ)) ≤ 2 ^ n := by
    have h1 : (∑ k ∈ Finset.range n, (n.choose (k + 1) : ℝ))
        = (∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ)) - 1 := by
      rw [Finset.sum_range_succ']
      simp
    have h2 : (∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ)) = 2 ^ n := by
      rw [← Nat.cast_sum, Nat.sum_range_choose]
      norm_cast
    rw [h1, h2]
    exact sub_le_self _ zero_le_one
  calc Q.derivative.mahlerMeasure
      ≤ ∑ k ∈ Q.derivative.support, ‖Q.derivative.coeff k‖ := hsum
    _ ≤ ∑ k ∈ Finset.range n, ‖Q.derivative.coeff k‖ :=
        Finset.sum_le_sum_of_subset_of_nonneg hsupp (fun k _ _ ↦ norm_nonneg _)
    _ = ∑ k ∈ Finset.range n, (k + 1 : ℝ) * ‖Q.coeff (k + 1)‖ := by
        apply Finset.sum_congr rfl
        intro k _
        rw [Polynomial.coeff_derivative, norm_mul]
        rw [show ((k : ℂ) + 1) = ((k + 1 : ℕ) : ℂ) by push_cast; ring]
        rw [show ‖((k + 1 : ℕ) : ℂ)‖ = ((k + 1 : ℕ) : ℝ) by simp only [Complex.norm_natCast]]
        push_cast
        ring
    _ ≤ ∑ k ∈ Finset.range n, (n : ℝ) * (n.choose (k + 1) : ℝ) * Q.mahlerMeasure := by
        apply Finset.sum_le_sum
        intro k hk
        have hk1 : (k : ℝ) + 1 ≤ n := by
          have hkm : k < n := Finset.mem_range.mp hk
          exact_mod_cast (by omega : k + 1 ≤ n)
        have hcoeff := Polynomial.norm_coeff_le_choose_mul_mahlerMeasure (k + 1) Q
        calc (k + 1 : ℝ) * ‖Q.coeff (k + 1)‖
            ≤ (k + 1 : ℝ) * ((n.choose (k + 1) : ℝ) * Q.mahlerMeasure) :=
              mul_le_mul_of_nonneg_left hcoeff (by positivity)
          _ = ((k + 1 : ℝ) * (n.choose (k + 1) : ℝ)) * Q.mahlerMeasure := by ring
          _ ≤ ((n : ℝ) * (n.choose (k + 1) : ℝ)) * Q.mahlerMeasure := by
              apply mul_le_mul_of_nonneg_right _ Q.mahlerMeasure_nonneg
              exact mul_le_mul_of_nonneg_right hk1 (Nat.cast_nonneg _)
    _ = (n : ℝ) * (∑ k ∈ Finset.range n, (n.choose (k + 1) : ℝ)) * Q.mahlerMeasure := by
        rw [Finset.mul_sum, Finset.sum_mul]
    _ ≤ (n : ℝ) * 2 ^ n * Q.mahlerMeasure := by
        apply mul_le_mul_of_nonneg_right _ Q.mahlerMeasure_nonneg
        exact mul_le_mul_of_nonneg_left hchoose (Nat.cast_nonneg _)

#print axioms Erdos517.mahlerMeasure_derivative_le_weak

end Erdos517
