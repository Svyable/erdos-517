module

public import Mathlib.Analysis.Meromorphic.FactorizedRational
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# Entire functions with finitely many zeros

An entire function `g` that is not identically zero and has only finitely many zeros can be
written as `g = P · exp q` with `P` a nonzero polynomial and `q` entire. Moreover `‖P z‖ ≥ 1`
outside a disc.
-/

@[expose] public section

open Polynomial Filter Topology Set

namespace Erdos517.Polya

/-- A nowhere-vanishing entire function has an entire logarithm. -/
theorem exists_exp_eq {h : ℂ → ℂ} (hh : Differentiable ℂ h) (h0 : ∀ z, h z ≠ 0) :
    ∃ q : ℂ → ℂ, Differentiable ℂ q ∧ ∀ z, h z = Complex.exp (q z) := by
  have hA : ∀ z, AnalyticAt ℂ h z := fun z => hh.analyticAt z
  have hd : Differentiable ℂ (deriv h) := fun z => ((hA z).deriv).differentiableAt
  have hk : Differentiable ℂ (fun z => deriv h z / h z) := hd.div hh h0
  obtain ⟨F, hF0, hF⟩ := hk.isExactOn_univ.with_val_at 0 (Complex.log (h 0))
  have hFd : Differentiable ℂ F := fun z => (hF z (mem_univ z)).differentiableAt
  set φ : ℂ → ℂ := fun z => h z * Complex.exp (-F z)
  have hφd : ∀ z, HasDerivAt φ 0 z := by
    intro z
    have h1 := (hh z).hasDerivAt.mul ((hF z (mem_univ z)).neg.cexp)
    convert h1 using 1
    field_simp [h0 z]
    ring
  have hφ : Differentiable ℂ φ := fun z => (hφd z).differentiableAt
  have hconst : ∀ z, φ z = φ 0 := fun z =>
    is_const_of_deriv_eq_zero hφ (fun z => (hφd z).deriv) z 0
  have hφ0 : φ 0 = 1 := by
    simp only [φ, hF0, Complex.exp_neg, Complex.exp_log (h0 0)]
    exact mul_inv_cancel₀ (h0 0)
  refine ⟨F, hFd, fun z => ?_⟩
  have := hconst z
  rw [hφ0] at this
  simp only [φ, Complex.exp_neg] at this
  have he : Complex.exp (F z) ≠ 0 := Complex.exp_ne_zero _
  field_simp at this
  exact this

/-- The polynomial `∏_{u ∈ S} (X - u)^{m u}` has norm at least `1` far from its roots. -/
theorem one_le_norm_eval_prod (S : Finset ℂ) (m : ℂ → ℕ) {z : ℂ}
    (hz : 1 + ∑ u ∈ S, ‖u‖ ≤ ‖z‖) :
    1 ≤ ‖(∏ u ∈ S, (X - C u) ^ m u).eval z‖ := by
  rw [eval_prod, norm_prod]
  refine Finset.one_le_prod₀ fun u hu => ?_
  rw [eval_pow, norm_pow]
  refine one_le_pow₀ ?_
  simp only [eval_sub, eval_X, eval_C]
  have h1 : ‖u‖ ≤ ∑ v ∈ S, ‖v‖ :=
    Finset.single_le_sum (f := fun v => ‖v‖) (fun v _ => norm_nonneg v) hu
  have h2 := norm_sub_norm_le z u
  linarith

/-- An entire function that is not identically zero and has finitely many zeros is a polynomial
times the exponential of an entire function. -/
theorem exists_poly_mul_exp {g : ℂ → ℂ} (hg : Differentiable ℂ g) (hne : ∃ z, g z ≠ 0)
    (hfin : {z | g z = 0}.Finite) :
    ∃ (P : ℂ[X]) (q : ℂ → ℂ), Differentiable ℂ q ∧
      (∃ R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → 1 ≤ ‖P.eval z‖) ∧
      ∀ z, g z = P.eval z * Complex.exp (q z) := by
  have hA : AnalyticOnNhd ℂ g univ := fun z _ => hg.analyticAt z
  set D := MeromorphicOn.divisor g univ with hD
  have h₂ : ∀ u : (univ : Set ℂ), meromorphicOrderAt g u ≠ ⊤ := by
    intro u htop
    rw [meromorphicOrderAt_eq_top_iff] at htop
    have := hA.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ
      (mem_univ (u : ℂ)) htop.frequently
    obtain ⟨z, hz⟩ := hne
    exact hz (this (mem_univ z))
  have hsupp : D.support ⊆ {z | g z = 0} := by
    intro u hu
    by_contra hgu
    apply hu
    rw [hD, MeromorphicOn.AnalyticOnNhd.divisor_apply hA (mem_univ u)]
    have : analyticOrderAt g u = 0 := analyticOrderAt_eq_zero.mpr (Or.inr hgu)
    simp [this]
  have h₃ : D.support.Finite := hfin.subset hsupp
  obtain ⟨h, hhA, hh0, hEq⟩ := hA.meromorphicOn.extract_zeros_poles h₂ h₃
  have hDnn : ∀ u, 0 ≤ D u := fun u => MeromorphicOn.AnalyticOnNhd.divisor_nonneg hA u
  set S := h₃.toFinset
  set P : ℂ[X] := ∏ u ∈ S, (X - C u) ^ (D u).toNat
  have hPeval : ∀ x, P.eval x = ∏ᶠ u, (x - u) ^ D u := by
    intro x
    rw [finprod_eq_prod_of_mulSupport_subset (s := S)]
    · simp only [P, eval_prod, eval_pow, eval_sub, eval_X, eval_C]
      refine Finset.prod_congr rfl fun u _ => ?_
      rw [← zpow_natCast, Int.toNat_of_nonneg (hDnn u)]
    · intro u hu
      simp only [S, Finite.coe_toFinset, Function.mem_support]
      intro h0
      apply hu
      simp [h0]
  have hhd : Differentiable ℂ h := fun z => (hhA z (mem_univ z)).differentiableAt
  -- `g = P h` everywhere, by the identity theorem.
  have hgPh : ∀ z, g z = P.eval z * h z := by
    have hAF : AnalyticOnNhd ℂ (fun z => P.eval z * h z) univ := fun z _ =>
      (P.differentiable.mul hhd).analyticAt z
    have hcd : ∀ᶠ z in codiscreteWithin univ, g z = P.eval z * h z := by
      filter_upwards [hEq] with z hz
      rw [hz, Function.FactorizedRational.finprod_eq_fun h₃]
      simp [hPeval, smul_eq_mul]
    intro z
    refine hA.eqOn_of_preconnected_of_frequently_eq hAF isPreconnected_univ (mem_univ z) ?_
      (mem_univ z)
    rw [Filter.Eventually, mem_codiscreteWithin_iff_forall_mem_nhdsNE] at hcd
    have := hcd z (mem_univ z)
    simp only [compl_univ, union_empty] at this
    exact (Filter.Eventually.frequently this)
  obtain ⟨q, hq, hhq⟩ := exists_exp_eq hhd fun z => hh0 ⟨z, mem_univ z⟩
  refine ⟨P, q, hq, ⟨1 + ∑ u ∈ S, ‖u‖, fun z hz => one_le_norm_eval_prod S _ hz⟩, fun z => ?_⟩
  rw [hgPh, hhq]

end Erdos517.Polya
