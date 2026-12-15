module
/- Mahler measure API for the Biernacki route to the finite-order Fejér variant of
Erdős 517, plus the elimination estimate (1) and the tail constant `C_m`.

**Step 0 pinning (verified against the pinned Mathlib, rev `065356127b1d`,
`leanprover/lean4:v4.35.0-rc2`).** Mathlib's `Polynomial.mahlerMeasure` is the
circle-mean definition: `logMahlerMeasure p = circleAverage (fun x ↦ log ‖eval x p‖) 0 1`
and `mahlerMeasure p = if p ≠ 0 then exp p.logMahlerMeasure else 0`
(`Mathlib/Analysis/Polynomial/MahlerMeasure.lean`). The root formula is
`mahlerMeasure_eq_leadingCoeff_mul_prod_roots`:
`p.mahlerMeasure = ‖p.leadingCoeff‖ * ∏_{α ∈ p.roots} max 1 ‖α‖`.
Also available: `mahlerMeasure_mul`, `mahlerMeasure_X_sub_C` (`= max 1 ‖z‖`),
Landau's inequality `mahlerMeasure_le_sqrt_sum_sq_norm_coeff`, and the Mignotte bound
`norm_coeff_le_choose_mul_mahlerMeasure`. Jensen's formula for polynomials is
`AnalyticOnNhd.circleAverage_log_norm` (`Mathlib/Analysis/Complex/JensenFormula.lean`,
*not* `Analytic/JensenFormula.lean`), applied to `AnalyticOnNhd.eval_polynomial`.

**Obstruction (documented, not proved).** Estimate (1) is proved here only
*conditionally* on the one-step contraction `M (elimStep Q n) ≤ M Q`
(`mahlerMeasure_ge_of_contraction`). The contraction reduces, via the reversal
route, to the Mahler derivative inequality `M (Q') ≤ deg Q * M Q`, which is **not**
in Mathlib and needs a counting lemma / subharmonic / winding-number argument whose
machinery Mathlib lacks (no Gauss–Lucas, no subharmonic functions, no Rouché or
argument principle — all verified absent). That contraction is the exact remaining
interface for a follow-up burner (M4).

**Interface for the root-escape burner (M4).**
- `circleAverage_log_norm_polynomial`: Jensen for polynomials.
- `mahlerMeasure_reverse`, `mahlerMeasure_X_pow_mul`: reversal / monomial invariance.
- `logMahlerMeasure_comp_C_mul_X`, `logMahlerMeasure_comp_C_mul_X_of_trailing`:
  scaled log-Mahler in the two forms used in the note (§2).
- `mahlerMeasure_ge_of_contraction`: estimate (1), conditional on the contraction.
- `tailConstant`, `tailConstant_nonneg`, `sum_neg_log_one_sub_le`: the tail constant
  `C_m` and the tail-sum bound feeding estimate (1).
-/
public import Mathlib.Analysis.Polynomial.MahlerMeasure
public import Mathlib.Analysis.Complex.JensenFormula
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.PosLog
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Degree.TrailingDegree
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Topology.Algebra.InfiniteSum.Order

@[expose] public section

open Polynomial

namespace Erdos517

/-! ### Small multiset helpers -/

theorem multiset_prod_ne_zero {α : Type*} [CommMonoidWithZero α] [NoZeroDivisors α]
    [Nontrivial α] {s : Multiset α} (h : ∀ x ∈ s, x ≠ 0) : s.prod ≠ 0 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.prod_cons]
    exact mul_ne_zero (h a (by simp)) (ih (fun x hx ↦ h x (by simp [hx])))

theorem log_prod_multiset {s : Multiset ℝ} (hs : ∀ x ∈ s, x ≠ 0) :
    Real.log s.prod = (s.map Real.log).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.prod_cons, Multiset.map_cons, Multiset.sum_cons,
      Real.log_mul (hs a (by simp))
        (multiset_prod_ne_zero (fun x hx ↦ hs x (by simp [hx]))),
      ih (fun x hx ↦ hs x (by simp [hx]))]

theorem norm_prod_multiset (s : Multiset ℂ) : ‖s.prod‖ = (s.map (‖·‖)).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp [Multiset.prod_cons, Multiset.map_cons, ih]

theorem sum_add_multiset {a b : Multiset ℝ} : (a + b).sum = a.sum + b.sum := by
  induction a using Multiset.induction_on with
  | empty => simp
  | cons x a ih =>
    rw [Multiset.cons_add, Multiset.sum_cons, ih, Multiset.sum_cons]
    ring

theorem nsmul_singleton_multiset (n : ℕ) (a : ℂ) :
    n • ({a} : Multiset ℂ) = Multiset.replicate n a := by
  induction n with
  | zero => simp
  | succ n ih => rw [succ_nsmul, ih, Multiset.replicate_succ, add_comm,
    Multiset.singleton_add]

/-! ### Jensen for polynomials (Step 0) -/

/-- Jensen's formula specialized to a polynomial, from
`AnalyticOnNhd.circleAverage_log_norm`. -/
theorem circleAverage_log_norm_polynomial (p : ℂ[X]) (hp0 : p.eval 0 ≠ 0) {R : ℝ}
    (hR : R ≠ 0) :
    Real.circleAverage (fun z ↦ Real.log ‖p.eval z‖) 0 R
      = ∑ᶠ u, MeromorphicOn.divisor (fun z ↦ p.eval z)
          (Metric.closedBall (0 : ℂ) |R|) u
          * Real.log (R * ‖(0 : ℂ) - u‖⁻¹) + Real.log ‖p.eval 0‖ :=
  AnalyticOnNhd.circleAverage_log_norm hR
    ((AnalyticOnNhd.eval_polynomial p).mono (Set.subset_univ _)) hp0

/-! ### A `posLog` division identity -/

/-- `log⁺ (a / r) = log a + log⁺ (r / a) - log r` for positive `a, r`. -/
theorem posLog_div {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    Real.posLog (a / r) = Real.log a + Real.posLog (r / a) - Real.log r := by
  have h1 : Real.posLog (a / r) = max 0 (Real.log a - Real.log r) := by
    unfold Real.posLog
    rw [Real.log_div (ne_of_gt ha) (ne_of_gt hr)]
  have h2 : Real.posLog (r / a) = max 0 (Real.log r - Real.log a) := by
    unfold Real.posLog
    rw [Real.log_div (ne_of_gt hr) (ne_of_gt ha)]
  rw [h1, h2]
  rcases le_total (Real.log a) (Real.log r) with h | h
  · rw [max_eq_right (by linarith : (0 : ℝ) ≤ Real.log r - Real.log a),
      max_eq_left (by linarith : Real.log a - Real.log r ≤ 0)]
    ring
  · rw [max_eq_left (by linarith : Real.log r - Real.log a ≤ 0),
      max_eq_right (by linarith : (0 : ℝ) ≤ Real.log a - Real.log r)]
    ring

/-! ### Monomial invariance -/

theorem logMahlerMeasure_X_pow (n : ℕ) : (X ^ n : ℂ[X]).logMahlerMeasure = 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Polynomial.logMahlerMeasure_mul_eq_add_logMahlerMeasure
      (mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero) Polynomial.X_ne_zero)]
    simp [ih]

theorem mahlerMeasure_X_pow (n : ℕ) : (X ^ n : ℂ[X]).mahlerMeasure = 1 := by
  have hpos : (0 : ℝ) < (X ^ n : ℂ[X]).mahlerMeasure :=
    Polynomial.mahlerMeasure_pos_of_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero)
  have h : Real.log (X ^ n : ℂ[X]).mahlerMeasure = 0 := by
    rw [← Polynomial.logMahlerMeasure_eq_log_MahlerMeasure, logMahlerMeasure_X_pow]
  rw [← Real.exp_log hpos, h, Real.exp_zero]

theorem mahlerMeasure_X_pow_mul (n : ℕ) (p : ℂ[X]) :
    (X ^ n * p).mahlerMeasure = p.mahlerMeasure := by
  rw [Polynomial.mahlerMeasure_mul, mahlerMeasure_X_pow, one_mul]

theorem logMahlerMeasure_X_pow_mul (n : ℕ) (p : ℂ[X]) (hp : p ≠ 0) :
    (X ^ n * p).logMahlerMeasure = p.logMahlerMeasure := by
  rw [Polynomial.logMahlerMeasure_mul_eq_add_logMahlerMeasure
    (mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero) hp),
    logMahlerMeasure_X_pow, zero_add]

/-! ### Reversal invariance -/

theorem reverse_X_sub_C (α : ℂ) : (X - C α).reverse = 1 - C α * X := by
  ext n
  simp only [Polynomial.coeff_reverse, Polynomial.natDegree_X_sub_C]
  rcases n with _ | _ | n
  · rw [Polynomial.revAt_zero]
    simp
  · have hr : revAt 1 1 = 0 := Polynomial.revAt_le le_rfl
    rw [hr]
    simp [Polynomial.coeff_one]
  · have hr : revAt 1 (n + 2) = n + 2 :=
      Polynomial.revAt_eq_self_of_lt (by omega)
    rw [hr]
    simp [Polynomial.coeff_X, Polynomial.coeff_one]

theorem mahlerMeasure_reverse_X_sub_C (α : ℂ) :
    (X - C α).reverse.mahlerMeasure = max 1 ‖α‖ := by
  rcases eq_or_ne α 0 with rfl | hα
  · rw [reverse_X_sub_C]
    simp
  · rw [reverse_X_sub_C]
    have h : (1 : ℂ[X]) - C α * X = C (-α) * X + C 1 := by
      simp only [map_neg, map_one]
      ring
    rw [h, Polynomial.mahlerMeasure_C_mul_X_add_C (neg_ne_zero.mpr hα) 1]
    simp [norm_neg, max_comm]

theorem reverse_multiset_prod (s : Multiset ℂ[X]) :
    s.prod.reverse = (s.map Polynomial.reverse).prod := by
  induction s using Multiset.induction_on with
  | empty =>
    show (1 : ℂ[X]).reverse = 1
    rw [show (1 : ℂ[X]) = C 1 from (map_one C).symm, Polynomial.reverse_C, map_one]
  | cons a s ih =>
    rw [Multiset.prod_cons, Multiset.map_cons, Multiset.prod_cons,
      Polynomial.reverse_mul_of_domain, ih]

/-- The Mahler measure is invariant under polynomial reversal. -/
theorem mahlerMeasure_reverse (p : ℂ[X]) : p.reverse.mahlerMeasure = p.mahlerMeasure := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp
  · rw [(IsAlgClosed.splits p).eq_prod_roots, Polynomial.reverse_mul_of_domain,
      Polynomial.reverse_C, reverse_multiset_prod,
      Polynomial.mahlerMeasure_mul, Polynomial.mahlerMeasure_mul,
      Polynomial.prod_mahlerMeasure_eq_mahlerMeasure_prod,
      Polynomial.prod_mahlerMeasure_eq_mahlerMeasure_prod]
    congr 1
    rw [Multiset.map_map, Multiset.map_map, Multiset.map_map]
    congr 1
    congr 1
    funext α
    show (X - C α).reverse.mahlerMeasure = (X - C α).mahlerMeasure
    rw [mahlerMeasure_reverse_X_sub_C, Polynomial.mahlerMeasure_X_sub_C]

/-! ### Scaled log-Mahler measure -/

theorem comp_multiset_prod (s : Multiset ℂ[X]) (q : ℂ[X]) :
    (s.prod.comp q) = (s.map (fun p ↦ p.comp q)).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.prod_cons, Multiset.map_cons, Multiset.prod_cons, Polynomial.mul_comp, ih]

theorem logMahlerMeasure_prod {s : Multiset ℂ[X]} (hs : s.prod ≠ 0) :
    s.prod.logMahlerMeasure = (s.map Polynomial.logMahlerMeasure).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.prod_cons, Multiset.map_cons, Multiset.sum_cons]
    have ha : a ≠ 0 := by
      intro h
      rw [h, Multiset.prod_cons, zero_mul] at hs
      exact hs rfl
    have hs' : s.prod ≠ 0 := by
      intro h
      rw [Multiset.prod_cons, h, mul_zero] at hs
      exact hs rfl
    rw [Polynomial.logMahlerMeasure_mul_eq_add_logMahlerMeasure
      (mul_ne_zero ha hs'), ih hs']

/-- Scaled log-Mahler measure, form (a): the leading-coefficient form.
`log M (p (rX)) = log ‖lc p‖ + deg p * log r + ∑_{α ∈ roots p} log⁺ (‖α‖ / r)`. -/
theorem logMahlerMeasure_comp_C_mul_X (p : ℂ[X]) {r : ℝ} (hr : 0 < r) :
    (p.comp (C (r : ℂ) * X)).logMahlerMeasure
      = Real.log ‖p.leadingCoeff‖ + (p.natDegree : ℝ) * Real.log r
        + (p.roots.map (fun a ↦ Real.posLog (‖a‖ / r))).sum := by
  have hrC : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  by_cases hp : p = 0
  · subst hp
    simp
  · have hfactor : p = C p.leadingCoeff * (p.roots.map (fun α ↦ X - C α)).prod :=
      (IsAlgClosed.splits p).eq_prod_roots
    have hfac : ∀ α : ℂ, (X - C α).comp (C (r : ℂ) * X)
        = C (r : ℂ) * (X - C (α / (r : ℂ))) := by
      intro α
      rw [Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp, mul_sub,
        ← Polynomial.C_mul]
      congr 1
      rw [show (r : ℂ) * (α / (r : ℂ)) = α by field_simp]
    have hfactor_log : ∀ α : ℂ, (C (r : ℂ) * (X - C (α / (r : ℂ)))).logMahlerMeasure
        = Real.log r + Real.posLog (‖α‖ / r) := by
      intro α
      rw [Polynomial.logMahlerMeasure_C_mul hrC (Polynomial.X_sub_C_ne_zero _),
        Polynomial.logMahlerMeasure_X_sub_C]
      congr 1
      · simp [abs_of_pos hr]
      · simp [abs_of_pos hr]
    have hcomp : (p.comp (C (r : ℂ) * X))
        = C p.leadingCoeff
          * (p.roots.map (fun α ↦ C (r : ℂ) * (X - C (α / (r : ℂ))))).prod := by
      conv_lhs => rw [hfactor]
      rw [Polynomial.mul_comp, Polynomial.C_comp, comp_multiset_prod]
      congr 1
      congr 1
      rw [Multiset.map_map]
      exact Multiset.map_congr rfl (fun α _ ↦ hfac α)
    have hfac_ne : ∀ α : ℂ, (C (r : ℂ) * (X - C (α / (r : ℂ)))) ≠ 0 :=
      fun α ↦ mul_ne_zero (fun hc ↦ hrC (Polynomial.C_eq_zero.mp hc))
        (Polynomial.X_sub_C_ne_zero _)
    have hprod_ne :
        (p.roots.map (fun α ↦ C (r : ℂ) * (X - C (α / (r : ℂ))))).prod ≠ 0 :=
      multiset_prod_ne_zero (fun y hy ↦ by
        rw [Multiset.mem_map] at hy
        obtain ⟨α, _, rfl⟩ := hy
        exact hfac_ne α)
    have hC_ne : C p.leadingCoeff ≠ 0 := by
      have h : p.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp
      exact fun hc ↦ h (Polynomial.C_eq_zero.mp hc)
    rw [hcomp,
      Polynomial.logMahlerMeasure_mul_eq_add_logMahlerMeasure (mul_ne_zero hC_ne hprod_ne),
      Polynomial.logMahlerMeasure_const, logMahlerMeasure_prod hprod_ne]
    have hsum : (p.roots.map (fun α ↦ C (r : ℂ) * (X - C (α / (r : ℂ))))).map
          Polynomial.logMahlerMeasure
        = p.roots.map (fun α ↦ Real.log r + Real.posLog (‖α‖ / r)) := by
      rw [Multiset.map_map]
      exact Multiset.map_congr rfl (fun α _ ↦ hfactor_log α)
    rw [hsum, Multiset.sum_map_add]
    have hconst : (p.roots.map (fun _ ↦ Real.log r)).sum
        = (p.roots.card : ℝ) * Real.log r := by
      rw [show (fun _ ↦ Real.log r) = Function.const ℂ (Real.log r) from rfl,
        Multiset.map_const, Multiset.sum_replicate, nsmul_eq_mul]
    rw [hconst, Polynomial.splits_iff_card_roots.mp (IsAlgClosed.splits p)]
    ring

/-- Scaled log-Mahler measure, form (b) (§2 form): the trailing-coefficient form.
`log M (p (rX)) = log ‖tc p‖ + tdeg p * log r + ∑_{α ∈ roots p} log⁺ (r / ‖α‖)`. -/
theorem logMahlerMeasure_comp_C_mul_X_of_trailing (p : ℂ[X]) (hp : p ≠ 0) {r : ℝ}
    (hr : 0 < r) :
    (p.comp (C (r : ℂ) * X)).logMahlerMeasure
      = Real.log ‖p.trailingCoeff‖ + (p.natTrailingDegree : ℝ) * Real.log r
        + (p.roots.map (fun a ↦ Real.posLog (r / ‖a‖))).sum := by
  have hrC : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  set s := p.natTrailingDegree with hs_def
  obtain ⟨q, hq⟩ : ∃ q : ℂ[X], p = X ^ s * q := by
    have hdvd : X ^ s ∣ p := by
      rw [Polynomial.X_pow_dvd_iff]
      intro d hd
      exact Polynomial.coeff_eq_zero_of_lt_natTrailingDegree (by
        rw [← hs_def]; exact hd)
    obtain ⟨q, hq⟩ := hdvd
    exact ⟨q, hq⟩
  have hq0 : q ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hq
    exact hp hq
  have hqcoeff : q.coeff 0 ≠ 0 := by
    intro h
    have h1 : 1 ≤ q.rootMultiplicity 0 := by
      rw [Polynomial.le_rootMultiplicity_iff hq0, pow_one, map_zero, sub_zero,
        Polynomial.X_dvd_iff]
      exact h
    have h2 : 1 ≤ q.natTrailingDegree := by
      rw [← Polynomial.rootMultiplicity_eq_natTrailingDegree']
      exact h1
    have h3 : p.natTrailingDegree = s + q.natTrailingDegree := by
      rw [hq, Polynomial.natTrailingDegree_mul (pow_ne_zero _ Polynomial.X_ne_zero) hq0,
        Polynomial.natTrailingDegree_X_pow]
    omega
  have hne : ∀ β ∈ q.roots, β ≠ 0 := by
    intro β hβ hβ0
    subst hβ0
    rw [Polynomial.mem_roots hq0] at hβ
    exact hqcoeff ((Polynomial.coeff_zero_eq_eval_zero q).trans hβ)
  have htrail : p.trailingCoeff = q.coeff 0 := by
    show p.coeff p.natTrailingDegree = q.coeff 0
    rw [← hs_def, hq]
    simpa using Polynomial.coeff_X_pow_mul (p := q) (n := s) (d := 0)
  have hroots : p.roots = Multiset.replicate s (0 : ℂ) + q.roots := by
    rw [hq, Polynomial.roots_mul
      (mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero) hq0),
      Polynomial.roots_X_pow, nsmul_singleton_multiset]
  have hqcomp_ne : q.comp (C (r : ℂ) * X) ≠ 0 := by
    intro h
    have h0 : (q.comp (C (r : ℂ) * X)).eval 0 = 0 := by rw [h]; simp
    rw [Polynomial.eval_comp] at h0
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, mul_zero] at h0
    exact hqcoeff ((Polynomial.coeff_zero_eq_eval_zero q).trans h0)
  have hcomp : p.comp (C (r : ℂ) * X)
      = C ((r : ℂ) ^ s) * X ^ s * q.comp (C (r : ℂ) * X) := by
    rw [hq, Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.X_comp, mul_pow,
      ← Polynomial.C_pow]
  have hlog : (p.comp (C (r : ℂ) * X)).logMahlerMeasure
      = (s : ℝ) * Real.log r + (q.comp (C (r : ℂ) * X)).logMahlerMeasure := by
    have hne1 : C ((r : ℂ) ^ s) ≠ 0 := by
      have h : (r : ℂ) ^ s ≠ 0 := pow_ne_zero _ hrC
      exact fun hc ↦ h (Polynomial.C_eq_zero.mp hc)
    have hne2 : (X ^ s * q.comp (C (r : ℂ) * X)) ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero) hqcomp_ne
    have hnorm_r : Real.log ‖(r : ℂ)‖ = Real.log r := by simp [abs_of_pos hr]
    rw [hcomp, mul_assoc,
      Polynomial.logMahlerMeasure_mul_eq_add_logMahlerMeasure (mul_ne_zero hne1 hne2),
      Polynomial.logMahlerMeasure_const, logMahlerMeasure_X_pow_mul _ _ hqcomp_ne,
      norm_pow, Real.log_pow, hnorm_r]
  have hcoeff0 : ‖q.coeff 0‖
      = ‖q.leadingCoeff‖ * (q.roots.map (fun β ↦ ‖β‖)).prod := by
    have h1 : q.eval 0 = q.leadingCoeff * (q.roots.map (fun β ↦ -β)).prod := by
      conv_lhs => rw [(IsAlgClosed.splits q).eq_prod_roots]
      rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_multiset_prod,
        Multiset.map_map]
      congr 1
      congr 1
      apply Multiset.map_congr rfl
      intro β _
      simp
    rw [Polynomial.coeff_zero_eq_eval_zero, h1, norm_mul, norm_prod_multiset,
      Multiset.map_map]
    congr 1
    congr 1
    apply Multiset.map_congr rfl
    intro β _
    simp
  have hlog0 : Real.log ‖q.coeff 0‖ = Real.log ‖q.leadingCoeff‖
      + (q.roots.map (fun β ↦ Real.log ‖β‖)).sum := by
    have hlc0 : q.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hq0
    have hs0 : ∀ y ∈ q.roots.map (fun β ↦ ‖β‖), y ≠ 0 := by
      intro y hy
      rw [Multiset.mem_map] at hy
      obtain ⟨β, hβ, rfl⟩ := hy
      exact norm_ne_zero_iff.mpr (hne β hβ)
    have hprod0 : (q.roots.map (fun β ↦ ‖β‖)).prod ≠ 0 := multiset_prod_ne_zero hs0
    rw [hcoeff0, Real.log_mul (by simpa using hlc0) hprod0, log_prod_multiset hs0]
    congr 1
    rw [Multiset.map_map]
    apply congrArg Multiset.sum
    apply Multiset.map_congr rfl
    intro β _
    rfl
  have hqa := logMahlerMeasure_comp_C_mul_X q hr
  have hsum_div : (q.roots.map (fun β ↦ Real.posLog (‖β‖ / r))).sum
      = (q.roots.map (fun β ↦ Real.log ‖β‖)).sum
        + (q.roots.map (fun β ↦ Real.posLog (r / ‖β‖))).sum
        - (q.roots.card : ℝ) * Real.log r := by
    have hmap : q.roots.map (fun β ↦ Real.posLog (‖β‖ / r))
        = q.roots.map
          (fun β ↦ (Real.log ‖β‖ + Real.posLog (r / ‖β‖)) + (- Real.log r)) := by
      apply Multiset.map_congr rfl
      intro β hβ
      rw [posLog_div (norm_pos_iff.mpr (hne β hβ)) hr]
      ring
    rw [hmap, Multiset.sum_map_add, Multiset.sum_map_add]
    have hconst : (q.roots.map (fun _ ↦ -Real.log r)).sum
        = (q.roots.card : ℝ) * (- Real.log r) := by
      rw [show (fun _ ↦ -Real.log r) = Function.const ℂ (-Real.log r) from rfl,
        Multiset.map_const, Multiset.sum_replicate, nsmul_eq_mul]
    rw [hconst]
    ring
  have hsum_r : (p.roots.map (fun a ↦ Real.posLog (r / ‖a‖))).sum
      = (q.roots.map (fun β ↦ Real.posLog (r / ‖β‖))).sum := by
    rw [hroots, Multiset.map_add]
    have h0 : ((Multiset.replicate s (0 : ℂ)).map
        (fun a ↦ Real.posLog (r / ‖a‖))).sum = 0 := by
      rw [Multiset.map_replicate]
      have hf0 : Real.posLog (r / ‖(0 : ℂ)‖) = 0 := by simp [Real.posLog]
      rw [hf0, Multiset.sum_replicate, smul_zero]
    rw [sum_add_multiset, h0, zero_add]
  have hcardq : q.roots.card = q.natDegree :=
    Polynomial.splits_iff_card_roots.mp (IsAlgClosed.splits q)
  rw [hlog, hqa, hsum_div, hsum_r, htrail, hlog0, hcardq]
  ring

/-! ### Tail estimates and the tail constant `C_m` -/

theorem neg_log_one_sub_le {x : ℝ} (_hx0 : 0 ≤ x) (hx : x ≤ 1 / 2) :
    -Real.log (1 - x) ≤ x + 2 * x ^ 2 := by
  have h1x : (0 : ℝ) < 1 - x := by linarith
  have hbound : (1 : ℝ) / (1 - x) ≤ 1 + x + 2 * x ^ 2 := by
    rw [div_le_iff₀ h1x]
    have h : (0 : ℝ) ≤ x ^ 2 * (1 - 2 * x) :=
      mul_nonneg (sq_nonneg x) (by linarith)
    nlinarith [h]
  have hlog : Real.log (1 / (1 - x)) ≤ 1 / (1 - x) - 1 :=
    Real.log_le_sub_one_of_pos (one_div_pos.mpr h1x)
  have hneg : -Real.log (1 - x) = Real.log (1 / (1 - x)) := by
    rw [Real.log_div one_ne_zero (ne_of_gt h1x), Real.log_one, zero_sub]
  rw [hneg]
  linarith [hlog, hbound]

theorem le_neg_log_one_sub {x : ℝ} (_hx0 : 0 ≤ x) (hx : x < 1) :
    x ≤ -Real.log (1 - x) := by
  have h1x : (0 : ℝ) < 1 - x := by linarith
  have h : Real.log (1 - x) ≤ (1 - x) - 1 := Real.log_le_sub_one_of_pos h1x
  linarith

theorem summable_tail (m : ℕ) :
    Summable (fun k : ℕ ↦ -Real.log (1 - (m : ℝ) / ((k + m + 1 : ℕ) : ℝ))
      - (m : ℝ) / ((k + m + 1 : ℕ) : ℝ)) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · rw [← summable_nat_add_iff m]
    refine Summable.of_nonneg_of_le
      (f := fun k : ℕ ↦ 2 * (m : ℝ) ^ 2 / ((k + m + m + 1 : ℕ) : ℝ) ^ 2)
      (g := fun k : ℕ ↦ -Real.log (1 - (m : ℝ) / ((k + m + m + 1 : ℕ) : ℝ))
        - (m : ℝ) / ((k + m + m + 1 : ℕ) : ℝ)) ?_ ?_ ?_
    · intro k
      have ht0 : (0 : ℝ) ≤ (m : ℝ) / ((k + m + m + 1 : ℕ) : ℝ) := by positivity
      have ht1 : (m : ℝ) / ((k + m + m + 1 : ℕ) : ℝ) < 1 := by
        rw [div_lt_one (by positivity)]
        have hcast : ((k + m + m + 1 : ℕ) : ℝ)
            = (k : ℝ) + (m : ℝ) + (m : ℝ) + 1 := by push_cast; ring
        rw [hcast]
        have hk0 : (0 : ℝ) ≤ (k : ℝ) := by positivity
        have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
        linarith
      exact sub_nonneg.mpr (le_neg_log_one_sub ht0 ht1)
    · intro k
      show -Real.log (1 - (m : ℝ) / ((k + m + m + 1 : ℕ) : ℝ))
          - (m : ℝ) / ((k + m + m + 1 : ℕ) : ℝ)
        ≤ 2 * (m : ℝ) ^ 2 / ((k + m + m + 1 : ℕ) : ℝ) ^ 2
      have ht0 : (0 : ℝ) ≤ (m : ℝ) / ((k + m + m + 1 : ℕ) : ℝ) := by positivity
      have hth : (m : ℝ) / ((k + m + m + 1 : ℕ) : ℝ) ≤ 1 / 2 := by
        rw [div_le_iff₀ (by positivity)]
        have hcast : ((k + m + m + 1 : ℕ) : ℝ)
            = (k : ℝ) + (m : ℝ) + (m : ℝ) + 1 := by push_cast; ring
        rw [hcast]
        have hk0 : (0 : ℝ) ≤ (k : ℝ) := by positivity
        have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
        linarith
      have h := neg_log_one_sub_le ht0 hth
      have hteq : 2 * ((m : ℝ) / ((k + m + m + 1 : ℕ) : ℝ)) ^ 2
          = 2 * (m : ℝ) ^ 2 / ((k + m + m + 1 : ℕ) : ℝ) ^ 2 := by
        rw [div_pow, ← mul_div_assoc]
      have h2 : -Real.log (1 - (m : ℝ) / ((k + m + m + 1 : ℕ) : ℝ))
            - (m : ℝ) / ((k + m + m + 1 : ℕ) : ℝ)
          ≤ 2 * ((m : ℝ) / ((k + m + m + 1 : ℕ) : ℝ)) ^ 2 := by linarith [h]
      rw [← hteq]
      exact h2
    · have hsum : Summable (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ)) ^ 2) :=
        (Real.summable_one_div_nat_pow (p := 2)).mpr (by norm_num)
      have hshift : Summable (fun k : ℕ ↦ (1 : ℝ) / (((k + (2 * m + 1) : ℕ) : ℝ)) ^ 2) :=
        (summable_nat_add_iff (f := fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ)) ^ 2)
          (2 * m + 1)).mpr hsum
      have hmul := hshift.mul_left (2 * (m : ℝ) ^ 2)
      have heq : (fun k : ℕ ↦ 2 * (m : ℝ) ^ 2 / ((k + m + m + 1 : ℕ) : ℝ) ^ 2)
          = (fun k : ℕ ↦ (2 * (m : ℝ) ^ 2) * (1 / (((k + (2 * m + 1) : ℕ) : ℝ)) ^ 2)) := by
        funext k
        have hcast : ((k + (2 * m + 1) : ℕ) : ℝ) = ((k + m + m + 1 : ℕ) : ℝ) := by
          congr 1
          omega
        rw [hcast, one_div, div_eq_mul_inv]
      rw [heq]
      exact hmul

/-- The tail constant `C_m = ∑'_{k} (-log (1 - m/(k+m+1)) - m/(k+m+1))`. -/
noncomputable def tailConstant (m : ℕ) : ℝ :=
  ∑' k : ℕ, (-Real.log (1 - (m : ℝ) / ((k + m + 1 : ℕ) : ℝ))
    - (m : ℝ) / ((k + m + 1 : ℕ) : ℝ))

theorem tailConstant_nonneg (m : ℕ) : 0 ≤ tailConstant m := by
  show 0 ≤ ∑' k : ℕ, (-Real.log (1 - (m : ℝ) / ((k + m + 1 : ℕ) : ℝ))
    - (m : ℝ) / ((k + m + 1 : ℕ) : ℝ))
  apply tsum_nonneg
  intro k
  have ht0 : (0 : ℝ) ≤ (m : ℝ) / ((k + m + 1 : ℕ) : ℝ) := by positivity
  have ht1 : (m : ℝ) / ((k + m + 1 : ℕ) : ℝ) < 1 := by
    rw [div_lt_one (by positivity)]
    have hcast : ((k + m + 1 : ℕ) : ℝ) = (k : ℝ) + (m : ℝ) + 1 := by push_cast; ring
    rw [hcast]
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := by positivity
    have hm0 : (0 : ℝ) ≤ (m : ℝ) := by positivity
    linarith
  exact sub_nonneg.mpr (le_neg_log_one_sub ht0 ht1)

/-- The tail-sum bound feeding estimate (1): the `∑ -log (1 - m/j)` over a finite
set of indices `> m` is at most `m * ∑ 1/j` plus the tail constant `C_m`. -/
theorem sum_neg_log_one_sub_le (m : ℕ) (E : Finset ℕ) :
    ∑ j ∈ E.filter (fun j ↦ m < j), (-Real.log (1 - (m : ℝ) / (j : ℝ)))
      ≤ (m : ℝ) * ∑ j ∈ E.filter (fun j ↦ m < j), (j : ℝ)⁻¹ + tailConstant m := by
  have hsum : ∀ j : ℕ, m < j →
      -Real.log (1 - (m : ℝ) / (j : ℝ))
        = (m : ℝ) / (j : ℝ) + (-Real.log (1 - (m : ℝ) / ((j - m - 1 + m + 1 : ℕ) : ℝ))
          - (m : ℝ) / ((j - m - 1 + m + 1 : ℕ) : ℝ)) := by
    intro j hj
    have hjm : j - m - 1 + m + 1 = j := by omega
    rw [hjm]
    ring
  have hkey : ∑ j ∈ E.filter (fun j ↦ m < j), (-Real.log (1 - (m : ℝ) / (j : ℝ)))
      = (m : ℝ) * ∑ j ∈ E.filter (fun j ↦ m < j), (j : ℝ)⁻¹
        + ∑ k ∈ (E.filter (fun j ↦ m < j)).image (fun j ↦ j - m - 1),
          (-Real.log (1 - (m : ℝ) / ((k + m + 1 : ℕ) : ℝ))
            - (m : ℝ) / ((k + m + 1 : ℕ) : ℝ)) := by
    rw [Finset.sum_image]
    · rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j hj
      rw [Finset.mem_filter] at hj
      rw [hsum j hj.2]
      ring
    · intro x hx y hy hxy
      have hxm : m < x := (Finset.mem_filter.mp hx).2
      have hym : m < y := (Finset.mem_filter.mp hy).2
      have hxy' : x - m - 1 = y - m - 1 := hxy
      omega
  rw [hkey]
  have htsum : ∑ k ∈ (E.filter (fun j ↦ m < j)).image (fun j ↦ j - m - 1),
        (-Real.log (1 - (m : ℝ) / ((k + m + 1 : ℕ) : ℝ))
          - (m : ℝ) / ((k + m + 1 : ℕ) : ℝ))
      ≤ tailConstant m := by
    show _ ≤ ∑' k : ℕ, (-Real.log (1 - (m : ℝ) / ((k + m + 1 : ℕ) : ℝ))
      - (m : ℝ) / ((k + m + 1 : ℕ) : ℝ))
    apply Summable.sum_le_tsum
    · intro k _
      have ht0 : (0 : ℝ) ≤ (m : ℝ) / ((k + m + 1 : ℕ) : ℝ) := by positivity
      have ht1 : (m : ℝ) / ((k + m + 1 : ℕ) : ℝ) < 1 := by
        rw [div_lt_one (by positivity)]
        have hcast : ((k + m + 1 : ℕ) : ℝ) = (k : ℝ) + (m : ℝ) + 1 := by push_cast; ring
        rw [hcast]
        have hk0 : (0 : ℝ) ≤ (k : ℝ) := by positivity
        have hm0 : (0 : ℝ) ≤ (m : ℝ) := by positivity
        linarith
      exact sub_nonneg.mpr (le_neg_log_one_sub ht0 ht1)
    · exact summable_tail m
  linarith [htsum]

/-! ### The elimination step and estimate (1) -/

/-- One elimination step: `T_n Q = Q - z Q' / n`. -/
noncomputable def elimStep (Q : ℂ[X]) (n : ℕ) : ℂ[X] :=
  Q - C ((n : ℂ))⁻¹ * (X * Q.derivative)

theorem coeff_elimStep (Q : ℂ[X]) (n j : ℕ) :
    (elimStep Q n).coeff j = Q.coeff j * (1 - (j : ℂ) / (n : ℂ)) := by
  rcases j with _ | k
  · simp only [elimStep, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_mul_zero, mul_zero, sub_zero, Nat.cast_zero, zero_div, mul_one]
  · simp only [elimStep, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_mul, Polynomial.coeff_derivative]
    push_cast
    ring

theorem support_elimStep (Q : ℂ[X]) {n : ℕ} (hn0 : 0 < n) (hn : n = Q.natDegree) :
    (elimStep Q n).support = Q.support.erase n := by
  ext j
  simp only [Polynomial.mem_support_iff, Finset.mem_erase]
  constructor
  · intro hj
    have h1 : (elimStep Q n).coeff j = Q.coeff j * (1 - (j : ℂ) / (n : ℂ)) :=
      coeff_elimStep Q n j
    rw [h1] at hj
    have hjQ : Q.coeff j ≠ 0 := by
      intro h
      rw [h, zero_mul] at hj
      exact hj rfl
    refine ⟨?_, hjQ⟩
    intro hjn
    subst hjn
    have h0 : (1 - (j : ℂ) / (j : ℂ)) = 0 := by
      rw [div_self (by exact_mod_cast hn0.ne'), sub_self]
    rw [h0, mul_zero] at hj
    exact hj rfl
  · rintro ⟨hjn, hjQ⟩
    have h1 : (elimStep Q n).coeff j = Q.coeff j * (1 - (j : ℂ) / (n : ℂ)) :=
      coeff_elimStep Q n j
    rw [h1]
    apply mul_ne_zero hjQ
    intro h
    have hjn2 : (j : ℂ) = (n : ℂ) := by
      have h2 : (j : ℂ) / (n : ℂ) = 1 := (sub_eq_zero.mp h).symm
      rwa [div_eq_one_iff_eq (by exact_mod_cast hn0.ne')] at h2
    have hjn3 : j = n := by exact_mod_cast hjn2
    exact hjn hjn3

theorem natDegree_elimStep_le (Q : ℂ[X]) {n : ℕ} (hn0 : 0 < n) (hn : n = Q.natDegree) :
    (elimStep Q n).natDegree ≤ n - 1 := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro N hN
  have hN' : n ≤ N := by omega
  rcases eq_or_lt_of_le hN' with rfl | hlt
  · rw [coeff_elimStep]
    have h0 : (1 - (n : ℂ) / (n : ℂ)) = 0 := by
      rw [div_self (by exact_mod_cast hn0.ne'), sub_self]
    rw [h0, mul_zero]
  · rw [coeff_elimStep,
      Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [← hn]; exact hlt), zero_mul]

/-- Estimate (1), conditional on the one-step contraction `M (T_n Q) ≤ M Q`.
The contraction is the exact remaining lemma: via reversal it reduces to the
Mahler derivative inequality `M (Q') ≤ deg Q * M Q`, which is not in Mathlib. -/
theorem mahlerMeasure_ge_of_contraction
    (hcontr : ∀ (Q : ℂ[X]) (n : ℕ), Q ≠ 0 → n = Q.natDegree →
      (elimStep Q n).mahlerMeasure ≤ Q.mahlerMeasure)
    (Q : ℂ[X]) (m : ℕ) (hm : m < Q.natDegree) (hbm : Q.coeff m ≠ 0) :
    ‖Q.coeff m‖ * ∏ j ∈ Q.support.filter (fun j ↦ m < j), (1 - (m : ℝ) / (j : ℝ))
      ≤ Q.mahlerMeasure := by
  have key : ∀ (d : ℕ) (P : ℂ[X]), P.natDegree ≤ d → P.coeff m ≠ 0 → m ≤ P.natDegree →
      ‖P.coeff m‖ * ∏ j ∈ P.support.filter (fun j ↦ m < j), (1 - (m : ℝ) / (j : ℝ))
        ≤ P.mahlerMeasure := by
    intro d
    induction d with
    | zero =>
      intro P hPd hbmP hmP
      have hm0 : m = 0 := by omega
      have hd0 : P.natDegree = 0 := by omega
      subst hm0
      have hfilter : P.support.filter (fun j ↦ 0 < j) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro j hj
        rw [Finset.mem_filter] at hj
        have hjle : j ≤ P.natDegree :=
          Polynomial.le_natDegree_of_ne_zero (Polynomial.mem_support_iff.mp hj.1)
        omega
      rw [hfilter, Finset.prod_empty, mul_one]
      have hlc : P.coeff 0 = P.leadingCoeff := by
        simp only [Polynomial.leadingCoeff, hd0]
      rw [hlc]
      exact Polynomial.leadingCoeff_le_mahlerMeasure P
    | succ d ih =>
      intro P hPd hbmP hmP
      rcases eq_or_lt_of_le hmP with hmd | hmd
      · have hfilter : P.support.filter (fun j ↦ m < j) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro j hj
          rw [Finset.mem_filter] at hj
          have hjle : j ≤ P.natDegree :=
            Polynomial.le_natDegree_of_ne_zero (Polynomial.mem_support_iff.mp hj.1)
          omega
        rw [hfilter, Finset.prod_empty, mul_one]
        have hlc : P.coeff m = P.leadingCoeff := by
          simp only [Polynomial.leadingCoeff, ← hmd]
        rw [hlc]
        exact Polynomial.leadingCoeff_le_mahlerMeasure P
      · set n := P.natDegree with hn_def
        have hn0 : 0 < n := by omega
        have hnn : (0 : ℝ) ≤ 1 - (m : ℝ) / (n : ℝ) := by
          have hle : (m : ℝ) / (n : ℝ) ≤ 1 := by
            rw [div_le_one (by exact_mod_cast hn0)]
            exact_mod_cast (le_of_lt hmd)
          linarith
        have hP0 : P ≠ 0 := by
          intro hP0
          rw [hP0] at hbmP
          simp at hbmP
        have hstep := hcontr P n hP0 hn_def
        have hcoeff : (elimStep P n).coeff m
            = P.coeff m * (1 - (m : ℂ) / (n : ℂ)) := coeff_elimStep P n m
        have hnorm : ‖(elimStep P n).coeff m‖
            = ‖P.coeff m‖ * (1 - (m : ℝ) / (n : ℝ)) := by
          rw [hcoeff, norm_mul]
          congr 1
          rw [← Complex.ofReal_one, ← Complex.ofReal_natCast, ← Complex.ofReal_natCast,
            ← Complex.ofReal_div, ← Complex.ofReal_sub, Complex.norm_real,
            Real.norm_eq_abs, abs_of_nonneg hnn]
        have hsupp : (elimStep P n).support = P.support.erase n :=
          support_elimStep P hn0 hn_def
        have hdegd : (elimStep P n).natDegree ≤ d := by
          have hdeg := natDegree_elimStep_le P hn0 hn_def
          omega
        have hmle : m ≤ (elimStep P n).natDegree := by
          by_contra h
          push Not at h
          have hcz : (elimStep P n).coeff m = 0 :=
            Polynomial.coeff_eq_zero_of_natDegree_lt h
          rw [hcoeff] at hcz
          rcases mul_eq_zero.mp hcz with h1 | h1
          · exact absurd h1 hbmP
          · have hmn : (m : ℂ) = (n : ℂ) := by
              have h2 : (m : ℂ) / (n : ℂ) = 1 := (sub_eq_zero.mp h1).symm
              rwa [div_eq_one_iff_eq (by exact_mod_cast hn0.ne')] at h2
            have hmn' : m = n := by exact_mod_cast hmn
            omega
        have hbmE : (elimStep P n).coeff m ≠ 0 := by
          rw [hcoeff]
          apply mul_ne_zero hbmP
          intro h
          have hmn : (m : ℂ) = (n : ℂ) := by
            have h2 : (m : ℂ) / (n : ℂ) = 1 := (sub_eq_zero.mp h).symm
            rwa [div_eq_one_iff_eq (by exact_mod_cast hn0.ne')] at h2
          have hmn' : m = n := by exact_mod_cast hmn
          omega
        have hih := ih (elimStep P n) hdegd hbmE hmle
        have hfilter : (elimStep P n).support.filter (fun j ↦ m < j)
            = (P.support.filter (fun j ↦ m < j)).erase n := by
          rw [hsupp, Finset.filter_erase]
        have hnmem : n ∈ P.support.filter (fun j ↦ m < j) := by
          rw [Finset.mem_filter]
          refine ⟨?_, hmd⟩
          rw [Polynomial.mem_support_iff]
          have hlc : P.coeff n = P.leadingCoeff := by
            simp only [Polynomial.leadingCoeff, hn_def]
          rw [hlc]
          exact Polynomial.leadingCoeff_ne_zero.mpr hP0
        have hprod : ∏ j ∈ P.support.filter (fun j ↦ m < j), (1 - (m : ℝ) / (j : ℝ))
            = (1 - (m : ℝ) / (n : ℝ))
              * ∏ j ∈ (elimStep P n).support.filter (fun j ↦ m < j),
                (1 - (m : ℝ) / (j : ℝ)) := by
          rw [hfilter]
          exact (Finset.mul_prod_erase _ _ hnmem).symm
        have h2 : ‖P.coeff m‖
            * ((1 - (m : ℝ) / (n : ℝ))
              * ∏ j ∈ (elimStep P n).support.filter (fun j ↦ m < j),
                (1 - (m : ℝ) / (j : ℝ)))
            = ‖(elimStep P n).coeff m‖
              * ∏ j ∈ (elimStep P n).support.filter (fun j ↦ m < j),
                (1 - (m : ℝ) / (j : ℝ)) := by
          rw [← mul_assoc, ← hnorm]
        rw [hprod, h2]
        exact le_trans hih hstep
  exact key Q.natDegree Q le_rfl hbm (le_of_lt hm)

#print axioms circleAverage_log_norm_polynomial
#print axioms logMahlerMeasure_comp_C_mul_X
#print axioms logMahlerMeasure_comp_C_mul_X_of_trailing
#print axioms mahlerMeasure_reverse
#print axioms sum_neg_log_one_sub_le
#print axioms tailConstant_nonneg
#print axioms mahlerMeasure_ge_of_contraction

end Erdos517
