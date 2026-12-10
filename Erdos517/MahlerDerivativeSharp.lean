module

public import Mathlib.Analysis.Polynomial.MahlerMeasure
public import Mathlib.Analysis.Complex.Polynomial.GaussLucas

@[expose] public section

open Polynomial Real Complex MeasureTheory
open scoped Polynomial ComplexConjugate


/-!
# The sharp Mahler derivative inequality

For `Q : ℂ[X]`, the Mahler measure of the derivative satisfies the sharp bound

  `M(Q') ≤ deg Q * M(Q)`,

with best-possible constant (equality for `Q = (1 + X)^n` and `Q = X^n - 1`).
This is de Bruijn–Springer 1948 / Mahler 1961; see Pritsker's survey, §1 Thm 1.1
and Cor 1.2. It discharges the `hcontr` hypothesis of M1's
`mahlerMeasure_ge_of_contraction`, which the weak bound `M(Q') ≤ deg Q * 2 ^ deg Q * M(Q)`
(M3, `MahlerDerivative.lean`) does not.

The proof avoids the (false as stated) sorted-modulus majorization and the
Schmeisser majorization, which would need companion-matrix singular values.
Instead it is a Möbius–Jensen–Fubini argument, in the style of the §6
subharmonic maximum-principle proof but with no general subharmonic theory:

* Boundary case: if all roots of `Q` lie in the closed unit disk, Gauss–Lucas
  plus the root formula for the Mahler measure give the bound directly.
* Induction on the number of outside roots: for an outside root `z₀` write
  `Q = (X - C z₀) * R` and `b = z₀⁻¹`; the Möbius lemma bounds
  `log M(P_b')` by the circle average of `log M(P_{ψ(w)}')`, where
  `ψ(w) = (w + b) / (1 + conj b * w)` maps the unit circle to itself, so every
  `P_{ψ(w)}` has strictly fewer outside roots and the induction hypothesis
  applies. The Möbius lemma itself is one Jensen computation
  (`log M(A + C w * B) = log (max ‖A‖ ‖B‖)`) plus a Fubini swap of the double
  circle average, plus the fact that the `w`-average of `log ‖1 + conj b * w‖`
  vanishes for `‖b‖ < 1`.
-/

namespace Erdos517Sharp

/-- Jensen for an affine polynomial, in `logMahlerMeasure` form:
the log Mahler measure of `C B * X + C A` is `log (max ‖A‖ ‖B‖)`. -/
lemma logMahlerMeasure_affine (A B : ℂ) :
    (C B * X + C A).logMahlerMeasure = log (max ‖A‖ ‖B‖) := by
  by_cases hB : B = 0
  · subst hB
    rw [show C (0 : ℂ) * X + C A = C A by simp, logMahlerMeasure_const]
    simp
  · have hBn : 0 < ‖B‖ := norm_pos_iff.mpr hB
    rw [logMahlerMeasure_C_mul_X_add_C hB,
      show ‖B⁻¹ * A‖ = ‖A‖ / ‖B‖ by rw [norm_mul, norm_inv, div_eq_inv_mul],
      Real.posLog_eq_log_max_one (div_nonneg (norm_nonneg _) (norm_nonneg _)),
      ← Real.log_mul (ne_of_gt hBn)
        ((lt_of_lt_of_le one_pos (le_max_left 1 (‖A‖ / ‖B‖))).ne')]
    congr 1
    rw [mul_max_of_nonneg _ _ hBn.le, mul_one, mul_div_cancel₀ _ (ne_of_gt hBn), max_comm]

/-- The derivative of `R * (1 - C u * X)`, in affine-in-`u` form. -/
lemma derivative_mul_one_sub (R : ℂ[X]) (u : ℂ) :
    (R * (1 - C u * X)).derivative
      = R.derivative - C u * (X * R.derivative + R) := by
  rw [derivative_mul]
  have h1 : (1 - C u * X).derivative = -C u := by
    simp [derivative_sub]
  rw [h1]
  ring

/-- The two coefficient polynomials in the affine form of the derivative:
`α = R'`, `β = X * R' + R`, so that `(R * (1 - C u * X)).derivative.eval z
= α.eval z - u * β.eval z`. -/
lemma eval_derivative_mul_one_sub (R : ℂ[X]) (u z : ℂ) :
    (R * (1 - C u * X)).derivative.eval z
      = R.derivative.eval z - u * (X * R.derivative + R).eval z := by
  rw [derivative_mul_one_sub]
  simp [eval_sub, eval_mul]

/-- **Boundary case.** If all roots of `Q` lie in the closed unit disk, then the sharp
Mahler derivative inequality holds, by Gauss–Lucas and the root formula. -/
theorem mahlerMeasure_derivative_le_of_roots_in_disk {Q : ℂ[X]}
    (hQ : Q ≠ 0) (hn : 1 ≤ Q.natDegree)
    (hroots : ∀ z ∈ Q.roots, ‖z‖ ≤ 1) :
    Q.derivative.mahlerMeasure ≤ (Q.natDegree : ℝ) * Q.mahlerMeasure := by
  have hdeg : 0 < Q.degree := by
    rw [Polynomial.degree_eq_natDegree hQ]
    exact_mod_cast hn
  have hQ' : Q.derivative ≠ 0 := Polynomial.derivative_ne_zero.mpr (by omega)
  -- Every root of `Q'` lies in the closed unit disk.
  have hball : ∀ w ∈ Q.derivative.roots, ‖w‖ ≤ 1 := by
    intro w hw
    have hw' : w ∈ Q.derivative.rootSet ℂ := by
      rw [Polynomial.mem_rootSet_of_ne hQ', Polynomial.coe_aeval_eq_eval]
      exact Polynomial.mem_roots hQ' |>.mp hw
    have hsub := Polynomial.rootSet_derivative_subset_convexHull_rootSet hdeg hw'
    have hset : Q.rootSet ℂ ⊆ Metric.closedBall (0 : ℂ) 1 := by
      intro x hx
      rw [Polynomial.mem_rootSet_of_ne hQ, Polynomial.coe_aeval_eq_eval] at hx
      simp only [Metric.mem_closedBall, dist_zero_right]
      apply hroots
      rw [Polynomial.mem_roots hQ]
      exact hx
    have := convexHull_min hset (convex_closedBall (0 : ℂ) 1) hsub
    rwa [Metric.mem_closedBall, dist_zero_right] at this
  -- The root formula for `Q'`: all factors `max 1 ‖w‖` are `1`.
  have hprod : (Q.derivative.roots.map (fun a ↦ max 1 ‖a‖)).prod = 1 := by
    rw [Multiset.prod_eq_one]
    intro x hx
    simp only [Multiset.mem_map] at hx
    obtain ⟨a, ha, rfl⟩ := hx
    rw [max_eq_left (hball a ha)]
  rw [Polynomial.mahlerMeasure_eq_leadingCoeff_mul_prod_roots, hprod, mul_one,
    Polynomial.leadingCoeff_derivative]
  have hlc : ‖Q.leadingCoeff‖ ≤ Q.mahlerMeasure := Polynomial.leadingCoeff_le_mahlerMeasure Q
  calc ‖Q.leadingCoeff * (Q.natDegree : ℂ)‖
      = (Q.natDegree : ℝ) * ‖Q.leadingCoeff‖ := by
        rw [norm_mul, Complex.norm_natCast, mul_comm]
    _ ≤ (Q.natDegree : ℝ) * Q.mahlerMeasure :=
        mul_le_mul_of_nonneg_left hlc (Nat.cast_nonneg _)


/-- Evaluation of an affine polynomial. -/
lemma eval_affine (A B w : ℂ) : (C B * X + C A).eval w = A + w * B := by
  simp only [eval_add, eval_mul, eval_C, eval_X]
  ring

/-- Jensen's formula for an affine function, as an interval integral over the circle. -/
lemma intervalIntegral_log_affine (A B : ℂ) :
    ∫ φ in (0:ℝ)..2 * π, Real.log ‖A + circleMap 0 1 φ * B‖
      = 2 * π * Real.log (max ‖A‖ ‖B‖) := by
  have h := logMahlerMeasure_affine A B
  rw [Polynomial.logMahlerMeasure_def, Real.circleAverage_def] at h
  simp only [smul_eq_mul, eval_affine] at h
  have h2π : (2:ℝ) * π ≠ 0 := ne_of_gt Real.two_pi_pos
  calc ∫ φ in (0:ℝ)..2 * π, Real.log ‖A + circleMap 0 1 φ * B‖
      = 2 * π * ((2 * π)⁻¹ * ∫ φ in (0:ℝ)..2 * π, Real.log ‖A + circleMap 0 1 φ * B‖) := by
        rw [← mul_assoc, mul_inv_cancel₀ h2π, one_mul]
    _ = 2 * π * Real.log (max ‖A‖ ‖B‖) := by rw [h]

/-- Integrability of `Real.log ‖A + w * B‖` over the circle, in `IntegrableOn` form. -/
lemma integrableOn_log_affine (A B : ℂ) :
    IntegrableOn (fun φ ↦ Real.log ‖A + circleMap 0 1 φ * B‖) (Set.Ioc 0 (2 * π)) := by
  rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le]
  have h := Polynomial.intervalIntegrable_mahlerMeasure (C B * X + C A)
  refine h.congr ?_
  intro φ _
  simp only [eval_affine]

/-- The `L¹` norm of an angular slice of `Real.log ‖A + w * B‖`, bounded by `log⁺` terms. -/
lemma integral_norm_log_affine_le (A B : ℂ) :
    ∫ φ in (0:ℝ)..2 * π, ‖Real.log ‖A + circleMap 0 1 φ * B‖‖
      ≤ 2 * π * (2 * (log⁺ ‖A‖ + log⁺ ‖B‖ + Real.log 2) + |Real.log ‖A‖| + |Real.log ‖B‖|) := by
  classical
  set μ : MeasureTheory.Measure ℝ := MeasureTheory.volume.restrict (Set.Ioc 0 (2 * π)) with hμ
  have hInt : Integrable (fun φ ↦ Real.log ‖A + circleMap 0 1 φ * B‖) μ :=
    integrableOn_log_affine A B
  have hnorm := MeasureTheory.integral_abs_eq_two_mul_integral_posPart_sub_integral hInt
  -- Convert the three set integrals to interval integrals.
  have hconv : ∀ g : ℝ → ℝ, (∫ φ, g φ ∂μ) = ∫ φ in (0:ℝ)..2 * π, g φ := by
    intro g
    rw [hμ, intervalIntegral.integral_of_le Real.two_pi_pos.le]
  rw [hconv, hconv, hconv] at hnorm
  -- The positive part is `log⁺`, bounded by `posLog_norm_add_le`.
  have hpos : ∀ φ : ℝ,
      (Real.log ‖A + circleMap 0 1 φ * B‖)⁺ = log⁺ ‖A + circleMap 0 1 φ * B‖ := by
    intro φ
    show (Real.log ‖A + circleMap 0 1 φ * B‖)⁺
      = max 0 (Real.log ‖A + circleMap 0 1 φ * B‖)
    exact max_comm _ _
  have hposInt : IntervalIntegrable (fun φ ↦ (Real.log ‖A + circleMap 0 1 φ * B‖)⁺)
      MeasureTheory.volume 0 (2 * π) := by
    simp only [hpos]
    apply Continuous.intervalIntegrable
    fun_prop
  have hposBound : ∫ φ in (0:ℝ)..2 * π, (Real.log ‖A + circleMap 0 1 φ * B‖)⁺
      ≤ 2 * π * (log⁺ ‖A‖ + log⁺ ‖B‖ + Real.log 2) := by
    have hmono : ∀ φ : ℝ,
        (Real.log ‖A + circleMap 0 1 φ * B‖)⁺ ≤ log⁺ ‖A‖ + log⁺ ‖B‖ + Real.log 2 := by
      intro φ
      rw [hpos φ]
      calc log⁺ ‖A + circleMap 0 1 φ * B‖
          ≤ log⁺ ‖A‖ + log⁺ ‖circleMap 0 1 φ * B‖ + Real.log 2 :=
            Real.posLog_norm_add_le _ _
        _ = log⁺ ‖A‖ + log⁺ ‖B‖ + Real.log 2 := by
            rw [norm_mul]
            have hcm : ‖circleMap 0 1 φ‖ = 1 := by
              simp [norm_circleMap_zero]
            rw [hcm, one_mul]
    calc ∫ φ in (0:ℝ)..2 * π, (Real.log ‖A + circleMap 0 1 φ * B‖)⁺
        ≤ ∫ _ in (0:ℝ)..2 * π, (log⁺ ‖A‖ + log⁺ ‖B‖ + Real.log 2) := by
          apply intervalIntegral.integral_mono_on Real.two_pi_pos.le hposInt
            intervalIntegrable_const
          intro φ _
          exact hmono φ
      _ = 2 * π * (log⁺ ‖A‖ + log⁺ ‖B‖ + Real.log 2) := by
          rw [intervalIntegral.integral_const]
          simp [sub_zero, smul_eq_mul]
  rw [intervalIntegral_log_affine] at hnorm
  -- `-Real.log (max ‖A‖ ‖B‖) ≤ |Real.log ‖A‖| + |Real.log ‖B‖|`
  have hmax : -Real.log (max ‖A‖ ‖B‖) ≤ |Real.log ‖A‖| + |Real.log ‖B‖| := by
    rcases le_total ‖A‖ ‖B‖ with h | h
    · rw [max_eq_right h]
      exact (neg_le_abs _).trans (le_add_of_nonneg_left (abs_nonneg _))
    · rw [max_eq_left h]
      exact (neg_le_abs _).trans (le_add_of_nonneg_right (abs_nonneg _))
  calc ∫ φ in (0:ℝ)..2 * π, ‖Real.log ‖A + circleMap 0 1 φ * B‖‖
      = 2 * (∫ φ in (0:ℝ)..2 * π, (Real.log ‖A + circleMap 0 1 φ * B‖)⁺)
          - 2 * π * Real.log (max ‖A‖ ‖B‖) := hnorm
    _ ≤ 2 * (2 * π * (log⁺ ‖A‖ + log⁺ ‖B‖ + Real.log 2))
          - 2 * π * Real.log (max ‖A‖ ‖B‖) := by
        apply sub_le_sub_right _ _
        exact mul_le_mul_of_nonneg_left hposBound (by norm_num)
    _ = 2 * π * (2 * (log⁺ ‖A‖ + log⁺ ‖B‖ + Real.log 2) + -Real.log (max ‖A‖ ‖B‖)) := by ring
    _ ≤ 2 * π * (2 * (log⁺ ‖A‖ + log⁺ ‖B‖ + Real.log 2) + |Real.log ‖A‖| + |Real.log ‖B‖|) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        linarith [hmax]


/-- Joint integrability of the two-variable log kernel, via `integrable_prod_iff` and the
slice bound `integral_norm_log_affine_le`. -/
lemma integrableOn_log_affine_prod (A B : ℂ[X]) :
    IntegrableOn (Function.uncurry fun θ φ ↦ Real.log ‖A.eval (circleMap 0 1 θ)
        + circleMap 0 1 φ * B.eval (circleMap 0 1 θ)‖)
      (Set.uIoc 0 (2 * π) ×ˢ Set.uIoc 0 (2 * π)) := by
  classical
  show IntegrableOn (fun p : ℝ × ℝ ↦ Real.log ‖A.eval (circleMap 0 1 p.1)
        + circleMap 0 1 p.2 * B.eval (circleMap 0 1 p.1)‖)
      (Set.uIoc 0 (2 * π) ×ˢ Set.uIoc 0 (2 * π))
  rw [Set.uIoc_of_le Real.two_pi_pos.le]
  set μ : MeasureTheory.Measure ℝ := MeasureTheory.volume.restrict (Set.Ioc 0 (2 * π)) with hμ
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
  have hmeas : MeasureTheory.AEStronglyMeasurable
      (fun p : ℝ × ℝ ↦ Real.log ‖A.eval (circleMap 0 1 p.1)
        + circleMap 0 1 p.2 * B.eval (circleMap 0 1 p.1)‖) (μ.prod μ) := by
    have hcont : Continuous (fun p : ℝ × ℝ ↦ A.eval (circleMap 0 1 p.1)
        + circleMap 0 1 p.2 * B.eval (circleMap 0 1 p.1)) := by fun_prop
    exact (Real.measurable_log.comp
      (measurable_norm.comp hcont.measurable)).aestronglyMeasurable
  rw [MeasureTheory.integrable_prod_iff hmeas]
  constructor
  · filter_upwards with θ
    exact integrableOn_log_affine (A.eval (circleMap 0 1 θ)) (B.eval (circleMap 0 1 θ))
  · -- Integrability of the `L¹` norm of the slices.
    have hG : Integrable (fun θ ↦ 2 * π * (2 * (log⁺ ‖A.eval (circleMap 0 1 θ)‖
        + log⁺ ‖B.eval (circleMap 0 1 θ)‖ + Real.log 2)
        + |Real.log ‖A.eval (circleMap 0 1 θ)‖| + |Real.log ‖B.eval (circleMap 0 1 θ)‖|)) μ := by
      have hlogA : Integrable (fun θ ↦ log⁺ ‖A.eval (circleMap 0 1 θ)‖) μ := by
        have hc : Continuous (fun θ : ℝ ↦ log⁺ ‖A.eval (circleMap 0 1 θ)‖) := by fun_prop
        exact (intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le).mp
          (hc.intervalIntegrable 0 (2 * π))
      have hlogB : Integrable (fun θ ↦ log⁺ ‖B.eval (circleMap 0 1 θ)‖) μ := by
        have hc : Continuous (fun θ : ℝ ↦ log⁺ ‖B.eval (circleMap 0 1 θ)‖) := by fun_prop
        exact (intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le).mp
          (hc.intervalIntegrable 0 (2 * π))
      have habsA : Integrable (fun θ ↦ |Real.log ‖A.eval (circleMap 0 1 θ)‖|) μ := by
        exact (intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le).mp
          (by simpa [Real.norm_eq_abs] using
            (Polynomial.intervalIntegrable_mahlerMeasure A).norm)
      have habsB : Integrable (fun θ ↦ |Real.log ‖B.eval (circleMap 0 1 θ)‖|) μ := by
        exact (intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le).mp
          (by simpa [Real.norm_eq_abs] using
            (Polynomial.intervalIntegrable_mahlerMeasure B).norm)
      have hconst : Integrable (fun _ : ℝ ↦ Real.log 2) μ := integrable_const _
      exact (((hlogA.add hlogB).add hconst).const_mul 2 |>.add habsA |>.add habsB).const_mul (2 * π)
    have hsm : MeasureTheory.AEStronglyMeasurable
        (fun θ ↦ ∫ φ, ‖Real.log ‖A.eval (circleMap 0 1 θ)
          + circleMap 0 1 φ * B.eval (circleMap 0 1 θ)‖‖ ∂μ) μ := by
      have hm : Measurable (fun p : ℝ × ℝ ↦ ‖Real.log ‖A.eval (circleMap 0 1 p.1)
          + circleMap 0 1 p.2 * B.eval (circleMap 0 1 p.1)‖‖) :=
        (measurable_norm.comp (Real.measurable_log.comp
          (measurable_norm.comp
            ((by fun_prop : Continuous (fun p : ℝ × ℝ ↦ A.eval (circleMap 0 1 p.1)
              + circleMap 0 1 p.2 * B.eval (circleMap 0 1 p.1))).measurable))))
      exact hm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
    apply Integrable.mono' hG hsm
    filter_upwards with θ
    have hbound := integral_norm_log_affine_le (A.eval (circleMap 0 1 θ))
      (B.eval (circleMap 0 1 θ))
    rw [intervalIntegral.integral_of_le Real.two_pi_pos.le] at hbound
    rw [Real.norm_eq_abs,
      abs_of_nonneg (MeasureTheory.integral_nonneg (fun φ ↦ norm_nonneg _))]
    exact hbound

/-- The Fubini swap for the two-variable log kernel. -/
lemma circleAverage_log_affine_swap (A B : ℂ[X]) :
    circleAverage (fun z ↦ circleAverage (fun w ↦ Real.log ‖A.eval z + w * B.eval z‖) 0 1) 0 1
      = circleAverage (fun w ↦ circleAverage (fun z ↦ Real.log ‖A.eval z + w * B.eval z‖) 0 1)
        0 1 := by
  have hInt := integrableOn_log_affine_prod A B
  simp only [Real.circleAverage_def, smul_eq_mul]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    MeasureTheory.intervalIntegral_intervalIntegral_swap hInt]


/-- Degree of `1 - C ψ * X`: `0` if `ψ = 0`, else `1`. -/
lemma natDegree_one_sub_C_mul_X (ψ : ℂ) :
    (1 - C ψ * X).natDegree = if ψ = 0 then 0 else 1 := by
  by_cases hψ : ψ = 0
  · subst hψ
    simp
  · rw [ite_eq_right hψ]
    apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
    · calc (1 - C ψ * X).natDegree
          ≤ max (1 : ℂ[X]).natDegree (C ψ * X).natDegree :=
        Polynomial.natDegree_sub_le _ _
      _ = 1 := by simp [Polynomial.natDegree_C_mul_X ψ hψ]
    · simp [Polynomial.coeff_sub, Polynomial.coeff_one, hψ]

/-- The Möbius evaluation identity: clearing the denominator of `ψ(w) = (w+b)/(1+conj b * w)`
turns the derivative of `R * (1 - C ψ * X)` into an affine function of `w`. -/
lemma eval_mobius (R : ℂ[X]) (b w z : ℂ) (hw : 1 + conj b * w ≠ 0) :
    (1 + conj b * w) * (R * (1 - C ((w + b) / (1 + conj b * w)) * X)).derivative.eval z
      = (R * (1 - C b * X)).derivative.eval z
        + w * (C (conj b) * R.derivative - (X * R.derivative + R)).eval z := by
  rw [eval_derivative_mul_one_sub, eval_derivative_mul_one_sub]
  simp only [eval_sub, eval_mul, eval_C]
  field_simp [hw]
  ring

/-- The polynomial form of the Möbius identity. -/
lemma mul_mobius_derivative (R : ℂ[X]) (b w : ℂ) (hw : 1 + conj b * w ≠ 0) :
    C (1 + conj b * w) * (R * (1 - C ((w + b) / (1 + conj b * w)) * X)).derivative
      = (R * (1 - C b * X)).derivative
        + C w * (C (conj b) * R.derivative - (X * R.derivative + R)) := by
  apply Polynomial.funext
  intro z
  rw [eval_mul, eval_C, eval_add, eval_mul, eval_C]
  exact eval_mobius R b w z hw

/-- For `‖b‖ < 1` and `‖w‖ = 1`, the derivative of `R * (1 - C ψ(w) * X)` is nonzero. -/
lemma derivative_mobius_ne_zero (R : ℂ[X]) (hR : R ≠ 0) (b w : ℂ) (hb : ‖b‖ < 1)
    (hw : ‖w‖ = 1) :
    (R * (1 - C ((w + b) / (1 + conj b * w)) * X)).derivative ≠ 0 := by
  intro hD0
  have hden : 1 + conj b * w ≠ 0 := by
    intro h
    have h2 : conj b * w = -1 := eq_neg_of_add_eq_zero_right h
    have h3 : ‖conj b * w‖ = 1 := by rw [h2]; simp
    rw [norm_mul, Complex.norm_conj, hw, mul_one] at h3
    exact (ne_of_lt hb) h3
  have hnd : (R * (1 - C ((w + b) / (1 + conj b * w)) * X)).natDegree = 0 :=
    Polynomial.derivative_eq_zero.mp hD0
  have hne1 : (1 - C ((w + b) / (1 + conj b * w)) * X) ≠ 0 := by
    intro h
    have h0 := congrArg (fun p : ℂ[X] ↦ p.eval 0) h
    simp at h0
  rw [Polynomial.natDegree_mul hR hne1, natDegree_one_sub_C_mul_X] at hnd
  by_cases hψ : (w + b) / (1 + conj b * w) = 0
  · rw [ite_eq_left hψ] at hnd
    have hwb : w + b = 0 := by
      rcases div_eq_zero_iff.mp hψ with h | h
      · exact h
      · exact absurd h hden
    have hwb' : w = -b := eq_neg_of_add_eq_zero_left hwb
    have hnorm : ‖w‖ = ‖b‖ := by rw [hwb']; simp
    rw [hw] at hnorm
    exact (ne_of_lt hb) hnorm.symm
  · rw [ite_eq_right hψ] at hnd
    omega


/-- Circle integrability of the Möbius family of log Mahler measures of derivatives.
This is the integrability input needed for the `circleAverage_mono` step of the induction;
it is the `hCI1` argument of `logMahlerMeasure_derivative_mobius`, factored out. -/
lemma circleIntegrable_logMahlerMeasure_derivative_mobius (R : ℂ[X]) (hR : R ≠ 0) (b : ℂ)
    (hb : ‖b‖ < 1) :
    CircleIntegrable (fun w ↦ (R * (1 - C ((w + b) / (1 + conj b * w)) * X)).derivative.logMahlerMeasure) 0 1 := by
  set A : ℂ[X] := (R * (1 - C b * X)).derivative with hA
  set Bp : ℂ[X] := C (conj b) * R.derivative - (X * R.derivative + R) with hBp
  have hPw : ∀ w : ℂ, (A + C w * Bp).logMahlerMeasure
      = circleAverage (fun z ↦ Real.log ‖A.eval z + w * Bp.eval z‖) 0 1 := by
    intro w
    rw [Polynomial.logMahlerMeasure_def]
    apply Real.circleAverage_congr_sphere
    intro z _
    simp [eval_add, eval_mul, eval_C]
  have hid : ∀ w : ℂ, ‖w‖ = 1 →
      (A + C w * Bp).logMahlerMeasure
        = (R * (1 - C ((w + b) / (1 + conj b * w)) * X)).derivative.logMahlerMeasure
          + Real.log ‖1 + conj b * w‖ := by
    intro w hw1
    have hden : 1 + conj b * w ≠ 0 := by
      intro h
      have h2 : conj b * w = -1 := eq_neg_of_add_eq_zero_right h
      have h3 : ‖conj b * w‖ = 1 := by rw [h2]; simp
      rw [norm_mul, Complex.norm_conj, hw1, mul_one] at h3
      exact (ne_of_lt hb) h3
    have hDψ := derivative_mobius_ne_zero R hR b w hb hw1
    have hlm := Polynomial.logMahlerMeasure_C_mul hden hDψ
    rw [mul_mobius_derivative R b w hden] at hlm
    linarith [hlm]
  have hsecφ : Integrable (fun φ ↦ ∫ θ, Real.log ‖A.eval (circleMap 0 1 θ)
        + circleMap 0 1 φ * Bp.eval (circleMap 0 1 θ)‖
        ∂(MeasureTheory.volume.restrict (Set.Ioc 0 (2 * π))))
      (MeasureTheory.volume.restrict (Set.Ioc 0 (2 * π))) := by
    have hJ := integrableOn_log_affine_prod A Bp
    rw [Set.uIoc_of_le Real.two_pi_pos.le, IntegrableOn, Measure.volume_eq_prod,
      ← Measure.prod_restrict] at hJ
    exact hJ.integral_prod_right
  rw [circleIntegrable_def]
  have hsub : IntervalIntegrable (fun φ ↦ (2 * π)⁻¹ * ∫ θ, Real.log ‖A.eval (circleMap 0 1 θ)
        + circleMap 0 1 φ * Bp.eval (circleMap 0 1 θ)‖
        ∂(MeasureTheory.volume.restrict (Set.Ioc 0 (2 * π)))
        - Real.log ‖1 + conj b * circleMap 0 1 φ‖) MeasureTheory.volume 0 (2 * π) := by
    apply IntervalIntegrable.sub
    · exact IntervalIntegrable.const_mul
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le).mpr hsecφ)
        (2 * π)⁻¹
    · have h := Polynomial.intervalIntegrable_mahlerMeasure (C 1 + C (conj b) * X)
      refine h.congr ?_
      intro φ _
      simp [eval_add, eval_mul, eval_C, eval_X]
  refine hsub.congr ?_
  intro φ _
  show (2 * π)⁻¹ * ∫ θ, Real.log ‖A.eval (circleMap 0 1 θ)
      + circleMap 0 1 φ * Bp.eval (circleMap 0 1 θ)‖
      ∂(MeasureTheory.volume.restrict (Set.Ioc 0 (2 * π)))
      - Real.log ‖1 + conj b * circleMap 0 1 φ‖
      = (R * (1 - C ((circleMap 0 1 φ + b) / (1 + conj b * circleMap 0 1 φ)) * X)).derivative.logMahlerMeasure
  have hw1 : ‖circleMap 0 1 φ‖ = 1 := by simp [norm_circleMap_zero]
  have h1 := hid (circleMap 0 1 φ) hw1
  have h2 := hPw (circleMap 0 1 φ)
  rw [Real.circleAverage_def, smul_eq_mul,
    intervalIntegral.integral_of_le Real.two_pi_pos.le] at h2
  linarith [h1, h2]


/-- The Möbius lemma: the log Mahler measure of the derivative of `R * (1 - C b * X)`
is bounded by the circle average of the log Mahler measures of the derivatives of
`R * (1 - C ψ(w) * X)` as `w` runs over the unit circle, where `ψ(w) = (w+b)/(1+conj b * w)`.
For `‖w‖ = 1`, `ψ(w)` also has modulus `1`, so the induction step only ever sees
derivatives of polynomials with the same number of outside roots. -/
lemma logMahlerMeasure_derivative_mobius (R : ℂ[X]) (hR : R ≠ 0) (b : ℂ) (hb : ‖b‖ < 1)
    (hDb : (R * (1 - C b * X)).derivative ≠ 0) :
    (R * (1 - C b * X)).derivative.logMahlerMeasure
      ≤ circleAverage
          (fun w ↦ (R * (1 - C ((w + b) / (1 + conj b * w)) * X)).derivative.logMahlerMeasure)
          0 1 := by
  set A : ℂ[X] := (R * (1 - C b * X)).derivative with hA
  set Bp : ℂ[X] := C (conj b) * R.derivative - (X * R.derivative + R) with hBp
  have hA0 : A ≠ 0 := hDb
  -- The polynomial identity: `C (1 + conj b * w) * D_{ψ w} = A + C w * Bp`.
  have hpoly : ∀ w : ℂ, 1 + conj b * w ≠ 0 →
      C (1 + conj b * w) * (R * (1 - C ((w + b) / (1 + conj b * w)) * X)).derivative
        = A + C w * Bp := fun w hw ↦ mul_mobius_derivative R b w hw
  -- The log Mahler measure of the affine polynomial `A + C w * Bp`.
  have hPw : ∀ w : ℂ, (A + C w * Bp).logMahlerMeasure
      = circleAverage (fun z ↦ Real.log ‖A.eval z + w * Bp.eval z‖) 0 1 := by
    intro w
    rw [Polynomial.logMahlerMeasure_def]
    apply Real.circleAverage_congr_sphere
    intro z _
    simp [eval_add, eval_mul, eval_C]
  -- The log identity on the unit circle.
  have hid : ∀ w : ℂ, ‖w‖ = 1 →
      (A + C w * Bp).logMahlerMeasure
        = (R * (1 - C ((w + b) / (1 + conj b * w)) * X)).derivative.logMahlerMeasure
          + Real.log ‖1 + conj b * w‖ := by
    intro w hw1
    have hden : 1 + conj b * w ≠ 0 := by
      intro h
      have h2 : conj b * w = -1 := eq_neg_of_add_eq_zero_right h
      have h3 : ‖conj b * w‖ = 1 := by rw [h2]; simp
      rw [norm_mul, Complex.norm_conj, hw1, mul_one] at h3
      exact (ne_of_lt hb) h3
    have hDψ := derivative_mobius_ne_zero R hR b w hb hw1
    have hlm := Polynomial.logMahlerMeasure_C_mul hden hDψ
    rw [hpoly w hden] at hlm
    linarith [hlm]
  -- The `w`-average of `log ‖1 + conj b * w‖` is zero.
  have hsecond : circleAverage (fun w ↦ Real.log ‖1 + conj b * w‖) 0 1 = 0 := by
    have h := logMahlerMeasure_affine (1 : ℂ) (conj b)
    rw [Polynomial.logMahlerMeasure_def] at h
    rw [show max ‖(1 : ℂ)‖ ‖conj b‖ = 1 by
      rw [norm_one, Complex.norm_conj, max_eq_left hb.le]] at h
    rw [Real.log_one] at h
    calc circleAverage (fun w ↦ Real.log ‖1 + conj b * w‖) 0 1
        = circleAverage (fun x ↦ Real.log ‖(C (conj b) * X + C 1).eval x‖) 0 1 := by
          apply Real.circleAverage_congr_sphere
          intro w _
          show Real.log ‖1 + conj b * w‖ = Real.log ‖(C (conj b) * X + C 1).eval w‖
          rw [eval_add, eval_mul, eval_C, eval_X, eval_C, add_comm]
      _ = 0 := h
  -- Section integrability in `θ`.
  have hsecθ : Integrable (fun θ ↦ ∫ φ, Real.log ‖A.eval (circleMap 0 1 θ)
        + circleMap 0 1 φ * Bp.eval (circleMap 0 1 θ)‖
        ∂(MeasureTheory.volume.restrict (Set.Ioc 0 (2 * π))))
      (MeasureTheory.volume.restrict (Set.Ioc 0 (2 * π))) := by
    have hJ := integrableOn_log_affine_prod A Bp
    rw [Set.uIoc_of_le Real.two_pi_pos.le, IntegrableOn, Measure.volume_eq_prod,
      ← Measure.prod_restrict] at hJ
    exact hJ.integral_prod_left
  -- Integrability of `θ ↦ log (max ‖A(z)‖ ‖Bp(z)‖)`.
  have hgInt : IntervalIntegrable (fun θ ↦ Real.log (max ‖A.eval (circleMap 0 1 θ)‖
      ‖Bp.eval (circleMap 0 1 θ)‖)) MeasureTheory.volume 0 (2 * π) := by
    have hEq : (fun θ ↦ (2 * π)⁻¹ * ∫ φ, Real.log ‖A.eval (circleMap 0 1 θ)
          + circleMap 0 1 φ * Bp.eval (circleMap 0 1 θ)‖
          ∂(MeasureTheory.volume.restrict (Set.Ioc 0 (2 * π))))
        = fun θ ↦ Real.log (max ‖A.eval (circleMap 0 1 θ)‖ ‖Bp.eval (circleMap 0 1 θ)‖) := by
      funext θ
      rw [← intervalIntegral.integral_of_le Real.two_pi_pos.le, intervalIntegral_log_affine]
      rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt Real.two_pi_pos), one_mul]
    rw [← hEq]
    exact IntervalIntegrable.const_mul
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le).mpr hsecθ) (2 * π)⁻¹
  -- The exceptional set of `θ` where `A` vanishes on the circle is finite.
  have hfin : Set.Finite {θ : ℝ | θ ∈ Set.Icc 0 (2 * π) ∧ A.eval (circleMap 0 1 θ) = 0} := by
    have h1 : Set.Finite {θ : ℝ | θ ∈ Set.uIoc 0 (2 * π) ∧ A.eval (circleMap 0 1 θ) = 0} := by
      apply Set.Finite.of_finite_image (f := circleMap 0 1) _
        ((injOn_circleMap_of_abs_sub_le one_ne_zero (by simp)).mono (fun θ hθ ↦ hθ.1))
      apply A.roots.finite_toSet.subset
      rintro z ⟨θ, ⟨hθI, hθ0⟩, rfl⟩
      simp only [Set.mem_ofPred_eq, Polynomial.mem_roots hA0]
      exact hθ0
    have hsub : {θ : ℝ | θ ∈ Set.Icc 0 (2 * π) ∧ A.eval (circleMap 0 1 θ) = 0}
        ⊆ {θ : ℝ | θ ∈ Set.uIoc 0 (2 * π) ∧ A.eval (circleMap 0 1 θ) = 0} ∪ {0} := by
      intro θ hθ
      by_cases hθ0 : θ = 0
      · exact Or.inr (Set.mem_singleton_iff.mpr hθ0)
      · refine Or.inl ⟨?_, hθ.2⟩
        rw [Set.uIoc_of_le Real.two_pi_pos.le]
        exact ⟨lt_of_le_of_ne hθ.1.1 (Ne.symm hθ0), hθ.1.2⟩
    exact (h1.union (Set.finite_singleton 0)).subset hsub
  -- The a.e. comparison: `log ‖A(z)‖ ≤ log (max ‖A(z)‖ ‖Bp(z)‖)` except at roots of `A`.
  have hae : (fun θ ↦ Real.log ‖A.eval (circleMap 0 1 θ)‖)
      ≤ᵐ[MeasureTheory.volume.restrict (Set.Icc 0 (2 * π))]
      (fun θ ↦ Real.log (max ‖A.eval (circleMap 0 1 θ)‖ ‖Bp.eval (circleMap 0 1 θ)‖)) := by
    show ∀ᵐ θ ∂(MeasureTheory.volume.restrict (Set.Icc 0 (2 * π))),
      Real.log ‖A.eval (circleMap 0 1 θ)‖ ≤
        Real.log (max ‖A.eval (circleMap 0 1 θ)‖ ‖Bp.eval (circleMap 0 1 θ)‖)
    rw [MeasureTheory.ae_restrict_iff' measurableSet_Icc]
    rw [MeasureTheory.ae_iff]
    apply MeasureTheory.measure_mono_null _ (hfin.measure_zero MeasureTheory.volume)
    intro θ hθ
    obtain ⟨hθI, hθle⟩ := not_imp.mp hθ
    refine ⟨hθI, ?_⟩
    by_contra hA0'
    exact hθle (Real.log_le_log (norm_pos_iff.mpr hA0') (le_max_left _ _))
  -- The comparison of circle averages.
  have hle : circleAverage (fun z ↦ Real.log ‖A.eval z‖) 0 1
      ≤ circleAverage (fun z ↦ Real.log (max ‖A.eval z‖ ‖Bp.eval z‖)) 0 1 := by
    rw [Real.circleAverage_def, Real.circleAverage_def, smul_eq_mul, smul_eq_mul]
    apply mul_le_mul_of_nonneg_left _ (by positivity : (0 : ℝ) ≤ (2 * π)⁻¹)
    exact intervalIntegral.integral_mono_ae_restrict Real.two_pi_pos.le
      (Polynomial.intervalIntegrable_mahlerMeasure A) hgInt hae
  -- Circle integrability of `w ↦ logM (D_{ψ w})`, factored out as
  -- `circleIntegrable_logMahlerMeasure_derivative_mobius` above.
  have hCI1 := circleIntegrable_logMahlerMeasure_derivative_mobius R hR b hb
  -- Circle integrability of `w ↦ log ‖1 + conj b * w‖`.
  have hCI2 : CircleIntegrable (fun w ↦ Real.log ‖1 + conj b * w‖) 0 1 := by
    rw [circleIntegrable_def]
    have h := Polynomial.intervalIntegrable_mahlerMeasure (C 1 + C (conj b) * X)
    refine h.congr ?_
    intro φ _
    simp [eval_add, eval_mul, eval_C, eval_X]
  -- The chain, as explicit steps (a `calc` with mixed `≤`/`=` steps leaves a spurious
  -- `calc.step` goal here, so the transitivity is spelled out).
  have e1 : circleAverage (fun z ↦ Real.log (max ‖A.eval z‖ ‖Bp.eval z‖)) 0 1
      = circleAverage (fun z ↦ circleAverage (fun w ↦ Real.log ‖A.eval z + w * Bp.eval z‖)
          0 1) 0 1 := by
    apply Real.circleAverage_congr_sphere
    intro z _
    show Real.log (max ‖A.eval z‖ ‖Bp.eval z‖)
      = circleAverage (fun w ↦ Real.log ‖A.eval z + w * Bp.eval z‖) 0 1
    rw [← logMahlerMeasure_affine (A.eval z) (Bp.eval z), Polynomial.logMahlerMeasure_def]
    apply Real.circleAverage_congr_sphere
    intro w _
    show Real.log ‖(C (Bp.eval z) * X + C (A.eval z)).eval w‖
      = Real.log ‖A.eval z + w * Bp.eval z‖
    rw [eval_affine]
  have e2 : circleAverage (fun z ↦ circleAverage (fun w ↦ Real.log ‖A.eval z + w * Bp.eval z‖)
        0 1) 0 1
      = circleAverage (fun w ↦ circleAverage (fun z ↦ Real.log ‖A.eval z + w * Bp.eval z‖)
          0 1) 0 1 :=
    circleAverage_log_affine_swap A Bp
  have e3 : circleAverage (fun w ↦ circleAverage (fun z ↦ Real.log ‖A.eval z + w * Bp.eval z‖)
        0 1) 0 1
      = circleAverage (fun w ↦ (A + C w * Bp).logMahlerMeasure) 0 1 := by
    apply Real.circleAverage_congr_sphere
    intro w _
    exact (hPw w).symm
  have e4 : circleAverage (fun w ↦ (A + C w * Bp).logMahlerMeasure) 0 1
      = circleAverage (fun w ↦ (R * (1 - C ((w + b) / (1 + conj b * w)) * X)).derivative.logMahlerMeasure + Real.log ‖1 + conj b * w‖) 0 1 := by
    apply Real.circleAverage_congr_sphere
    intro w hw
    have hw1 : ‖w‖ = 1 := by
      rw [Metric.mem_sphere, dist_zero_right] at hw
      simpa using hw
    exact hid w hw1
  have e5 : circleAverage (fun w ↦ (R * (1 - C ((w + b) / (1 + conj b * w)) * X)).derivative.logMahlerMeasure + Real.log ‖1 + conj b * w‖) 0 1
      = circleAverage (fun w ↦ (R * (1 - C ((w + b) / (1 + conj b * w)) * X)).derivative.logMahlerMeasure) 0 1
        + circleAverage (fun w ↦ Real.log ‖1 + conj b * w‖) 0 1 :=
    Real.circleAverage_fun_add hCI1 hCI2
  have e6 : circleAverage (fun w ↦ (R * (1 - C ((w + b) / (1 + conj b * w)) * X)).derivative.logMahlerMeasure) 0 1
        + circleAverage (fun w ↦ Real.log ‖1 + conj b * w‖) 0 1
      = circleAverage (fun w ↦ (R * (1 - C ((w + b) / (1 + conj b * w)) * X)).derivative.logMahlerMeasure) 0 1 := by
    rw [hsecond, add_zero]
  rw [Polynomial.logMahlerMeasure_def]
  exact hle.trans (le_of_eq (e1.trans (e2.trans (e3.trans (e4.trans (e5.trans e6))))))


/-- Induction on the number of outside roots, in log form: the sharp bound
`log M(Q') ≤ log (deg Q) + log M(Q)` whenever `Q' ≠ 0`. -/
lemma sharp_log_aux : ∀ m : ℕ, ∀ Q : ℂ[X], Q ≠ 0 → Q.derivative ≠ 0 →
    (Q.roots.filter (fun z ↦ 1 < ‖z‖)).card ≤ m →
    Q.derivative.logMahlerMeasure ≤ Real.log Q.natDegree + Q.logMahlerMeasure := by
  intro m
  induction m with
  | zero =>
    intro Q hQ hQ' hm
    have hcard : (Q.roots.filter (fun z ↦ 1 < ‖z‖)).card = 0 := by omega
    have hroots : ∀ z ∈ Q.roots, ‖z‖ ≤ 1 := by
      intro z hz
      by_contra h
      push Not at h
      have hmem : z ∈ Q.roots.filter (fun z ↦ 1 < ‖z‖) := Multiset.mem_filter.mpr ⟨hz, h⟩
      have hne : Q.roots.filter (fun z ↦ 1 < ‖z‖) ≠ 0 := by
        intro h0
        rw [h0] at hmem
        simp at hmem
      have hpos : 0 < (Q.roots.filter (fun z ↦ 1 < ‖z‖)).card := Multiset.card_pos.mpr hne
      omega
    have hn1 : 1 ≤ Q.natDegree := by
      by_contra h
      push Not at h
      have h0 : Q.natDegree = 0 := by omega
      exact hQ' (Polynomial.derivative_eq_zero.mpr h0)
    have hexp := mahlerMeasure_derivative_le_of_roots_in_disk hQ hn1 hroots
    have hposQ : 0 < Q.mahlerMeasure := Polynomial.mahlerMeasure_pos_of_ne_zero hQ
    have hposQ' : 0 < Q.derivative.mahlerMeasure :=
      Polynomial.mahlerMeasure_pos_of_ne_zero hQ'
    have hn : (0 : ℝ) < (Q.natDegree : ℝ) := by exact_mod_cast hn1
    rw [Polynomial.logMahlerMeasure_eq_log_MahlerMeasure,
      Polynomial.logMahlerMeasure_eq_log_MahlerMeasure,
      ← Real.log_mul (ne_of_gt hn) (ne_of_gt hposQ)]
    exact Real.log_le_log hposQ' hexp
  | succ m ih =>
    intro Q hQ hQ' hm
    by_cases hle : (Q.roots.filter (fun z ↦ 1 < ‖z‖)).card ≤ m
    · exact ih Q hQ hQ' hle
    · have hcount : (Q.roots.filter (fun z ↦ 1 < ‖z‖)).card = m + 1 := by omega
      obtain ⟨z₀, hz₀mem, hz₀out⟩ : ∃ z₀, z₀ ∈ Q.roots ∧ 1 < ‖z₀‖ := by
        have hpos : 0 < (Q.roots.filter (fun z ↦ 1 < ‖z‖)).card := by omega
        obtain ⟨z₀, hz₀⟩ := Multiset.exists_mem_of_ne_zero (Multiset.card_pos.mp hpos)
        exact ⟨z₀, (Multiset.mem_filter.mp hz₀).1, (Multiset.mem_filter.mp hz₀).2⟩
      obtain ⟨R, hQR⟩ : ∃ R, Q = (X - C z₀) * R := by
        have hdvd : (X - C z₀) ∣ Q := by
          rw [Polynomial.dvd_iff_isRoot]
          exact Polynomial.mem_roots hQ |>.mp hz₀mem
        exact hdvd
      have hR : R ≠ 0 := by
        intro hR0
        rw [hQR, hR0, mul_zero] at hQ
        exact hQ rfl
      have hXne : (X - C z₀ : ℂ[X]) ≠ 0 := Polynomial.X_sub_C_ne_zero _
      have hdegQ : Q.natDegree = R.natDegree + 1 := by
        rw [hQR, Polynomial.natDegree_mul hXne hR, Polynomial.natDegree_X_sub_C]
        omega
      have hn1 : 1 ≤ Q.natDegree := by
        by_contra h
        push Not at h
        have h0 : Q.natDegree = 0 := by omega
        exact hQ' (Polynomial.derivative_eq_zero.mpr h0)
      have hz₀ne : z₀ ≠ 0 := by
        intro h
        rw [h, norm_zero] at hz₀out
        exact absurd hz₀out (by norm_num)
      have hcountR : (R.roots.filter (fun z ↦ 1 < ‖z‖)).card = m := by
        have hrootsQ : Q.roots = R.roots + {z₀} := by
          rw [hQR, Polynomial.roots_mul (by rw [← hQR]; exact hQ),
            Polynomial.roots_X_sub_C, add_comm]
        have hcard : (Q.roots.filter (fun z ↦ 1 < ‖z‖)).card
            = (R.roots.filter (fun z ↦ 1 < ‖z‖)).card + 1 := by
          rw [hrootsQ, Multiset.filter_add, Multiset.card_add]
          congr 1
          rw [Multiset.filter_singleton, ite_eq_left hz₀out]
          simp
        omega
      set b : ℂ := z₀⁻¹ with hb_def
      have hb : ‖b‖ < 1 := by
        rw [hb_def, norm_inv, inv_lt_one_iff₀]
        exact Or.inr hz₀out
      have hbne : b ≠ 0 := by rw [hb_def]; exact inv_ne_zero hz₀ne
      have hkey : (X - C z₀ : ℂ[X]) = C (-z₀) * (1 - C b * X) := by
        have h1 : (-z₀) * z₀⁻¹ = -1 := by rw [neg_mul, mul_inv_cancel₀ hz₀ne]
        rw [hb_def, mul_sub, mul_one, ← mul_assoc, ← C_mul, h1]
        simp only [map_neg, map_one, neg_mul, one_mul, sub_eq_add_neg, neg_neg]
        rw [add_comm]
      have hQPb : Q = C (-z₀) * (R * (1 - C b * X)) := by
        rw [hQR, hkey, mul_assoc, mul_comm (1 - C b * X) R]
      have hPb' : (R * (1 - C b * X)).derivative ≠ 0 := by
        intro h
        apply hQ'
        rw [hQPb, Polynomial.derivative_C_mul, h, mul_zero]
      have hQ'deriv : Q.derivative = C (-z₀) * (R * (1 - C b * X)).derivative := by
        rw [hQPb, Polynomial.derivative_C_mul]
      have hlogQ' : Q.derivative.logMahlerMeasure
          = Real.log ‖z₀‖ + (R * (1 - C b * X)).derivative.logMahlerMeasure := by
        rw [hQ'deriv,
          Polynomial.logMahlerMeasure_C_mul (show (-z₀ : ℂ) ≠ 0 by simp [hz₀ne]) hPb',
          norm_neg]
      have hlogQ : Q.logMahlerMeasure = Real.log ‖z₀‖ + R.logMahlerMeasure := by
        rw [hQR, Polynomial.logMahlerMeasure_mul_eq_add_logMahlerMeasure
          (by rw [← hQR]; exact hQ), Polynomial.logMahlerMeasure_X_sub_C,
          Real.posLog_eq_log (by rw [abs_of_nonneg (norm_nonneg _)]; exact hz₀out.le)]
      have hmob := logMahlerMeasure_derivative_mobius R hR b hb hPb'
      have hpt : ∀ w : ℂ, ‖w‖ = 1 →
          (R * (1 - C ((w + b) / (1 + conj b * w)) * X)).derivative.logMahlerMeasure
            ≤ Real.log Q.natDegree + R.logMahlerMeasure := by
        intro w hw1
        set ψ : ℂ := (w + b) / (1 + conj b * w) with hψ_def
        have hden : 1 + conj b * w ≠ 0 := by
          intro h
          have h2 : conj b * w = -1 := eq_neg_of_add_eq_zero_right h
          have h3 : ‖conj b * w‖ = 1 := by rw [h2]; simp
          rw [norm_mul, Complex.norm_conj, hw1, mul_one] at h3
          exact (ne_of_lt hb) h3
        have hwb : w + b ≠ 0 := by
          intro h
          have hnorm : ‖w‖ = ‖b‖ := by
            have h' : w = -b := eq_neg_of_add_eq_zero_left h
            rw [h']; simp
          rw [hw1] at hnorm
          exact (ne_of_lt hb) hnorm.symm
        have hψne : ψ ≠ 0 := by
          rw [hψ_def, ne_eq, div_eq_zero_iff]
          push Not
          exact ⟨hwb, hden⟩
        have hψnorm : ‖ψ‖ = 1 := by
          rw [hψ_def]
          have hnorm : ‖w + b‖ = ‖1 + conj b * w‖ := by
            have h1 : ‖1 + conj b * w‖ = ‖1 + b * conj w‖ := by
              rw [← Complex.norm_conj (1 + conj b * w)]
              congr 1
              simp [map_add, map_mul]
            have h2 : ‖w‖ * ‖1 + b * conj w‖ = ‖w + b‖ := by
              have hwc : w * conj w = 1 := by
                rw [Complex.mul_conj', hw1]
                simp
              have heq : w * (1 + b * conj w) = w + b := by
                calc w * (1 + b * conj w) = w + b * (w * conj w) := by ring
                  _ = w + b := by rw [hwc, mul_one]
              calc ‖w‖ * ‖1 + b * conj w‖ = ‖w * (1 + b * conj w)‖ := by rw [norm_mul]
                _ = ‖w + b‖ := by rw [heq]
            rw [h1, ← h2, hw1, one_mul]
          rw [norm_div, hnorm]
          exact div_self (norm_pos_iff.mpr hden).ne'
        have hPne : (R * (1 - C ψ * X)) ≠ 0 := by
          apply mul_ne_zero hR
          intro h
          have h0 := congrArg (fun p : ℂ[X] ↦ p.eval 0) h
          simp at h0
        have hP'ne : (R * (1 - C ψ * X)).derivative ≠ 0 :=
          derivative_mobius_ne_zero R hR b w hb hw1
        have hdegP : (R * (1 - C ψ * X)).natDegree = Q.natDegree := by
          rw [Polynomial.natDegree_mul hR (by
            intro h
            have h0 := congrArg (fun p : ℂ[X] ↦ p.eval 0) h
            simp at h0), natDegree_one_sub_C_mul_X, ite_eq_right hψne]
          exact hdegQ.symm
        have hcountP : ((R * (1 - C ψ * X)).roots.filter (fun z ↦ 1 < ‖z‖)).card ≤ m := by
          have hrootsP : (R * (1 - C ψ * X)).roots = R.roots + {ψ⁻¹} := by
            rw [Polynomial.roots_mul hPne]
            congr 1
            have hfac : (1 - C ψ * X : ℂ[X]) = C (-ψ) * (X - C ψ⁻¹) := by
              have h1 : (-ψ) * ψ⁻¹ = -1 := by rw [neg_mul, mul_inv_cancel₀ hψne]
              rw [mul_sub, ← C_mul, h1]
              simp only [map_neg, map_one, neg_mul, sub_eq_add_neg, neg_neg]
              rw [add_comm]
            rw [hfac, Polynomial.roots_C_mul _ (by simp [hψne] : (-ψ : ℂ) ≠ 0),
              Polynomial.roots_X_sub_C]
          rw [hrootsP, Multiset.filter_add, Multiset.card_add]
          have hsing : (({ψ⁻¹} : Multiset ℂ).filter (fun z ↦ 1 < ‖z‖)).card = 0 := by
            have hnot : ¬ (1 : ℝ) < ‖ψ⁻¹‖ := by
              rw [norm_inv, hψnorm]
              simp
            rw [Multiset.filter_singleton, ite_eq_right hnot]
            simp
          rw [hsing, add_zero]
          exact le_of_eq hcountR
        have hlogP : (R * (1 - C ψ * X)).logMahlerMeasure = R.logMahlerMeasure := by
          rw [Polynomial.logMahlerMeasure_mul_eq_add_logMahlerMeasure hPne]
          have h1 : (1 - C ψ * X : ℂ[X]) = C (-ψ) * X + C 1 := by
            simp only [map_neg, map_one, neg_mul, sub_eq_add_neg]
            rw [add_comm]
          rw [h1, logMahlerMeasure_affine 1 (-ψ), norm_one, norm_neg, hψnorm]
          simp
        have hih := ih (R * (1 - C ψ * X)) hPne hP'ne hcountP
        rw [hdegP, hlogP] at hih
        exact hih
      have havg : circleAverage (fun w ↦ (R * (1 - C ((w + b) / (1 + conj b * w)) * X)).derivative.logMahlerMeasure) 0 1
          ≤ Real.log Q.natDegree + R.logMahlerMeasure := by
        have hCI1' := circleIntegrable_logMahlerMeasure_derivative_mobius R hR b hb
        have hCI2' : CircleIntegrable
            (fun _ : ℂ ↦ Real.log Q.natDegree + R.logMahlerMeasure) 0 1 :=
          circleIntegrable_const _ 0 1
        have hmono := Real.circleAverage_mono hCI1' hCI2' (fun w hw ↦ hpt w (by
          rw [Metric.mem_sphere, dist_zero_right] at hw
          simpa using hw))
        rwa [Real.circleAverage_const] at hmono
      rw [hlogQ', hlogQ]
      have hchain := hmob.trans havg
      linarith [hchain]

/-- The sharp Mahler derivative inequality: `M(Q') ≤ deg Q * M(Q)` for `Q : ℂ[X]`. -/
theorem mahlerMeasure_derivative_le_sharp (Q : ℂ[X]) :
    Q.derivative.mahlerMeasure ≤ (Q.natDegree : ℝ) * Q.mahlerMeasure := by
  by_cases hQ : Q = 0
  · subst hQ
    simp
  by_cases hQ' : Q.derivative = 0
  · have hdeg : Q.natDegree = 0 := Polynomial.derivative_eq_zero.mp hQ'
    rw [hQ', hdeg]
    simp
  have hlog := sharp_log_aux (Q.roots.filter (fun z ↦ 1 < ‖z‖)).card Q hQ hQ' le_rfl
  have hposQ : 0 < Q.mahlerMeasure := Polynomial.mahlerMeasure_pos_of_ne_zero hQ
  have hposQ' : 0 < Q.derivative.mahlerMeasure := Polynomial.mahlerMeasure_pos_of_ne_zero hQ'
  have hn : (0 : ℝ) < (Q.natDegree : ℝ) := by
    have hn1 : 1 ≤ Q.natDegree := by
      by_contra h
      push Not at h
      have h0 : Q.natDegree = 0 := by omega
      exact hQ' (Polynomial.derivative_eq_zero.mpr h0)
    exact_mod_cast hn1
  rw [Polynomial.logMahlerMeasure_eq_log_MahlerMeasure,
    Polynomial.logMahlerMeasure_eq_log_MahlerMeasure] at hlog
  have hexp := Real.exp_le_exp.mpr hlog
  rw [Real.exp_log hposQ', Real.exp_add, Real.exp_log hn, Real.exp_log hposQ] at hexp
  exact hexp


#print axioms Erdos517Sharp.mahlerMeasure_derivative_le_sharp

end Erdos517Sharp
