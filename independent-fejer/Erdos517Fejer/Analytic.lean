module

public import Mathlib

/-!
# Analytic layer: argument integrals on circles

`argInt F R = ∮_{|z|=R} F'/F`.  The comparison lemma `argInt_eq_of_re_pos`
says that two entire functions with `Re (F/G) > 0` on the circle have the same
argument integral; for polynomials the argument integral counts roots in the
open disk (`argInt_poly`).
-/

open Complex Metric Set Filter Topology Real

@[expose] public noncomputable section

namespace E517

/-- The argument integral of `F` over the circle `|z| = R`. -/
def argInt (F : ℂ → ℂ) (R : ℝ) : ℂ := ∮ z in C(0, R), deriv F z / F z

lemma deriv_continuous_of_differentiable {F : ℂ → ℂ} (hF : Differentiable ℂ F) :
    Continuous (deriv F) :=
  continuous_iff_continuousAt.mpr fun z => ((hF.analyticAt z).deriv).continuousAt

lemma deriv_differentiable_of_differentiable {F : ℂ → ℂ} (hF : Differentiable ℂ F) :
    Differentiable ℂ (deriv F) :=
  fun z => ((hF.analyticAt z).deriv).differentiableAt

lemma circleIntegrable_logDeriv {F : ℂ → ℂ} (hF : Differentiable ℂ F) {R : ℝ}
    (hne : ∀ z ∈ sphere (0 : ℂ) |R|, F z ≠ 0) :
    CircleIntegrable (fun z => deriv F z / F z) 0 R := by
  apply ContinuousOn.circleIntegrable'
  exact ((deriv_continuous_of_differentiable hF).continuousOn).div hF.continuous.continuousOn hne

/-- **Comparison lemma.** If `Re (F z / G z) > 0` on the circle, the argument integrals agree. -/
theorem argInt_eq_of_re_pos {F G : ℂ → ℂ} (hF : Differentiable ℂ F) (hG : Differentiable ℂ G)
    {R : ℝ} (hpos : ∀ z ∈ sphere (0 : ℂ) |R|, 0 < (F z / G z).re) :
    argInt F R = argInt G R := by
  have hG0 : ∀ z ∈ sphere (0 : ℂ) |R|, G z ≠ 0 := fun z hz h => by
    have := hpos z hz; simp [h] at this
  have hF0 : ∀ z ∈ sphere (0 : ℂ) |R|, F z ≠ 0 := fun z hz h => by
    have := hpos z hz; simp [h] at this
  have key : (∮ z in C(0, R), (deriv F z / F z - deriv G z / G z)) = 0 := by
    apply circleIntegral.integral_eq_zero_of_hasDerivWithinAt'
      (f := fun z => Complex.log (F z / G z))
    intro z hz
    apply HasDerivAt.hasDerivWithinAt
    have hφ : HasDerivAt (fun w => F w / G w)
        ((deriv F z * G z - F z * deriv G z) / (G z) ^ 2) z :=
      (hF z).hasDerivAt.div (hG z).hasDerivAt (hG0 z hz)
    have hslit : F z / G z ∈ slitPlane := mem_slitPlane_iff.mpr (Or.inl (hpos z hz))
    have h2 := hφ.clog hslit
    convert h2 using 1
    have h1 := hF0 z hz
    have h3 := hG0 z hz
    field_simp
  rw [circleIntegral.integral_sub (circleIntegrable_logDeriv hF hF0)
    (circleIntegrable_logDeriv hG hG0)] at key
  exact sub_eq_zero.mp key

/-- Rouché-type sufficient condition for positivity of the real part. -/
lemma re_div_pos_of_norm_sub_lt {a b : ℂ} (h : ‖a - b‖ < ‖b‖) : 0 < (a / b).re := by
  have hb : b ≠ 0 := by
    intro hb; rw [hb, norm_zero] at h; exact (not_lt.mpr (norm_nonneg _)) h
  have h1 : ‖a / b - 1‖ < 1 := by
    rw [div_sub_one hb, norm_div]
    exact (div_lt_one (norm_pos_iff.mpr hb)).mpr h
  have h2 : (a / b).re = 1 + (a / b - 1).re := by simp
  have h3 : |(a / b - 1).re| ≤ ‖a / b - 1‖ := abs_re_le_norm _
  have h4 := neg_abs_le (a / b - 1).re
  linarith

lemma circleIntegral_inv_sub (a : ℂ) {R : ℝ} (hR : 0 < R) (ha : ‖a‖ ≠ R) :
    (∮ z in C(0, R), (z - a)⁻¹) = if ‖a‖ < R then 2 * π * I else 0 := by
  split_ifs with h
  · exact circleIntegral.integral_sub_inv_of_mem_ball (mem_ball_zero_iff.mpr h)
  · have hlt : R < ‖a‖ := lt_of_le_of_ne (not_lt.mp h) (Ne.symm ha)
    apply circleIntegral_eq_zero_of_differentiable_on_off_countable hR.le countable_empty
    · apply ContinuousOn.inv₀ (continuousOn_id.sub continuousOn_const)
      intro z hz
      rw [mem_closedBall, dist_zero_right] at hz
      intro h0
      have : z = a := sub_eq_zero.mp h0
      rw [this] at hz; linarith
    · intro z hz
      rw [Set.mem_sdiff, mem_ball, dist_zero_right] at hz
      apply DifferentiableAt.inv (differentiableAt_id.sub (differentiableAt_const _))
      intro h0
      have : z = a := sub_eq_zero.mp h0
      rw [this] at hz; linarith [hz.1]

lemma circleIntegral_multiset_sum (s : Multiset ℂ) {R : ℝ} (hR : 0 < R)
    (hs : ∀ r ∈ s, ‖r‖ ≠ R) :
    CircleIntegrable (fun z => (s.map fun r => (z - r)⁻¹).sum) 0 R ∧
    (∮ z in C(0, R), (s.map fun r => (z - r)⁻¹).sum) =
      2 * π * I * ((s.filter (fun r => ‖r‖ < R)).card : ℂ) := by
  induction s using Multiset.induction_on with
  | empty =>
    refine ⟨by simp [CircleIntegrable], ?_⟩
    simp [circleIntegral]
  | cons a s ih =>
    have ha : ‖a‖ ≠ R := hs a (Multiset.mem_cons_self a s)
    obtain ⟨hint, hval⟩ := ih (fun r hr => hs r (Multiset.mem_cons_of_mem hr))
    have hinta : CircleIntegrable (fun z => (z - a)⁻¹) 0 R := by
      rw [circleIntegrable_sub_inv_iff]
      right
      rw [mem_sphere, dist_zero_right, abs_of_pos hR]
      exact ha
    simp only [Multiset.map_cons, Multiset.sum_cons]
    refine ⟨hinta.add hint, ?_⟩
    rw [circleIntegral.integral_add hinta hint, hval, circleIntegral_inv_sub a hR ha,
      Multiset.filter_cons]
    split_ifs with h
    · simp [Multiset.card_cons]; ring
    · simp

/-- For a polynomial with no root on the circle, the argument integral counts roots inside. -/
theorem argInt_poly {Q : Polynomial ℂ} (hQ : Q ≠ 0) {R : ℝ} (hR : 0 < R)
    (hroots : ∀ r ∈ Q.roots, ‖r‖ ≠ R) :
    argInt (fun z => Q.eval z) R =
      2 * π * I * ((Q.roots.filter (fun r => ‖r‖ < R)).card : ℂ) := by
  unfold argInt
  have heq : EqOn (fun z => deriv (fun z => Q.eval z) z / Q.eval z)
      (fun z => (Q.roots.map fun r => (z - r)⁻¹).sum) (sphere 0 R) := by
    intro z hz
    have hz' : ‖z‖ = R := by simpa [mem_sphere, dist_zero_right] using hz
    have hz0 : Q.eval z ≠ 0 := by
      intro h0
      exact hroots z ((Polynomial.mem_roots hQ).mpr h0) hz'
    simp only [Polynomial.deriv]
    rw [(IsAlgClosed.splits Q).eval_derivative_div_eval_of_ne_zero hz0]
    simp [one_div]
  rw [circleIntegral.integral_congr hR.le heq]
  exact (circleIntegral_multiset_sum Q.roots hR hroots).2

lemma eval_ne_zero_of_re_pos {P Q : Polynomial ℂ} {z : ℂ} (h : 0 < (P.eval z / Q.eval z).re) :
    P.eval z ≠ 0 ∧ Q.eval z ≠ 0 := by
  constructor <;> intro h0 <;> simp [h0] at h

/-- Root counts of two polynomials agree in a disk when `Re (P/Q) > 0` on its boundary. -/
theorem card_roots_eq_of_re_pos {P Q : Polynomial ℂ} (hP : P ≠ 0) (hQ : Q ≠ 0) {R : ℝ}
    (hR : 0 < R) (hpos : ∀ z ∈ sphere (0 : ℂ) R, 0 < (P.eval z / Q.eval z).re) :
    (P.roots.filter (fun r => ‖r‖ < R)).card = (Q.roots.filter (fun r => ‖r‖ < R)).card := by
  have hpos' : ∀ z ∈ sphere (0 : ℂ) |R|, 0 < (P.eval z / Q.eval z).re := by
    rw [abs_of_pos hR]; exact hpos
  have hrP : ∀ r ∈ P.roots, ‖r‖ ≠ R := by
    intro r hr hrR
    have hs : r ∈ sphere (0 : ℂ) R := by simpa [mem_sphere, dist_zero_right] using hrR
    exact (eval_ne_zero_of_re_pos (hpos r hs)).1 ((Polynomial.mem_roots hP).mp hr)
  have hrQ : ∀ r ∈ Q.roots, ‖r‖ ≠ R := by
    intro r hr hrR
    have hs : r ∈ sphere (0 : ℂ) R := by simpa [mem_sphere, dist_zero_right] using hrR
    exact (eval_ne_zero_of_re_pos (hpos r hs)).2 ((Polynomial.mem_roots hQ).mp hr)
  have h := argInt_eq_of_re_pos (Polynomial.differentiable P) (Polynomial.differentiable Q) hpos'
  rw [argInt_poly hP hR hrP, argInt_poly hQ hR hrQ] at h
  have h2 : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  exact_mod_cast mul_left_cancel₀ h2 h

/-- Root count of a polynomial versus argument integral of an entire function. -/
theorem card_roots_eq_argInt_of_re_pos {P : Polynomial ℂ} (hP : P ≠ 0) {G : ℂ → ℂ}
    (hG : Differentiable ℂ G) {R : ℝ} (hR : 0 < R)
    (hpos : ∀ z ∈ sphere (0 : ℂ) R, 0 < (P.eval z / G z).re) :
    2 * π * I * ((P.roots.filter (fun r => ‖r‖ < R)).card : ℂ) = argInt G R := by
  have hpos' : ∀ z ∈ sphere (0 : ℂ) |R|, 0 < (P.eval z / G z).re := by
    rw [abs_of_pos hR]; exact hpos
  have hrP : ∀ r ∈ P.roots, ‖r‖ ≠ R := by
    intro r hr hrR
    have hs : r ∈ sphere (0 : ℂ) R := by simpa [mem_sphere, dist_zero_right] using hrR
    have := hpos r hs
    rw [(Polynomial.mem_roots hP).mp hr, zero_div, zero_re] at this
    exact lt_irrefl 0 this
  rw [← argInt_poly hP hR hrP]
  exact argInt_eq_of_re_pos (Polynomial.differentiable P) hG hpos'

/-- Argument integrals of an entire function agree on circles bounding a zero-free annulus. -/
theorem argInt_annulus {G : ℂ → ℂ} (hG : Differentiable ℂ G) {r R : ℝ} (hr : 0 < r)
    (hrR : r ≤ R) (hne : ∀ z : ℂ, r ≤ ‖z‖ → ‖z‖ ≤ R → G z ≠ 0) :
    argInt G R = argInt G r := by
  unfold argInt
  apply circleIntegral_eq_of_differentiable_on_annulus_off_countable hr hrR countable_empty
  · apply ((deriv_continuous_of_differentiable hG).continuousOn).div hG.continuous.continuousOn
    intro z hz
    rw [Set.mem_sdiff, mem_closedBall, dist_zero_right, mem_ball, dist_zero_right, not_lt] at hz
    exact hne z hz.2 hz.1
  · intro z hz
    rw [Set.mem_sdiff, Set.mem_sdiff, mem_ball, dist_zero_right, mem_closedBall, dist_zero_right,
      not_le] at hz
    exact ((deriv_differentiable_of_differentiable hG) z).div (hG z)
      (hne z hz.1.2.le hz.1.1.le)

end E517
