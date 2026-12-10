module

public import Mathlib.MeasureTheory.Integral.CircleIntegral
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Topology.Connected.TotallyDisconnected
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
# Rouché's theorem for polynomials, via the argument principle

Mathlib (at the `v4.35.0-rc2` pin) has no Rouché theorem, no Hurwitz theorem and
no argument principle, so this file builds Rouché for polynomials from scratch:
the argument principle for a polynomial (the contour integral of `p'/p` around
a circle counts the zeros inside, with multiplicity), plus a straight-line
homotopy argument.

## Statements

* `Polynomial.countRootsInBall p r`: the number of zeros of `p` in the open
  disc `‖z‖ < r`, counted with multiplicity.
* `Erdos517.argumentPrinciple`: if `p ≠ 0` has no zero on the circle `‖z‖ = r`,
  then `(2 * Real.pi * I)⁻¹ * ∮ z in C(0, r), p'(z) / p(z) = countRootsInBall p r`.
* `Erdos517.rouche`: if `|f z - g z| < |g z|` for all `z` on the circle
  `‖z‖ = r`, then `f` and `g` have the same number of zeros in the disc
  `‖z‖ < r`, counted with multiplicity.

## Intended use in the Biernacki assembly (`Erdos517/Biernacki.lean`)

In `research/mahler-fejer-root-escape/PROOF.md` §3, a Taylor section `P_N` of
an entire function `F` with exactly `D` zeros must be shown to have exactly
`D` zeros in a disc `‖z‖ < r`. The comparison function there is `F` itself
(an entire function, not a polynomial), so this polynomial Rouché does not
apply to `F` directly. The assembly should instead compare `P_N` with a
*polynomial* having exactly `D` zeros in the disc, e.g. `Q * E_M` where
`Q` is the degree-`D` polynomial with `F`'s zeros as roots and `E_M` is a
Taylor section of the zero-free factor `E` in `F = Q * E`, chosen large
enough that `E_M` has no zero on the closed disc and
`|P_N - Q * E_M| < |Q * E_M|` on the circle (both follow from uniform
convergence on the circle). Then `rouche` gives
`countRootsInBall P_N r = countRootsInBall (Q * E_M) r = D`.
-/

@[expose] public section

open Complex Metric Set Filter Topology Polynomial

/-- Number of zeros of `p`, counted with multiplicity, in the open disc `‖z‖ < r`. -/
noncomputable def Polynomial.countRootsInBall (p : ℂ[X]) (r : ℝ) : ℕ :=
  (p.roots.filter fun a => ‖a‖ < r).card

namespace Erdos517

/-- The contour integral of `(z - a)⁻¹` around the circle `‖z‖ = r` is `2 * Real.pi * I`
if `a` is inside the disc and `0` if it is outside (it cannot lie on the circle). -/
theorem circleIntegral_inv_sub_of_ne {a : ℂ} {r : ℝ} (hr : 0 < r) (ha : ‖a‖ ≠ r) :
    (∮ z in C(0, r), (z - a)⁻¹) = if ‖a‖ < r then 2 * Real.pi * I else 0 := by
  rcases lt_or_gt_of_ne ha with h | h
  · split_ifs with h'
    · exact circleIntegral.integral_sub_inv_of_mem_ball (c := (0 : ℂ)) (w := a) (R := r)
        (by rw [mem_ball_zero_iff]; exact h)
    · exact (h' h).elim
  · split_ifs with h'
    · exact (not_lt.mpr h.le h').elim
    · apply Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable hr.le
        countable_empty
      · refine ContinuousOn.inv₀ ?_ ?_
        · exact continuousOn_id.sub continuousOn_const
        · intro z hz
          rw [mem_closedBall_zero_iff] at hz
          intro hza
          apply not_lt_of_ge _ h
          have : z = a := sub_eq_zero.mp hza
          rw [← this]
          exact hz
      · intro z hz
        have hz_norm : ‖z‖ < r := by
          have hzb : z ∈ ball (0 : ℂ) r := hz.1
          rwa [mem_ball_zero_iff] at hzb
        have hza : z - a ≠ 0 := by
          intro hza
          have hlt : ‖a‖ < r := by
            have : z = a := sub_eq_zero.mp hza
            rw [← this]
            exact hz_norm
          exact not_lt_of_ge h.le hlt
        exact (differentiableAt_id.sub (differentiableAt_const a)).inv hza

/-- The argument principle for polynomials, proved by strong induction on the
degree: peel off one root `a` at a time, using that `p'/p = (z - a)⁻¹ + q'/q`. -/
theorem argumentPrinciple_aux : ∀ n : ℕ, ∀ p : ℂ[X], p ≠ 0 → p.natDegree = n →
    ∀ {r : ℝ}, 0 < r → (∀ z : ℂ, ‖z‖ = r → p.eval z ≠ 0) →
    (2 * Real.pi * I)⁻¹ * ∮ z in C(0, r), (p.derivative.eval z / p.eval z)
      = (p.countRootsInBall r : ℂ) := by
  intro n
  refine Nat.strong_induction_on n ?_
  intro n IH p hp hn r hr hcirc
  rcases Nat.eq_zero_or_pos n with hn0 | hn0
  · subst hn0
    have hpC : p = Polynomial.C (p.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hn
    have hder : p.derivative = 0 := by rw [hpC, Polynomial.derivative_C]
    have hroots : p.roots = 0 := by rw [hpC, Polynomial.roots_C]
    have hint : (∮ z in C(0, r), (p.derivative.eval z / p.eval z)) = 0 := by
      have hfun : (fun z => p.derivative.eval z / p.eval z) = fun _ => (0 : ℂ) := by
        funext z
        rw [hder]
        simp
      rw [hfun]
      simp [circleIntegral]
    rw [hint]
    simp only [Polynomial.countRootsInBall, hroots, Multiset.filter_zero,
      Multiset.card_zero, Nat.cast_zero, mul_zero]
  · have hdeg : 0 < p.degree := by
      rw [← Polynomial.natDegree_pos_iff_degree_pos, hn]
      exact hn0
    obtain ⟨a, ha⟩ := IsAlgClosed.exists_root p (ne_of_gt hdeg)
    have ha0 : p.eval a = 0 := ha
    obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr ha
    have hq0 : q ≠ 0 := by
      rintro rfl
      rw [mul_zero] at hq
      exact hp hq
    have hX0 : (X : ℂ[X]) - Polynomial.C a ≠ 0 := Polynomial.X_sub_C_ne_zero a
    have hdegq : q.natDegree = n - 1 := by
      have hmul := Polynomial.natDegree_mul hX0 hq0
      rw [← hq, hn, Polynomial.natDegree_X_sub_C] at hmul
      omega
    have ha_norm : ‖a‖ ≠ r := by
      intro h
      exact hcirc a h ha0
    have hcirc_q : ∀ z : ℂ, ‖z‖ = r → q.eval z ≠ 0 := by
      intro z hz hqz
      apply hcirc z hz
      rw [hq]
      simp [hqz]
    have hIH := IH (n - 1) (by omega) q hq0 hdegq hr hcirc_q
    have hroots : p.roots = {a} + q.roots := by
      rw [hq, Polynomial.roots_mul (mul_ne_zero hX0 hq0), Polynomial.roots_X_sub_C]
    have hcount : p.countRootsInBall r
        = (if ‖a‖ < r then 1 else 0) + q.countRootsInBall r := by
      have h1 : (p.roots.filter fun a => ‖a‖ < r).card
          = (if ‖a‖ < r then 1 else 0) + (q.roots.filter fun a => ‖a‖ < r).card := by
        rw [hroots, Multiset.filter_add, Multiset.card_add]
        by_cases h : ‖a‖ < r
        · rw [Multiset.filter_singleton]
          simp [h]
        · rw [Multiset.filter_singleton]
          simp [h]
      exact h1
    have hderiv : p.derivative = q + (X - Polynomial.C a) * q.derivative := by
      rw [hq, Polynomial.derivative_mul, Polynomial.derivative_X_sub_C, one_mul]
    have hfun : Set.EqOn (fun z => p.derivative.eval z / p.eval z)
        (fun z => (z - a)⁻¹ + q.derivative.eval z / q.eval z) (sphere (0 : ℂ) r) := by
      intro z hz
      have hz_norm : ‖z‖ = r := by
        rw [mem_sphere_iff_norm] at hz
        simpa using hz
      have hpz : p.eval z ≠ 0 := hcirc z hz_norm
      have hqz : q.eval z ≠ 0 := hcirc_q z hz_norm
      have hza : z - a ≠ 0 := by
        intro h
        apply hpz
        rw [hq]
        have hze : z = a := sub_eq_zero.mp h
        simp [hze]
      have e1 : p.eval z = (z - a) * q.eval z := by
        rw [hq]
        simp
      have e2 : p.derivative.eval z = q.eval z + (z - a) * q.derivative.eval z := by
        rw [hderiv]
        simp
      show p.derivative.eval z / p.eval z
        = (z - a)⁻¹ + q.derivative.eval z / q.eval z
      rw [e1, e2]
      field_simp
    have hint1 : CircleIntegrable (fun z => (z - a)⁻¹) (0 : ℂ) r := by
      apply ContinuousOn.circleIntegrable hr.le
      refine ContinuousOn.inv₀ ?_ ?_
      · exact continuousOn_id.sub continuousOn_const
      · intro z hz
        have hz_norm : ‖z‖ = r := by
          rw [mem_sphere_iff_norm] at hz
          simpa using hz
        intro h
        apply ha_norm
        rw [← sub_eq_zero.mp h]
        exact hz_norm
    have hint2 : CircleIntegrable (fun z => q.derivative.eval z / q.eval z) (0 : ℂ) r := by
      apply ContinuousOn.circleIntegrable hr.le
      refine ContinuousOn.div ?_ ?_ ?_
      · exact (Polynomial.continuous q.derivative).continuousOn
      · exact (Polynomial.continuous q).continuousOn
      · intro z hz
        have hz_norm : ‖z‖ = r := by
          rw [mem_sphere_iff_norm] at hz
          simpa using hz
        exact hcirc_q z hz_norm
    have hsplit : (∮ z in C(0, r), (p.derivative.eval z / p.eval z))
        = (∮ z in C(0, r), (z - a)⁻¹)
          + ∮ z in C(0, r), (q.derivative.eval z / q.eval z) := by
      rw [circleIntegral.integral_congr hr.le hfun,
        circleIntegral.integral_add hint1 hint2]
    have h2pi : (2 : ℂ) * Real.pi * I ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero (by norm_num) ?_) Complex.I_ne_zero
      intro hpi
      have hnorm : ‖(Real.pi : ℂ)‖ = 0 := by rw [hpi]; simp
      have hnt : ‖(Real.pi : ℂ)‖ = |Real.pi| := RCLike.norm_ofReal Real.pi
      rw [hnt, abs_of_pos Real.pi_pos] at hnorm
      exact Real.pi_ne_zero hnorm
    have hfinal : (2 * Real.pi * I)⁻¹ * (∮ z in C(0, r), (z - a)⁻¹)
        = ((if ‖a‖ < r then 1 else 0 : ℕ) : ℂ) := by
      rw [circleIntegral_inv_sub_of_ne hr ha_norm]
      split_ifs with h
      · rw [inv_mul_cancel₀ h2pi]
        norm_num
      · simp
    calc (2 * Real.pi * I)⁻¹ * ∮ z in C(0, r), (p.derivative.eval z / p.eval z)
        = (2 * Real.pi * I)⁻¹ * (∮ z in C(0, r), (z - a)⁻¹)
            + (2 * Real.pi * I)⁻¹ * ∮ z in C(0, r), (q.derivative.eval z / q.eval z) := by
          rw [hsplit, mul_add]
      _ = ((if ‖a‖ < r then 1 else 0 : ℕ) : ℂ) + (q.countRootsInBall r : ℂ) := by
          rw [hfinal, hIH]
      _ = (p.countRootsInBall r : ℂ) := by
          rw [hcount]
          by_cases h : ‖a‖ < r <;> simp [h]

/-- The argument principle for polynomials: if `p ≠ 0` has no zero on the
circle `‖z‖ = r`, then `(2 * Real.pi * I)⁻¹ ∮ p'/p` counts the zeros of `p` inside
the disc, with multiplicity. -/
theorem argumentPrinciple (p : ℂ[X]) (hp : p ≠ 0) {r : ℝ} (hr : 0 < r)
    (hcirc : ∀ z : ℂ, ‖z‖ = r → p.eval z ≠ 0) :
    (2 * Real.pi * I)⁻¹ * ∮ z in C(0, r), (p.derivative.eval z / p.eval z)
      = (p.countRootsInBall r : ℂ) :=
  argumentPrinciple_aux p.natDegree p hp rfl hr hcirc

/-- The straight-line homotopy `h t = g + t • (f - g)` between `g` (at `t = 0`)
and `f` (at `t = 1`), as polynomials. -/
noncomputable def roucheHomotopy (f g : ℂ[X]) (t : ℝ) : ℂ[X] :=
  g + Polynomial.C (t : ℂ) * (f - g)

theorem roucheHomotopy_eval (f g : ℂ[X]) (t : ℝ) (z : ℂ) :
    (roucheHomotopy f g t).eval z = g.eval z + (t : ℂ) * (f.eval z - g.eval z) := by
  simp [roucheHomotopy]

theorem roucheHomotopy_deriv_eval (f g : ℂ[X]) (t : ℝ) (z : ℂ) :
    (roucheHomotopy f g t).derivative.eval z
      = g.derivative.eval z + (t : ℂ) * (f - g).derivative.eval z := by
  have hder : (roucheHomotopy f g t).derivative
      = g.derivative + Polynomial.C (t : ℂ) * (f - g).derivative := by
    simp [roucheHomotopy, Polynomial.derivative_mul]
  rw [hder]
  simp

/-- The homotopy never vanishes on the circle: `|h t - g| ≤ |f - g| < |g|`. -/
theorem roucheHomotopy_eval_ne_zero {f g : ℂ[X]} {r : ℝ}
    (_hg : ∀ z : ℂ, ‖z‖ = r → g.eval z ≠ 0)
    (h : ∀ z : ℂ, ‖z‖ = r → ‖f.eval z - g.eval z‖ < ‖g.eval z‖)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {z : ℂ} (hz : ‖z‖ = r) :
    (roucheHomotopy f g t).eval z ≠ 0 := by
  have hdiff : ‖(roucheHomotopy f g t).eval z - g.eval z‖ ≤ ‖f.eval z - g.eval z‖ := by
    have e : (roucheHomotopy f g t).eval z - g.eval z
        = (t : ℂ) * (f.eval z - g.eval z) := by
      rw [roucheHomotopy_eval]
      ring
    rw [e, norm_mul]
    have hnt : ‖(t : ℂ)‖ = |t| := RCLike.norm_ofReal t
    rw [hnt]
    calc |t| * ‖f.eval z - g.eval z‖
        ≤ 1 * ‖f.eval z - g.eval z‖ := by
          apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
          rw [abs_le]
          exact ⟨by linarith [ht.1], ht.2⟩
      _ = ‖f.eval z - g.eval z‖ := one_mul _
  intro hzero
  have h1 := h z hz
  have h2 : ‖(roucheHomotopy f g t).eval z - g.eval z‖ = ‖g.eval z‖ := by
    rw [hzero]
    simp
  linarith [hdiff, h1, h2]

theorem roucheHomotopy_ne_zero {f g : ℂ[X]} {r : ℝ} (hr : 0 < r)
    (hg : ∀ z : ℂ, ‖z‖ = r → g.eval z ≠ 0)
    (h : ∀ z : ℂ, ‖z‖ = r → ‖f.eval z - g.eval z‖ < ‖g.eval z‖)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    roucheHomotopy f g t ≠ 0 := by
  intro hzero
  have hz : ‖(r : ℂ)‖ = r := by
    have hnt : ‖(r : ℂ)‖ = |r| := RCLike.norm_ofReal r
    rw [hnt, abs_of_pos hr]
  have hne := roucheHomotopy_eval_ne_zero hg h ht hz
  rw [hzero] at hne
  simp at hne

/-- The contour integral `(2 * Real.pi * I)⁻¹ ∮ h t' / h t` is continuous in `t`
on `[0, 1]`, by dominated convergence for the interval integral. -/
theorem continuousOn_roucheCount {f g : ℂ[X]} {r : ℝ} (hr : 0 < r)
    (hg : ∀ z : ℂ, ‖z‖ = r → g.eval z ≠ 0)
    (h : ∀ z : ℂ, ‖z‖ = r → ‖f.eval z - g.eval z‖ < ‖g.eval z‖) :
    ContinuousOn (fun t => (2 * Real.pi * I)⁻¹
      * ∮ z in C(0, r), ((roucheHomotopy f g t).derivative.eval z
          / (roucheHomotopy f g t).eval z)) (Icc (0 : ℝ) 1) := by
  set S := sphere (0 : ℂ) r with hS
  have hSne : S.Nonempty := ⟨(r : ℂ), by
    rw [hS, mem_sphere_iff_norm]
    simp [abs_of_pos hr]⟩
  have hcontδ : ContinuousOn (fun z => ‖g.eval z‖ - ‖f.eval z - g.eval z‖) S := by
    have h2 : ContinuousOn (fun z => f.eval z - g.eval z) S :=
      ((Polynomial.continuous f).continuousOn).sub ((Polynomial.continuous g).continuousOn)
    exact ((Polynomial.continuous g).norm.continuousOn).sub h2.norm
  obtain ⟨z₀, hz₀, hmin⟩ := (isCompact_sphere (0 : ℂ) r).exists_isMinOn hSne hcontδ
  have hz₀norm : ‖z₀‖ = r := by
    have hz := hz₀
    rw [mem_sphere_iff_norm] at hz
    simpa using hz
  set δ := ‖g.eval z₀‖ - ‖f.eval z₀ - g.eval z₀‖ with hδdef
  have hδpos : 0 < δ := by
    rw [hδdef]
    have hlt := h z₀ hz₀norm
    linarith
  have hlower : ∀ t ∈ Icc (0 : ℝ) 1, ∀ z ∈ S, δ ≤ ‖(roucheHomotopy f g t).eval z‖ := by
    intro t ht z hz
    have hz_norm : ‖z‖ = r := by
      have hz' := hz
      rw [hS, mem_sphere_iff_norm] at hz'
      simpa using hz'
    have h1 : ‖(roucheHomotopy f g t).eval z - g.eval z‖ ≤ ‖f.eval z - g.eval z‖ := by
      have e : (roucheHomotopy f g t).eval z - g.eval z
          = (t : ℂ) * (f.eval z - g.eval z) := by
        rw [roucheHomotopy_eval]
        ring
      rw [e, norm_mul]
      have hnt : ‖(t : ℂ)‖ = |t| := RCLike.norm_ofReal t
      rw [hnt]
      calc |t| * ‖f.eval z - g.eval z‖
          ≤ 1 * ‖f.eval z - g.eval z‖ := by
            apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
            rw [abs_le]
            exact ⟨by linarith [ht.1], ht.2⟩
        _ = ‖f.eval z - g.eval z‖ := one_mul _
    have h2 : ‖g.eval z‖
        ≤ ‖(roucheHomotopy f g t).eval z‖
          + ‖(roucheHomotopy f g t).eval z - g.eval z‖ := by
      calc ‖g.eval z‖
          = ‖(g.eval z - (roucheHomotopy f g t).eval z)
              + (roucheHomotopy f g t).eval z‖ := by rw [sub_add_cancel]
        _ ≤ ‖g.eval z - (roucheHomotopy f g t).eval z‖
              + ‖(roucheHomotopy f g t).eval z‖ := norm_add_le _ _
        _ = ‖(roucheHomotopy f g t).eval z - g.eval z‖
              + ‖(roucheHomotopy f g t).eval z‖ := by rw [norm_sub_rev]
        _ = ‖(roucheHomotopy f g t).eval z‖
              + ‖(roucheHomotopy f g t).eval z - g.eval z‖ := by ring
    have h3 : ‖f.eval z - g.eval z‖ ≤ ‖g.eval z‖ - δ := by
      have hm : ‖g.eval z₀‖ - ‖f.eval z₀ - g.eval z₀‖
          ≤ ‖g.eval z‖ - ‖f.eval z - g.eval z‖ := hmin hz
      rw [hδdef]
      linarith
    linarith
  have hcontM : ContinuousOn
      (fun z => ‖g.derivative.eval z‖ + ‖(f - g).derivative.eval z‖) S :=
    ((Polynomial.continuous g.derivative).norm.continuousOn).add
      ((Polynomial.continuous (f - g).derivative).norm.continuousOn)
  obtain ⟨z₁, hz₁, hmax⟩ := (isCompact_sphere (0 : ℂ) r).exists_isMaxOn hSne hcontM
  set M := ‖g.derivative.eval z₁‖ + ‖(f - g).derivative.eval z₁‖ with hMdef
  have hMnn : 0 ≤ M := by
    rw [hMdef]
    exact add_nonneg (norm_nonneg _) (norm_nonneg _)
  have hupper : ∀ t ∈ Icc (0 : ℝ) 1, ∀ z ∈ S,
      ‖(roucheHomotopy f g t).derivative.eval z‖ ≤ M := by
    intro t ht z hz
    rw [roucheHomotopy_deriv_eval]
    calc ‖g.derivative.eval z + (t : ℂ) * (f - g).derivative.eval z‖
        ≤ ‖g.derivative.eval z‖ + ‖(t : ℂ) * (f - g).derivative.eval z‖ :=
          norm_add_le _ _
      _ = ‖g.derivative.eval z‖ + |t| * ‖(f - g).derivative.eval z‖ := by
          rw [norm_mul]
          have hnt : ‖(t : ℂ)‖ = |t| := RCLike.norm_ofReal t
          rw [hnt]
      _ ≤ ‖g.derivative.eval z‖ + 1 * ‖(f - g).derivative.eval z‖ := by
          have ht1 : |t| ≤ 1 := by
            rw [abs_le]
            exact ⟨by linarith [ht.1], ht.2⟩
          have hle : |t| * ‖(f - g).derivative.eval z‖
              ≤ 1 * ‖(f - g).derivative.eval z‖ :=
            mul_le_mul_of_nonneg_right ht1 (norm_nonneg _)
          linarith
      _ = ‖g.derivative.eval z‖ + ‖(f - g).derivative.eval z‖ := by rw [one_mul]
      _ ≤ M := by
        have hm : ‖g.derivative.eval z‖ + ‖(f - g).derivative.eval z‖
            ≤ ‖g.derivative.eval z₁‖ + ‖(f - g).derivative.eval z₁‖ := hmax hz
        rw [hMdef]
        exact hm
  have hbound : ∀ t ∈ Icc (0 : ℝ) 1, ∀ θ : ℝ,
      ‖deriv (circleMap 0 r) θ • ((roucheHomotopy f g t).derivative.eval (circleMap 0 r θ)
        / (roucheHomotopy f g t).eval (circleMap 0 r θ))‖ ≤ r * (M / δ) := by
    intro t ht θ
    have hz : circleMap 0 r θ ∈ S := by
      rw [hS]
      exact circleMap_mem_sphere 0 hr.le θ
    have hden : δ ≤ ‖(roucheHomotopy f g t).eval (circleMap 0 r θ)‖ := hlower t ht _ hz
    have hnum : ‖(roucheHomotopy f g t).derivative.eval (circleMap 0 r θ)‖ ≤ M :=
      hupper t ht _ hz
    have hderiv : ‖deriv (circleMap 0 r) θ‖ = r := by
      rw [deriv_circleMap, norm_mul, Complex.norm_I, mul_one,
        norm_circleMap_zero, abs_of_pos hr]
    rw [smul_eq_mul, norm_mul, hderiv]
    apply mul_le_mul_of_nonneg_left _ (le_of_lt hr)
    have hdenpos : 0 < ‖(roucheHomotopy f g t).eval (circleMap 0 r θ)‖ :=
      lt_of_lt_of_le hδpos hden
    have hle : ‖(roucheHomotopy f g t).derivative.eval (circleMap 0 r θ)‖
        / ‖(roucheHomotopy f g t).eval (circleMap 0 r θ)‖ ≤ M / δ := by
      have h1 : ‖(roucheHomotopy f g t).derivative.eval (circleMap 0 r θ)‖
          / ‖(roucheHomotopy f g t).eval (circleMap 0 r θ)‖
          ≤ M / ‖(roucheHomotopy f g t).eval (circleMap 0 r θ)‖ :=
        div_le_div_of_nonneg_right hnum (le_of_lt hdenpos)
      have h2 : M / ‖(roucheHomotopy f g t).eval (circleMap 0 r θ)‖ ≤ M / δ :=
        div_le_div_of_nonneg_left hMnn hδpos hden
      exact le_trans h1 h2
    rw [norm_div]
    exact hle
  have hmeas : ∀ t ∈ Icc (0 : ℝ) 1,
      Continuous (fun θ => deriv (circleMap 0 r) θ
        • ((roucheHomotopy f g t).derivative.eval (circleMap 0 r θ)
          / (roucheHomotopy f g t).eval (circleMap 0 r θ))) := by
    intro t ht
    have hA : Continuous (fun θ => deriv (circleMap 0 r) θ) := by
      simp only [deriv_circleMap]
      exact (continuous_circleMap 0 r).mul continuous_const
    refine hA.smul (Continuous.div ?_ ?_ ?_)
    · exact (Polynomial.continuous (roucheHomotopy f g t).derivative).comp
        (continuous_circleMap 0 r)
    · exact (Polynomial.continuous (roucheHomotopy f g t)).comp
        (continuous_circleMap 0 r)
    · intro θ
      have hθ : ‖circleMap 0 r θ‖ = r := by
        rw [norm_circleMap_zero, abs_of_pos hr]
      exact roucheHomotopy_eval_ne_zero hg h ht hθ
  have hcont_t : ∀ θ : ℝ, ∀ t₀ ∈ Icc (0 : ℝ) 1,
      ContinuousWithinAt (fun t => deriv (circleMap 0 r) θ
        • ((roucheHomotopy f g t).derivative.eval (circleMap 0 r θ)
          / (roucheHomotopy f g t).eval (circleMap 0 r θ))) (Icc (0 : ℝ) 1) t₀ := by
    intro θ t₀ ht₀
    have hθ : ‖circleMap 0 r θ‖ = r := by
      rw [norm_circleMap_zero, abs_of_pos hr]
    have hden0 : (roucheHomotopy f g t₀).eval (circleMap 0 r θ) ≠ 0 :=
      roucheHomotopy_eval_ne_zero hg h ht₀ hθ
    have hnum : ContinuousWithinAt
        (fun t => (roucheHomotopy f g t).derivative.eval (circleMap 0 r θ))
        (Icc (0 : ℝ) 1) t₀ := by
      have e : (fun t => (roucheHomotopy f g t).derivative.eval (circleMap 0 r θ))
          = fun (t : ℝ) => g.derivative.eval (circleMap 0 r θ)
            + (t : ℂ) * (f - g).derivative.eval (circleMap 0 r θ) := by
        funext t
        rw [roucheHomotopy_deriv_eval]
      rw [e]
      exact ContinuousWithinAt.add continuousWithinAt_const
        (ContinuousWithinAt.mul Complex.continuous_ofReal.continuousWithinAt
          continuousWithinAt_const)
    have hden : ContinuousWithinAt
        (fun t => (roucheHomotopy f g t).eval (circleMap 0 r θ))
        (Icc (0 : ℝ) 1) t₀ := by
      have e : (fun t => (roucheHomotopy f g t).eval (circleMap 0 r θ))
          = fun (t : ℝ) => g.eval (circleMap 0 r θ)
            + (t : ℂ) * (f.eval (circleMap 0 r θ) - g.eval (circleMap 0 r θ)) := by
        funext t
        rw [roucheHomotopy_eval]
      rw [e]
      exact ContinuousWithinAt.add continuousWithinAt_const
        (ContinuousWithinAt.mul Complex.continuous_ofReal.continuousWithinAt
          continuousWithinAt_const)
    exact (hnum.div hden hden0).const_smul (deriv (circleMap 0 r) θ)
  have key : ContinuousOn (fun t => ∫ θ in (0 : ℝ)..2 * Real.pi,
      deriv (circleMap 0 r) θ • ((roucheHomotopy f g t).derivative.eval (circleMap 0 r θ)
        / (roucheHomotopy f g t).eval (circleMap 0 r θ))) (Icc (0 : ℝ) 1) := by
    intro t₀ ht₀
    refine intervalIntegral.continuousWithinAt_of_dominated_interval
      (F := fun t θ => deriv (circleMap 0 r) θ
        • ((roucheHomotopy f g t).derivative.eval (circleMap 0 r θ)
          / (roucheHomotopy f g t).eval (circleMap 0 r θ)))
      (bound := fun _ => r * (M / δ)) ?_ ?_ ?_ ?_
    · apply eventually_nhdsWithin_of_forall
      intro t ht
      exact (hmeas t ht).aestronglyMeasurable
    · apply eventually_nhdsWithin_of_forall
      intro t ht
      apply Filter.Eventually.of_forall
      intro θ _
      exact hbound t ht θ
    · exact intervalIntegrable_const
    · apply Filter.Eventually.of_forall
      intro θ _
      exact hcont_t θ t₀ ht₀
  have hcircle : (fun t => (2 * Real.pi * I)⁻¹
      * ∮ z in C(0, r), ((roucheHomotopy f g t).derivative.eval z
          / (roucheHomotopy f g t).eval z))
      = fun t => (2 * Real.pi * I)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi,
        deriv (circleMap 0 r) θ • ((roucheHomotopy f g t).derivative.eval (circleMap 0 r θ)
          / (roucheHomotopy f g t).eval (circleMap 0 r θ)) := by
    funext t
    rfl
  rw [hcircle]
  exact key.const_mul _

/-- Rouché's theorem for polynomials: if `|f - g| < |g|` on the circle
`‖z‖ = r`, then `f` and `g` have the same number of zeros in the disc
`‖z‖ < r`, counted with multiplicity. -/
theorem rouche {f g : ℂ[X]} {r : ℝ} (hr : 0 < r)
    (hg : ∀ z : ℂ, ‖z‖ = r → g.eval z ≠ 0)
    (h : ∀ z : ℂ, ‖z‖ = r → ‖f.eval z - g.eval z‖ < ‖g.eval z‖) :
    f.countRootsInBall r = g.countRootsInBall r := by
  have h0 : roucheHomotopy f g 0 = g := by simp [roucheHomotopy]
  have h1 : roucheHomotopy f g 1 = f := by simp [roucheHomotopy]
  have hval : ∀ t ∈ Icc (0 : ℝ) 1,
      (2 * Real.pi * I)⁻¹ * ∮ z in C(0, r), ((roucheHomotopy f g t).derivative.eval z
          / (roucheHomotopy f g t).eval z)
        = ((roucheHomotopy f g t).countRootsInBall r : ℂ) := by
    intro t ht
    exact argumentPrinciple (roucheHomotopy f g t) (roucheHomotopy_ne_zero hr hg h ht) hr
      (fun z hz => roucheHomotopy_eval_ne_zero hg h ht hz)
  have hcont := continuousOn_roucheCount hr hg h
  set n : ℝ → ℤ := fun t => ((roucheHomotopy f g t).countRootsInBall r : ℤ) with hn_def
  have hcast : ContinuousOn (((↑) : ℤ → ℂ) ∘ n) (Icc (0 : ℝ) 1) := by
    apply hcont.congr
    intro t ht
    show ((n t : ℤ) : ℂ) = (2 * Real.pi * I)⁻¹
      * ∮ z in C(0, r), ((roucheHomotopy f g t).derivative.eval z
          / (roucheHomotopy f g t).eval z)
    rw [hn_def]
    dsimp only
    rw [Int.cast_natCast]
    exact (hval t ht).symm
  have hn_cont : ContinuousOn n (Icc (0 : ℝ) 1) := by
    have hemb : IsEmbedding ((↑) : ℤ → ℂ) := Complex.isClosedEmbedding_intCast.isEmbedding
    exact (hemb.continuousOn_iff).mpr hcast
  have h01 : n 0 = n 1 :=
    (isConnected_Icc (show (0 : ℝ) ≤ 1 by norm_num)).isPreconnected.constant hn_cont
      (left_mem_Icc.mpr (by norm_num)) (right_mem_Icc.mpr (by norm_num))
  have e0 : n 0 = (g.countRootsInBall r : ℤ) := by
    rw [hn_def]
    dsimp only
    rw [h0]
  have e1 : n 1 = (f.countRootsInBall r : ℤ) := by
    rw [hn_def]
    dsimp only
    rw [h1]
  rw [e0, e1] at h01
  exact_mod_cast h01.symm

end Erdos517
