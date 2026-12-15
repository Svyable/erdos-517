module

public import Erdos517Fejer.Series

/-!
# Real bounds: radius growth, multiplier lower bound, continuity and minimum of the limit
-/

open Complex Metric Set Polynomial Real Finset Filter

@[expose] public noncomputable section

namespace E517

variable {b0 : ℂ} {β : ℕ → ℂ} {e : ℕ → ℕ}

/-- Radius growth factor, uniformly bounded. -/
lemma growth_bound (hsum : Summable (fun k => (e k : ℝ)⁻¹)) (m : ℕ) (s : Finset ℕ)
    (hs : ∀ l ∈ s, 2 * m < e l) :
    ∏ l ∈ s, (1 + (3 * (m : ℝ) + 1) / ((e l : ℝ) - m)) ≤
      Real.exp ((6 * m + 2) * ∑' k, (e k : ℝ)⁻¹) := by
  have hfac : ∀ l ∈ s, (1 + (3 * (m : ℝ) + 1) / ((e l : ℝ) - m)) ≤
      Real.exp ((6 * m + 2) * (e l : ℝ)⁻¹) := by
    intro l hl
    have h1 : (2 * m : ℝ) < e l := by exact_mod_cast hs l hl
    have hel : (0 : ℝ) < e l := by linarith [Nat.cast_nonneg (α := ℝ) m]
    have h2 : (e l : ℝ) / 2 < (e l : ℝ) - m := by linarith
    have h3 : (3 * (m : ℝ) + 1) / ((e l : ℝ) - m) ≤ (6 * m + 2) * (e l : ℝ)⁻¹ := by
      rw [← div_eq_mul_inv, div_le_div_iff₀ (by linarith) hel]
      nlinarith [Nat.cast_nonneg (α := ℝ) m]
    linarith [Real.add_one_le_exp ((6 * m + 2) * (e l : ℝ)⁻¹)]
  calc ∏ l ∈ s, (1 + (3 * (m : ℝ) + 1) / ((e l : ℝ) - m))
      ≤ ∏ l ∈ s, Real.exp ((6 * m + 2) * (e l : ℝ)⁻¹) := by
        apply Finset.prod_le_prod₀
        · intro l hl
          have h1 : (2 * m : ℝ) < e l := by exact_mod_cast hs l hl
          have : (0 : ℝ) < (e l : ℝ) - m := by linarith [Nat.cast_nonneg (α := ℝ) m]
          positivity
        · exact hfac
    _ = Real.exp (∑ l ∈ s, (6 * m + 2) * (e l : ℝ)⁻¹) := (Real.exp_sum _ _).symm
    _ ≤ Real.exp ((6 * m + 2) * ∑' k, (e k : ℝ)⁻¹) := by
        apply Real.exp_le_exp.mpr
        rw [← mul_sum]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact hsum.sum_le_tsum s (fun i _ => by positivity)

lemma one_sub_ge_exp {x a : ℝ} (ha : 0 ≤ a) (hx0 : 0 ≤ x) (hx : x ≤ a / (a + 1)) :
    Real.exp (-((a + 1) * x)) ≤ 1 - x := by
  have ha1 : 0 < a + 1 := by linarith
  have h1 : 1 / (a + 1) ≤ 1 - x := by
    have : a / (a + 1) = 1 - 1 / (a + 1) := by field_simp; ring
    linarith
  have hpos : 0 < 1 - x := lt_of_lt_of_le (by positivity) h1
  have hlog := Real.one_sub_inv_le_log_of_pos hpos
  have h2 : (1 - x)⁻¹ ≤ a + 1 := by
    rw [inv_le_comm₀ hpos ha1]; rwa [one_div] at h1
  have h3 : -((a + 1) * x) ≤ Real.log (1 - x) := by
    have : 1 - (1 - x)⁻¹ = -(x * (1 - x)⁻¹) := by field_simp; ring
    rw [this] at hlog
    have : x * (1 - x)⁻¹ ≤ (a + 1) * x := by
      rw [mul_comm (a + 1)]; exact mul_le_mul_of_nonneg_left h2 hx0
    linarith
  calc Real.exp (-((a + 1) * x)) ≤ Real.exp (Real.log (1 - x)) := Real.exp_le_exp.mpr h3
    _ = 1 - x := Real.exp_log hpos

/-- Uniform lower bound for the leading multiplier. -/
lemma mult_lower (he : StrictMono e) (hsum : Summable (fun k => (e k : ℝ)⁻¹)) (K J : ℕ) :
    Real.exp (-(((e J : ℝ) + 1) * e J * ∑' k, (e k : ℝ)⁻¹)) ≤ mult e K (J + 1) J := by
  unfold mult
  set a : ℝ := ((e J : ℕ) : ℝ) with ha_def
  have ha : 0 ≤ a := Nat.cast_nonneg _
  calc Real.exp (-((a + 1) * a * ∑' k, (e k : ℝ)⁻¹))
      ≤ Real.exp (-((a + 1) * a * ∑ l ∈ Ico (J + 1) K, (e l : ℝ)⁻¹)) := by
        apply Real.exp_le_exp.mpr
        apply neg_le_neg
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact hsum.sum_le_tsum _ (fun i _ => by positivity)
    _ = ∏ l ∈ Ico (J + 1) K, Real.exp (-((a + 1) * (a / e l))) := by
        rw [← Real.exp_sum]
        congr 1
        rw [mul_sum, ← sum_neg_distrib]
        apply sum_congr rfl; intro l _; ring
    _ ≤ ∏ l ∈ Ico (J + 1) K, (1 - a / e l) := by
        apply Finset.prod_le_prod₀
        · intro l _; positivity
        · intro l hl
          have hJl : J < l := Nat.lt_of_succ_le (mem_Ico.mp hl).1
          have h1 : e J + 1 ≤ e l := he hJl
          have h1' : a + 1 ≤ (e l : ℝ) := by
            have : ((e J + 1 : ℕ) : ℝ) ≤ e l := by exact_mod_cast h1
            push_cast at this; exact this
          apply one_sub_ge_exp ha (by positivity)
          rw [div_le_div_iff₀ (by linarith) (by linarith)]
          exact mul_le_mul_of_nonneg_left h1' ha

/-- The limit function is continuous on every closed ball. -/
lemma limit_continuousOn (he : StrictMono e) {G : ℂ → ℂ}
    (hG : ∀ z, HasSum (fun k => β k * z ^ (e k)) (G z - b0)) (R : ℝ) (hR : 0 ≤ R) :
    ContinuousOn G (closedBall 0 R) := by
  have hU : TendstoUniformlyOn (fun K z => (S b0 β e K K).eval z) G atTop (closedBall 0 R) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨K0, hK0⟩ := partial_sums_unif (b0 := b0) he hG R hR hε
    rw [eventually_atTop]
    refine ⟨K0, fun K hK z hz => ?_⟩
    rw [dist_comm, dist_eq_norm]
    exact hK0 K hK z (by simpa [mem_closedBall, dist_zero_right] using hz)
  exact hU.continuousOn (Eventually.of_forall fun K => (Polynomial.continuous _).continuousOn).frequently

/-- A continuous function with no zeros on a closed annulus is bounded below there. -/
lemma annulus_min {G : ℂ → ℂ} {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R)
    (hc : ContinuousOn G (closedBall 0 R)) (hne : ∀ z : ℂ, r ≤ ‖z‖ → ‖z‖ ≤ R → G z ≠ 0) :
    ∃ μ > 0, ∀ z : ℂ, r ≤ ‖z‖ → ‖z‖ ≤ R → μ ≤ ‖G z‖ := by
  set A : Set ℂ := closedBall 0 R ∩ {z | r ≤ ‖z‖}
  have hAc : IsCompact A :=
    (isCompact_closedBall 0 R).inter_right (isClosed_le continuous_const continuous_norm)
  have hAne : A.Nonempty := ⟨(r : ℂ), by
    refine ⟨?_, ?_⟩
    · rw [mem_closedBall, dist_zero_right, norm_real, Real.norm_of_nonneg hr.le]; exact hrR
    · show r ≤ ‖(r : ℂ)‖
      rw [norm_real, Real.norm_of_nonneg hr.le]⟩
  obtain ⟨z0, hz0, hmin⟩ := hAc.exists_isMinOn hAne
    ((hc.mono inter_subset_left).norm)
  have hz0' : r ≤ ‖z0‖ ∧ ‖z0‖ ≤ R := by
    refine ⟨hz0.2, ?_⟩
    have := hz0.1; rwa [mem_closedBall, dist_zero_right] at this
  refine ⟨‖G z0‖, norm_pos_iff.mpr (hne z0 hz0'.1 hz0'.2), fun z h1 h2 => ?_⟩
  exact hmin ⟨by rwa [mem_closedBall, dist_zero_right], h1⟩

end E517
