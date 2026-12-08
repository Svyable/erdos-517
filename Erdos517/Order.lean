module

public import Mathlib.Analysis.Complex.BorelCaratheodory
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.TaylorSeries

/-!
# An entire function with polynomially bounded real part is a polynomial

If `q` is entire and `Re q z ≤ K + ‖z‖ ^ ρ` for all `z`, then `q` is a polynomial of degree at
most `ρ`. The proof is Borel–Carathéodory followed by Cauchy's estimates.
-/

@[expose] public section

open Polynomial Metric Nat

namespace Erdos517.Polya

/-- Borel–Carathéodory on `‖z‖ ≤ r` with the disc of radius `2r`. -/
theorem norm_le_of_re_le {q : ℂ → ℂ} (hq : Differentiable ℂ q) {ρ : ℕ} {K : ℝ}
    (hre : ∀ z, (q z).re ≤ K + ‖z‖ ^ ρ) {r : ℝ} (hr : 0 < r) {z : ℂ} (hz : ‖z‖ ≤ r) :
    ‖q z‖ ≤ 2 * (max K 1 + (2 * r) ^ ρ) + 3 * ‖q 0‖ := by
  set M := max K 1 + (2 * r) ^ ρ
  have hM : 0 < M := by positivity
  have hmaps : Set.MapsTo q (ball (0 : ℂ) (2 * r)) {w | w.re ≤ M} := by
    intro w hw
    rw [mem_ball_zero_iff] at hw
    have : ‖w‖ ^ ρ ≤ (2 * r) ^ ρ := pow_le_pow_left₀ (norm_nonneg w) hw.le ρ
    show (q w).re ≤ M
    linarith [hre w, le_max_left K 1]
  have hzb : z ∈ ball (0 : ℂ) (2 * r) := by rw [mem_ball_zero_iff]; linarith
  have hBC := Complex.borelCaratheodory hM hq.differentiableOn hmaps (by positivity) hzb
  have hden : r ≤ 2 * r - ‖z‖ := by linarith
  have hpos : 0 < 2 * r - ‖z‖ := by linarith
  have h1 : 2 * M * ‖z‖ / (2 * r - ‖z‖) ≤ 2 * M := by
    rw [div_le_iff₀ hpos]; nlinarith [norm_nonneg z]
  have h2 : ‖q 0‖ * (2 * r + ‖z‖) / (2 * r - ‖z‖) ≤ 3 * ‖q 0‖ := by
    rw [div_le_iff₀ hpos]; nlinarith [norm_nonneg (q 0), norm_nonneg z]
  linarith

/-- High derivatives at the origin vanish. -/
theorem iteratedDeriv_eq_zero_of_re_le {q : ℂ → ℂ} (hq : Differentiable ℂ q) {ρ : ℕ} {K : ℝ}
    (hre : ∀ z, (q z).re ≤ K + ‖z‖ ^ ρ) {m : ℕ} (hm : ρ < m) : iteratedDeriv m q 0 = 0 := by
  set A := 2 * max K 1 + 2 * 2 ^ ρ + 3 * ‖q 0‖
  have hA : 0 ≤ A := by positivity
  -- For `r ≥ 1`, `‖q‖ ≤ A r^ρ` on the circle of radius `r`, so `‖q^{(m)}(0)‖ r ≤ m! A`.
  have hbound : ∀ r : ℝ, 1 ≤ r → ‖iteratedDeriv m q 0‖ * r ≤ m ! * A := by
    intro r hr
    have hr0 : 0 < r := by linarith
    have hrρ : 1 ≤ r ^ ρ := one_le_pow₀ hr
    have hC : ∀ z ∈ sphere (0 : ℂ) r, ‖q z‖ ≤ A * r ^ ρ := by
      intro z hz
      rw [mem_sphere_zero_iff_norm] at hz
      have := norm_le_of_re_le hq hre hr0 hz.le
      have e : (2 * r) ^ ρ = 2 ^ ρ * r ^ ρ := mul_pow 2 r ρ
      have h1 : max K 1 ≤ max K 1 * r ^ ρ := le_mul_of_one_le_right (by positivity) hrρ
      have h3 : ‖q 0‖ ≤ ‖q 0‖ * r ^ ρ := le_mul_of_one_le_right (norm_nonneg _) hrρ
      simp only [A]
      nlinarith
    have hc := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le m hr0 hq.diffContOnCl hC
    have hpow : r ^ ρ * r ≤ r ^ m := by
      rw [← pow_succ]; exact pow_le_pow_right₀ hr hm
    have hrm : 0 < r ^ m := by positivity
    rw [le_div_iff₀ hrm] at hc
    have hfac : (0 : ℝ) ≤ m ! := by positivity
    nlinarith [norm_nonneg (iteratedDeriv m q 0)]
  by_contra hne
  have hε : 0 < ‖iteratedDeriv m q 0‖ := norm_pos_iff.mpr hne
  set r := max 1 (m ! * A / ‖iteratedDeriv m q 0‖ + 1)
  have h1 := hbound r (le_max_left _ _)
  have h2 : m ! * A / ‖iteratedDeriv m q 0‖ + 1 ≤ r := le_max_right _ _
  rw [div_add_one hε.ne', div_le_iff₀ hε] at h2
  nlinarith

/-- An entire function whose real part is bounded by `K + ‖z‖^ρ` is a polynomial. -/
theorem exists_poly_of_re_le {q : ℂ → ℂ} (hq : Differentiable ℂ q) {ρ : ℕ} {K : ℝ}
    (hre : ∀ z, (q z).re ≤ K + ‖z‖ ^ ρ) : ∃ Q : ℂ[X], ∀ z, q z = Q.eval z := by
  set Q : ℂ[X] := ∑ m ∈ Finset.range (ρ + 1),
    C ((m ! : ℂ)⁻¹ * iteratedDeriv m q 0) * X ^ m
  refine ⟨Q, fun z => ?_⟩
  have hs := Complex.hasSum_taylorSeries_of_entire hq 0 z
  have hz : ∀ m ∉ Finset.range (ρ + 1),
      (m ! : ℂ)⁻¹ • (z - 0) ^ m • iteratedDeriv m q 0 = 0 := by
    intro m hm
    rw [Finset.mem_range, not_lt] at hm
    rw [iteratedDeriv_eq_zero_of_re_le hq hre (by omega), smul_zero, smul_zero]
  have := hs.unique (hasSum_sum_of_ne_finset_zero hz)
  rw [this]
  simp only [Q, eval_finset_sum, eval_mul, eval_C, eval_pow, eval_X, sub_zero, smul_eq_mul]
  refine Finset.sum_congr rfl fun m _ => by ring

end Erdos517.Polya
