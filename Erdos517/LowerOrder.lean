module

public import Erdos517.Main
public import Mathlib.Analysis.Complex.AbsMax

/-!
# Finite lower order for Erdős #517
The Cauchy estimate uses only a cofinal sequence of radii. The statement matches
Formal Conjectures PR #9698 (Apache-2.0) and the case credited there to Sons (1970).
-/

@[expose] public section

open Polynomial Metric Nat Filter Set

namespace Erdos517.Polya

theorem norm_le_of_re_le_on_disk {q : ℂ → ℂ} (hq : Differentiable ℂ q) {ρ : ℕ} {K : ℝ}
    {r : ℝ} (hr : 0 < r) (hre : ∀ w ∈ ball (0 : ℂ) (2 * r),
      (q w).re ≤ K + (2 * r) ^ ρ) {z : ℂ} (hz : ‖z‖ ≤ r) :
    ‖q z‖ ≤ 2 * (max K 1 + (2 * r) ^ ρ) + 3 * ‖q 0‖ := by
  set M := max K 1 + (2 * r) ^ ρ
  have hM : 0 < M := by positivity
  have hmaps : Set.MapsTo q (ball (0 : ℂ) (2 * r)) {w | w.re ≤ M} := by
    intro w hw
    show (q w).re ≤ M
    linarith [hre w hw, le_max_left K 1]
  have hzb : z ∈ ball (0 : ℂ) (2 * r) := by rw [mem_ball_zero_iff]; linarith
  have hBC := Complex.borelCaratheodory hM hq.differentiableOn hmaps (by positivity) hzb
  have hden : r ≤ 2 * r - ‖z‖ := by linarith
  have hpos : 0 < 2 * r - ‖z‖ := by linarith
  have h1 : 2 * M * ‖z‖ / (2 * r - ‖z‖) ≤ 2 * M := by
    rw [div_le_iff₀ hpos]; nlinarith [norm_nonneg z]
  have h2 : ‖q 0‖ * (2 * r + ‖z‖) / (2 * r - ‖z‖) ≤ 3 * ‖q 0‖ := by
    rw [div_le_iff₀ hpos]; nlinarith [norm_nonneg (q 0), norm_nonneg z]
  linarith

theorem iteratedDeriv_eq_zero_of_cofinal_disks {q : ℂ → ℂ} (hq : Differentiable ℂ q) {ρ : ℕ} {K : ℝ}
    (hre : ∀ T : ℝ, ∃ r : ℝ, 1 ≤ r ∧ T ≤ r ∧
      ∀ w ∈ ball (0 : ℂ) (2 * r), (q w).re ≤ K + (2 * r) ^ ρ) {m : ℕ} (hm : ρ < m) : iteratedDeriv m q 0 = 0 := by
  set A := 2 * max K 1 + 2 * 2 ^ ρ + 3 * ‖q 0‖
  have hA : 0 ≤ A := by positivity
  -- For `r ≥ 1`, `‖q‖ ≤ A r^ρ` on the circle of radius `r`, so `‖q^{(m)}(0)‖ r ≤ m! A`.
  have hbound : ∀ r : ℝ, 1 ≤ r → (∀ w ∈ ball (0 : ℂ) (2 * r),
      (q w).re ≤ K + (2 * r) ^ ρ) → ‖iteratedDeriv m q 0‖ * r ≤ m ! * A := by
    intro r hr hdisk
    have hr0 : 0 < r := by linarith
    have hrρ : 1 ≤ r ^ ρ := one_le_pow₀ hr
    have hC : ∀ z ∈ sphere (0 : ℂ) r, ‖q z‖ ≤ A * r ^ ρ := by
      intro z hz
      rw [mem_sphere_zero_iff_norm] at hz
      have := norm_le_of_re_le_on_disk hq hr0 hdisk hz.le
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
  obtain ⟨r, hr, h2, hdisk⟩ := hre (m ! * A / ‖iteratedDeriv m q 0‖ + 1)
  have h1 := hbound r hr hdisk
  rw [div_add_one hε.ne', div_le_iff₀ hε] at h2
  nlinarith

theorem exists_poly_of_cofinal_disks {q : ℂ → ℂ} (hq : Differentiable ℂ q) {ρ : ℕ} {K : ℝ}
    (hre : ∀ T : ℝ, ∃ r : ℝ, 1 ≤ r ∧ T ≤ r ∧
      ∀ w ∈ ball (0 : ℂ) (2 * r), (q w).re ≤ K + (2 * r) ^ ρ) : ∃ Q : ℂ[X], ∀ z, q z = Q.eval z := by
  set Q : ℂ[X] := ∑ m ∈ Finset.range (ρ + 1),
    C ((m ! : ℂ)⁻¹ * iteratedDeriv m q 0) * X ^ m
  refine ⟨Q, fun z => ?_⟩
  have hs := Complex.hasSum_taylorSeries_of_entire hq 0 z
  have hz : ∀ m ∉ Finset.range (ρ + 1),
      (m ! : ℂ)⁻¹ • (z - 0) ^ m • iteratedDeriv m q 0 = 0 := by
    intro m hm
    rw [Finset.mem_range, not_lt] at hm
    rw [iteratedDeriv_eq_zero_of_cofinal_disks hq hre (by omega), smul_zero, smul_zero]
  have := hs.unique (hasSum_sum_of_ne_finset_zero hz)
  rw [this]
  simp only [Q, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, sub_zero, smul_eq_mul]
  refine Finset.sum_congr rfl fun m _ => by ring

theorem exists_poly_exp_poly_of_finite_lower_order {f : ℂ → ℂ} (hf : Differentiable ℂ f) 
    (hlower : ∃ ρ : ℝ, 0 < ρ ∧ ∀ R : ℝ, ∃ r : ℝ,
      1 ≤ r ∧ R ≤ r ∧ ∀ w : ℂ, ‖w‖ = r → ‖f w‖ ≤ Real.exp (r ^ ρ)) {w : ℂ} (hne : ∃ z, f z ≠ w)
    (hfin : {x | f x = w}.Finite) :
    ∃ P Q : ℂ[X], P ≠ 0 ∧ ∀ z, f z = w + P.eval z * Complex.exp (Q.eval z) := by
  set g : ℂ → ℂ := fun z => f z - w
  have hg : Differentiable ℂ g := hf.sub_const w
  have hgne : ∃ z, g z ≠ 0 := by
    obtain ⟨z, hz⟩ := hne; exact ⟨z, sub_ne_zero.mpr hz⟩
  have hgfin : {z | g z = 0}.Finite := by
    simpa [g, sub_eq_zero] using hfin
  obtain ⟨P, q, hq, ⟨R, hR⟩, hgq⟩ := exists_poly_mul_exp hg hgne hgfin
  have hP : P ≠ 0 := by
    rintro rfl
    obtain ⟨z, hz⟩ := hgne
    exact hz (by simp [hgq z])
  obtain ⟨σ, _, hσ⟩ := hlower
  let ρ : ℕ := ⌈σ⌉₊
  let A : ℝ := 1 + ‖w‖
  have hA : 0 < A := by dsimp [A]; positivity
  have hre : ∀ T : ℝ, ∃ r : ℝ, 1 ≤ r ∧ T ≤ r ∧
      ∀ z ∈ ball (0 : ℂ) (2 * r), (q z).re ≤ Real.log A + (2 * r) ^ ρ := by
    intro T
    obtain ⟨s, hs1, hs, hsphere⟩ := hσ (max R (max 2 (2 * T)))
    have hs0 : 0 < s := by linarith
    have hRs : R ≤ s := (le_max_left _ _).trans hs
    have h2s : 2 ≤ s := (le_max_left (2 : ℝ) _).trans ((le_max_right R _).trans hs)
    have hTs : 2 * T ≤ s := (le_max_right (2 : ℝ) _).trans ((le_max_right R _).trans hs)
    refine ⟨s / 2, by linarith, by linarith, ?_⟩
    rw [show 2 * (s / 2) = s by ring]
    intro z hz
    have hsrpow : s ^ σ ≤ s ^ ρ := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hs1 (Nat.le_ceil σ)
    have hexp : ‖Complex.exp (q z)‖ ≤ Real.exp (Real.log A + s ^ ρ) := by
      refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
        hq.cexp.diffContOnCl (fun v hv => ?_) (subset_closure hz)
      rw [frontier_ball (0 : ℂ) (ne_of_gt hs0), mem_sphere_zero_iff_norm] at hv
      have hp : 1 ≤ ‖P.eval v‖ := hR v (by simpa [hv] using hRs)
      have hf' := (hsphere v hv).trans (Real.exp_le_exp.mpr hsrpow)
      have hg' : ‖g v‖ = ‖P.eval v‖ * ‖Complex.exp (q v)‖ := by rw [hgq v, norm_mul]
      rw [Real.exp_add, Real.exp_log hA]
      calc
        ‖Complex.exp (q v)‖ ≤ ‖P.eval v‖ * ‖Complex.exp (q v)‖ :=
          le_mul_of_one_le_left (norm_nonneg _) hp
        _ = ‖g v‖ := hg'.symm
        _ ≤ ‖f v‖ + ‖w‖ := norm_sub_le _ _
        _ ≤ Real.exp (s ^ ρ) + ‖w‖ := by linarith only [hf']
        _ ≤ A * Real.exp (s ^ ρ) := by
          have h1 : 1 ≤ Real.exp (s ^ ρ) := Real.one_le_exp (by positivity)
          dsimp [A]
          nlinarith [mul_nonneg (norm_nonneg w) (sub_nonneg.mpr h1)]
    rw [Complex.norm_exp] at hexp
    exact Real.exp_le_exp.mp hexp
  obtain ⟨Q, hQ⟩ := exists_poly_of_cofinal_disks hq hre
  refine ⟨P, Q, hP, fun z => ?_⟩
  have := hgq z
  rw [hQ] at this
  simp only [g] at this
  linear_combination this

theorem infinite_preimage_of_finite_lower_order {f : ℂ → ℂ} {n : ℕ → ℕ} (hn : StrictMono n)
    (hgap : ∀ D : ℕ, ∃ᶠ k in atTop, D < n (k + 1) - n k)
    {a : ℕ → ℂ} (ha : ∀ k, a k ≠ 0) (hf : ∀ z, HasSum (fun k => a k * z ^ n k) (f z))
    (hlower : ∃ ρ : ℝ, 0 < ρ ∧ ∀ R : ℝ, ∃ r : ℝ,
      1 ≤ r ∧ R ≤ r ∧ ∀ w : ℂ, ‖w‖ = r → ‖f w‖ ≤ Real.exp (r ^ ρ)) (w : ℂ) :
    {x : ℂ | f x = w}.Infinite := by
  intro hfin
  have hdiff : Differentiable ℂ f := differentiable_of_hasSum (hasSum_extend hn.injective hf)
  obtain ⟨hcoef, hgapc⟩ := taylorCoeff_of_lacunary hn.injective hf
  -- `f` is not constant: its coefficient at `n 1 ≥ 1` is `a 1 ≠ 0`.
  have hne : ∃ z, f z ≠ w := by
    by_contra! hconst
    have hfw : f = fun _ => w := funext hconst
    have h1 : 0 < n 1 := lt_of_le_of_lt (Nat.zero_le _) (hn zero_lt_one)
    have := hcoef 1
    rw [hfw, taylorCoeff, iteratedDeriv_const, ite_eq_right h1.ne', mul_zero] at this
    exact ha 1 this.symm
  obtain ⟨P, Q, hP, hPQ⟩ := exists_poly_exp_poly_of_finite_lower_order hdiff hlower hne hfin
  obtain ⟨D, T, hDT⟩ := eq_zero_of_window P Q hP w _ (coeffIdentity_of_eq P Q w hPQ)
  obtain ⟨k, hk, hkT⟩ := ((hgap D).and_eventually (eventually_ge_atTop T)).exists
  have hTk : T ≤ n (k + 1) := le_trans hkT (le_trans (hn.id_le k) (hn.monotone (Nat.le_succ k)))
  have := hDT (n (k + 1)) hTk fun j hj1 hj2 => by
    apply hgapc
    rintro ⟨i, rfl⟩
    have hik : n k < n i := by omega
    have hik' : n i < n (k + 1) := hj2
    rw [hn.lt_iff_lt] at hik hik'
    omega
  rw [hcoef] at this
  exact ha _ this

end Erdos517.Polya

namespace Erdos517

theorem erdos_517.variants.finite_lower_order {f : ℂ → ℂ} {n : ℕ → ℕ} (hn : HasFabryGaps n)
    {a : ℕ → ℂ} (ha : ∀ k, a k ≠ 0) (hf : ∀ z, HasSum (fun k => a k * z ^ n k) (f z))
    (hlower : ∃ ρ : ℝ, 0 < ρ ∧ ∀ R : ℝ, ∃ r : ℝ,
      1 ≤ r ∧ R ≤ r ∧ ∀ w : ℂ, ‖w‖ = r → ‖f w‖ ≤ Real.exp (r ^ ρ)) (z : ℂ) :
    {x : ℂ | f x = z}.Infinite :=
  Polya.infinite_preimage_of_finite_lower_order hn.1
    (Polya.gaps_unbounded_of_hasFabryGaps hn.1 hn.2) ha hf hlower z


end Erdos517

