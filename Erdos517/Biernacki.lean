module

public import Erdos517.RootEscape
public import Erdos517.Rouche
public import Erdos517.Factor
public import Erdos517.Coeff
public import Erdos517.Defs
public import Erdos517.Mahler
public import Erdos517.MahlerDerivativeSharp
public import Mathlib.Analysis.Complex.TaylorSeries
public import Mathlib.Analysis.Analytic.Basic

/-!
# The Fejér variant of Erdős 517 (Biernacki 1928)

If `f(z) = ∑ₖ aₖ z^{nₖ}` is entire with every `aₖ ≠ 0` and `∑ 1 / nₖ < ∞`
(Fejér gaps), then `f` takes every value infinitely often. This is the
classical theorem of Biernacki (1928); the proof here follows
`research/mahler-fejer-root-escape/PROOF.md` §3, via the root-escape bound (3)
(`Erdos517.RootEscape`), polynomial Rouché (`Erdos517.Rouche`) and the
factorization `F = Q * E` (`Erdos517.Polya.exists_poly_mul_exp`).

The chain is **unconditional**: M1's one-step contraction `hcontr` is
discharged below (`contraction_of_sharp`) from M3b's sharp Mahler derivative
inequality `Erdos517Sharp.mahlerMeasure_derivative_le_sharp`, via reversal
(PROOF.md §1). The delivered `erdos_517.variants.fejer` takes no contraction
hypothesis and depends only on the standard axioms.
-/

@[expose] public section

open Polynomial Filter Topology Set Metric Complex

namespace Erdos517

/-! ### §0. Discharging the elimination contraction from the sharp derivative inequality -/

/-- Reflection at a fixed degree is monomial-times-`reverse`. -/
theorem reflect_eq_X_pow_mul_reverse (p : ℂ[X]) {N : ℕ} (hN : p.natDegree ≤ N) :
    Polynomial.reflect N p = X ^ (N - p.natDegree) * p.reverse := by
  apply Polynomial.ext
  intro j
  rw [Polynomial.coeff_reflect, Polynomial.coeff_X_pow_mul']
  by_cases hj : N - p.natDegree ≤ j
  · rw [ite_eq_left hj, Polynomial.coeff_reverse]
    by_cases hjN : j ≤ N
    · congr 1
      rw [Polynomial.revAt_le (by omega : j - (N - p.natDegree) ≤ p.natDegree),
        Polynomial.revAt_le hjN]
      omega
    · rw [Polynomial.revAt_eq_self_of_lt (by omega : N < j),
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < j),
        Polynomial.revAt_eq_self_of_lt
          (by omega : p.natDegree < j - (N - p.natDegree)),
        Polynomial.coeff_eq_zero_of_natDegree_lt
          (by omega : p.natDegree < j - (N - p.natDegree))]
  · rw [ite_eq_right hj]
    have hjN : j ≤ N := by omega
    rw [Polynomial.revAt_le hjN]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < N - j)

/-- Reflection at a fixed degree preserves Mahler measure. -/
theorem reflect_mahlerMeasure (p : ℂ[X]) {N : ℕ} (hN : p.natDegree ≤ N) :
    (Polynomial.reflect N p).mahlerMeasure = p.mahlerMeasure := by
  rw [reflect_eq_X_pow_mul_reverse p hN, mahlerMeasure_X_pow_mul, mahlerMeasure_reverse]

theorem mahlerMeasure_pos_of_ne_zero {q : ℂ[X]} (hq : q ≠ 0) : 0 < q.mahlerMeasure := by
  have h : q.mahlerMeasure = Real.exp q.logMahlerMeasure := by
    simp [Polynomial.mahlerMeasure, hq]
  rw [h]
  exact Real.exp_pos _

/-- Mahler measure of a nonzero scalar multiple. -/
theorem mahlerMeasure_C_mul' (c : ℂ) (hc : c ≠ 0) (p : ℂ[X]) (hp : p ≠ 0) :
    (C c * p).mahlerMeasure = ‖c‖ * p.mahlerMeasure := by
  have hMpos : 0 < p.mahlerMeasure := mahlerMeasure_pos_of_ne_zero hp
  have hlog : Real.log ((C c * p).mahlerMeasure) = Real.log (‖c‖ * p.mahlerMeasure) := by
    rw [← Polynomial.logMahlerMeasure_eq_log_MahlerMeasure,
      Polynomial.logMahlerMeasure_C_mul hc hp, Polynomial.logMahlerMeasure_eq_log_MahlerMeasure,
      Real.log_mul (by positivity : ‖c‖ ≠ 0) hMpos.ne']
  exact Real.log_injOn_pos (Set.mem_Ioi.mpr (mahlerMeasure_pos_of_ne_zero
    (mul_ne_zero (by rwa [Ne, Polynomial.C_eq_zero]) hp)))
    (Set.mem_Ioi.mpr (by positivity)) hlog

/-- The elimination step is (up to the scalar `1/n`) the reflection of the
derivative of the reversal (PROOF.md §1). -/
theorem elimStep_eq_C_mul_reflect (Q : ℂ[X]) {n : ℕ} (hn : n = Q.natDegree)
    (hn1 : 1 ≤ n) :
    elimStep Q n = C ((n : ℂ)⁻¹) * Polynomial.reflect (n - 1) Q.reverse.derivative := by
  subst hn
  have hnC : (Q.natDegree : ℂ) ≠ 0 := by exact_mod_cast (by omega : Q.natDegree ≠ 0)
  apply Polynomial.ext
  intro j
  rw [coeff_elimStep, Polynomial.coeff_C_mul, Polynomial.coeff_reflect]
  by_cases hj : j ≤ Q.natDegree - 1
  · rw [Polynomial.revAt_le hj, Polynomial.coeff_derivative]
    have harg : Q.natDegree - 1 - j + 1 = Q.natDegree - j := by omega
    rw [harg, Polynomial.coeff_reverse,
      Polynomial.revAt_le (by omega : Q.natDegree - j ≤ Q.natDegree)]
    have hjn : Q.natDegree - (Q.natDegree - j) = j := by omega
    rw [hjn]
    have e1 : ((Q.natDegree - 1 - j : ℕ) : ℂ) + 1 = (Q.natDegree : ℂ) - (j : ℂ) := by
      calc ((Q.natDegree - 1 - j : ℕ) : ℂ) + 1
          = ((Q.natDegree - 1 - j + 1 : ℕ) : ℂ) := by rw [Nat.cast_add, Nat.cast_one]
        _ = ((Q.natDegree - j : ℕ) : ℂ) := by
            rw [show Q.natDegree - 1 - j + 1 = Q.natDegree - j by omega]
        _ = (Q.natDegree : ℂ) - (j : ℂ) := Nat.cast_sub (by omega : j ≤ Q.natDegree)
    rw [e1]
    field_simp
  · rw [Polynomial.revAt_eq_self_of_lt (by omega : Q.natDegree - 1 < j)]
    have hd : Q.reverse.derivative.natDegree < Q.natDegree := by
      have h1 := Polynomial.natDegree_derivative_le Q.reverse
      have h2 := Polynomial.reverse_natDegree_le Q
      omega
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : Q.reverse.derivative.natDegree < j)]
    rcases eq_or_lt_of_le (show Q.natDegree ≤ j by omega) with h | h
    · subst h
      rw [div_self hnC, sub_self, mul_zero, mul_zero]
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt h]
      simp

/-- M3b's sharp derivative inequality discharges M1's one-step contraction,
via reversal (PROOF.md §1). -/
theorem contraction_of_sharp :
    ∀ (Q : ℂ[X]) (n : ℕ), Q ≠ 0 → n = Q.natDegree →
      (elimStep Q n).mahlerMeasure ≤ Q.mahlerMeasure := by
  intro Q n hQ hn
  rcases Nat.eq_zero_or_pos n with hn0 | hn0
  · subst hn0
    simp [elimStep]
  · subst hn
    by_cases hR' : Q.reverse.derivative = 0
    · rw [elimStep_eq_C_mul_reflect Q rfl (by omega : 1 ≤ Q.natDegree), hR',
        Polynomial.reflect_zero, mul_zero]
      rw [show (0 : ℂ[X]).mahlerMeasure = 0 from by simp [Polynomial.mahlerMeasure]]
      exact Polynomial.mahlerMeasure_nonneg Q
    · have hdeg' : Q.reverse.derivative.natDegree ≤ Q.natDegree - 1 := by
        have h1 := Polynomial.natDegree_derivative_le Q.reverse
        have h2 := Polynomial.reverse_natDegree_le Q
        omega
      have hne : Polynomial.reflect (Q.natDegree - 1) Q.reverse.derivative ≠ 0 := by
        rw [reflect_eq_X_pow_mul_reverse _ hdeg']
        exact mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero)
          (by intro h; exact hR' (Polynomial.reverse_eq_zero.mp h))
      have hC : ((Q.natDegree : ℂ))⁻¹ ≠ 0 := by
        simpa using (show (Q.natDegree : ℂ) ≠ 0 by
          exact_mod_cast (by omega : Q.natDegree ≠ 0))
      have hM : (elimStep Q Q.natDegree).mahlerMeasure
          = ((Q.natDegree : ℝ))⁻¹ * Q.reverse.derivative.mahlerMeasure := by
        rw [elimStep_eq_C_mul_reflect Q rfl (by omega : 1 ≤ Q.natDegree),
          mahlerMeasure_C_mul' _ hC _ hne, reflect_mahlerMeasure _ hdeg']
        congr 1
        rw [norm_inv, Complex.norm_natCast]
      have hsharp := Erdos517Sharp.mahlerMeasure_derivative_le_sharp Q.reverse
      have hrev : Q.reverse.mahlerMeasure = Q.mahlerMeasure := mahlerMeasure_reverse Q
      have hdeg : (Q.reverse.natDegree : ℝ) ≤ (Q.natDegree : ℝ) := by
        exact_mod_cast Polynomial.reverse_natDegree_le Q
      have hMnn : 0 ≤ Q.mahlerMeasure := Polynomial.mahlerMeasure_nonneg Q
      rw [hM]
      calc ((Q.natDegree : ℝ))⁻¹ * Q.reverse.derivative.mahlerMeasure
          ≤ ((Q.natDegree : ℝ))⁻¹ * ((Q.reverse.natDegree : ℝ) * Q.reverse.mahlerMeasure) :=
            mul_le_mul_of_nonneg_left hsharp (by positivity)
        _ = ((Q.natDegree : ℝ))⁻¹ * ((Q.reverse.natDegree : ℝ) * Q.mahlerMeasure) := by
            rw [hrev]
        _ ≤ ((Q.natDegree : ℝ))⁻¹ * ((Q.natDegree : ℝ) * Q.mahlerMeasure) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hdeg hMnn) (by positivity)
        _ = Q.mahlerMeasure := by field_simp

/-- The one-step contraction, discharged: the hypothesis `hcontr` of M1/M4. -/
theorem elimination_contraction :
    ∀ (Q : ℂ[X]) (n : ℕ), Q ≠ 0 → n = Q.natDegree →
      (elimStep Q n).mahlerMeasure ≤ Q.mahlerMeasure :=
  contraction_of_sharp

/-! ### §1. Taylor sections of an entire function -/

/-- The `N`-th Taylor section of an entire function `g`, as a polynomial. -/
noncomputable def taylorPoly (g : ℂ → ℂ) (N : ℕ) : ℂ[X] :=
  ∑ m ∈ Finset.range (N + 1), C (Polya.taylorCoeff g m) * X ^ m

theorem coeff_taylorPoly (g : ℂ → ℂ) (N m : ℕ) :
    (taylorPoly g N).coeff m = if m ≤ N then Polya.taylorCoeff g m else 0 := by
  rw [taylorPoly, Polynomial.finsetSum_coeff]
  by_cases hm : m ≤ N
  · rw [ite_eq_left hm]
    rw [Finset.sum_eq_single m]
    · rw [Polynomial.coeff_C_mul_X_pow, ite_eq_left rfl]
    · intro k _ hkm
      rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right (by omega : ¬ m = k)]
    · intro h
      exact absurd (Finset.mem_range.mpr (by omega : m < N + 1)) h
  · rw [ite_eq_right hm]
    apply Finset.sum_eq_zero
    intro k hk
    rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right (by
      have hk' : k < N + 1 := Finset.mem_range.mp hk
      omega)]

theorem eval_taylorPoly (g : ℂ → ℂ) (N : ℕ) (z : ℂ) :
    (taylorPoly g N).eval z = ∑ m ∈ Finset.range (N + 1), Polya.taylorCoeff g m * z ^ m := by
  rw [taylorPoly, Polynomial.eval_finsetSum]
  apply Finset.sum_congr rfl
  intro m _
  simp

/-- The Taylor series of an entire function, in `taylorCoeff` form. -/
theorem hasSum_taylorCoeff {g : ℂ → ℂ} (hg : Differentiable ℂ g) (z : ℂ) :
    HasSum (fun m => Polya.taylorCoeff g m * z ^ m) (g z) := by
  have h := Complex.hasSum_taylorSeries_of_entire hg 0 z
  simp only [sub_zero] at h
  refine h.congr_fun fun m => ?_
  simp only [Polya.taylorCoeff, smul_eq_mul]
  ring

/-- Taylor sections converge uniformly to `g` on every closed disc. -/
theorem exists_taylorPoly_approx {g : ℂ → ℂ} (hg : Differentiable ℂ g) {r : ℝ} (hr : 0 < r)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀, ∀ N ≥ N₀, ∀ z ∈ Metric.closedBall (0 : ℂ) r,
      ‖(taylorPoly g N).eval z - g z‖ < ε := by
  have hps := Polya.hasFPowerSeriesOnBall_of_hasSum (d := fun m => Polya.taylorCoeff g m)
    (hasSum_taylorCoeff hg)
  have hr1 : (0 : ℝ) ≤ r + 1 := by positivity
  have htu := hps.tendstoUniformlyOn' (r' := ⟨r + 1, hr1⟩) ENNReal.coe_lt_top
  rw [Metric.tendstoUniformlyOn_iff] at htu
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (htu ε hε)
  refine ⟨N₀, fun N hN z hz => ?_⟩
  have hzball : z ∈ Metric.ball (0 : ℂ) (r + 1) := by
    rw [Metric.mem_ball, dist_zero_right]
    have : ‖z‖ ≤ r := by
      rw [Metric.mem_closedBall, dist_zero_right] at hz
      exact hz
    linarith
  have h := hN₀ (N + 1) (by omega) z hzball
  rw [dist_eq_norm, norm_sub_rev] at h
  have hsum : (FormalMultilinearSeries.ofScalars ℂ (fun m => Polya.taylorCoeff g m)).partialSum
      (N + 1) (z - 0) = (taylorPoly g N).eval z := by
    rw [eval_taylorPoly]
    unfold FormalMultilinearSeries.partialSum
    simp only [sub_zero]
    apply Finset.sum_congr rfl
    intro m _
    rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]
  rw [hsum] at h
  exact h

/-! ### §2. Taylor coefficients of `F = f - w` -/

/-- The Taylor coefficients of `F = f - w`: the lacunary coefficients of `f`,
with the constant term shifted by `w`. -/
noncomputable def fejerCoeff (n : ℕ → ℕ) (a : ℕ → ℂ) (w : ℂ) : ℕ → ℂ :=
  Function.update (Function.extend n a 0) 0 (Function.extend n a 0 0 - w)

theorem fejerCoeff_apply_of_ne {n : ℕ → ℕ} {a : ℕ → ℂ} {w : ℂ} {m : ℕ} (hm : m ≠ 0) :
    fejerCoeff n a w m = Function.extend n a 0 m :=
  Function.update_of_ne hm _ _

theorem fejerCoeff_apply_zero {n : ℕ → ℕ} {a : ℕ → ℂ} {w : ℂ} :
    fejerCoeff n a w 0 = Function.extend n a 0 0 - w := by
  simp [fejerCoeff]

theorem hasSum_fejerCoeff {n : ℕ → ℕ} (hn : Function.Injective n) {a : ℕ → ℂ}
    {f : ℂ → ℂ} (hf : ∀ z, HasSum (fun k => a k * z ^ n k) (f z)) (w : ℂ) (z : ℂ) :
    HasSum (fun m => fejerCoeff n a w m * z ^ m) (f z - w) := by
  have he := Polya.hasSum_extend hn hf z
  have h2 : HasSum (fun m => (fejerCoeff n a w m - Function.extend n a 0 m) * z ^ m) (-w) := by
    have hfun : (fun m => (fejerCoeff n a w m - Function.extend n a 0 m) * z ^ m)
        = (fun m => if m = 0 then -w else 0) := by
      funext m
      by_cases hm : m = 0
      · subst hm
        simp [fejerCoeff_apply_zero]
      · rw [fejerCoeff_apply_of_ne hm]
        simp [hm]
    rw [hfun]
    exact hasSum_ite_eq 0 (-w)
  have h3 := he.add h2
  have h4 : HasSum (fun m => fejerCoeff n a w m * z ^ m) (f z + -w) := by
    apply h3.congr_fun
    intro m
    ring
  rwa [← sub_eq_add_neg] at h4

theorem taylorCoeff_fejer {n : ℕ → ℕ} (hn : Function.Injective n) {a : ℕ → ℂ}
    {f : ℂ → ℂ} (hf : ∀ z, HasSum (fun k => a k * z ^ n k) (f z)) (w : ℂ) (m : ℕ) :
    Polya.taylorCoeff (fun z => f z - w) m = fejerCoeff n a w m := by
  have hd : Differentiable ℂ (fun z => f z - w) :=
    Polya.differentiable_of_hasSum (hasSum_fejerCoeff hn hf w)
  exact (Polya.taylorCoeff_eq_of_hasSum hd (hasSum_fejerCoeff hn hf w) m).symm

theorem fejerCoeff_at_n {n : ℕ → ℕ} (hn : Function.Injective n) {a : ℕ → ℂ} {w : ℂ}
    (k : ℕ) (hk : n k ≠ 0) :
    fejerCoeff n a w (n k) = a k := by
  rw [fejerCoeff_apply_of_ne hk, hn.extend_apply]

theorem fejerCoeff_eq_zero_of_not_mem_range {n : ℕ → ℕ} {a : ℕ → ℂ} {w : ℂ}
    {m : ℕ} (hm : m ∉ Set.range n) (hm0 : m ≠ 0) :
    fejerCoeff n a w m = 0 := by
  rw [fejerCoeff_apply_of_ne hm0]
  exact Function.extend_apply' _ _ _ (by simpa [Set.mem_range] using hm)

/-- The least index with a nonzero coefficient of `F`. -/
theorem exists_least_support {n : ℕ → ℕ} (hn : StrictMono n) {a : ℕ → ℂ}
    {w : ℂ} (ha : ∀ k, a k ≠ 0) :
    ∃ s, fejerCoeff n a w s ≠ 0 ∧ ∀ m < s, fejerCoeff n a w m = 0 := by
  have h1 : (0 : ℕ) < n 1 := lt_of_le_of_lt (Nat.zero_le _) (hn zero_lt_one)
  have hex : ∃ m, fejerCoeff n a w m ≠ 0 := by
    refine ⟨n 1, ?_⟩
    rw [fejerCoeff_at_n hn.injective 1 (by omega : n 1 ≠ 0)]
    exact ha 1
  refine ⟨Nat.find hex, Nat.find_spec hex, fun m hm => ?_⟩
  by_contra hne
  exact absurd (Nat.find_min' hex hne) (by omega : ¬ Nat.find hex ≤ m)

/-- A uniform geometric bound on the coefficients of `F`, from convergence
at `z = 2`. -/
theorem exists_coeff_bound {n : ℕ → ℕ} (hn : Function.Injective n) {a : ℕ → ℂ}
    {f : ℂ → ℂ} (hf : ∀ z, HasSum (fun k => a k * z ^ n k) (f z)) (w : ℂ) :
    ∃ B : ℝ, 0 < B ∧ ∀ j, ‖fejerCoeff n a w j‖ ≤ B * (1 / 2 : ℝ) ^ j := by
  have ht : Filter.Tendsto
      (fun m => Function.extend n a 0 m * ((2 : ℝ) : ℂ) ^ m) Filter.atTop (nhds 0) :=
    (Polya.hasSum_extend hn hf ((2 : ℝ) : ℂ)).summable.tendsto_atTop_zero
  obtain ⟨C, hC⟩ := ht.norm.bddAbove_range
  have hbound : ∀ m, ‖Function.extend n a 0 m‖ * (2 : ℝ) ^ m ≤ |C| := by
    intro m
    have h : ‖Function.extend n a 0 m * ((2 : ℝ) : ℂ) ^ m‖ ≤ C := hC ⟨m, rfl⟩
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (show (0 : ℝ) < 2 by norm_num)] at h
    exact le_trans h (le_abs_self C)
  refine ⟨|C| + ‖w‖ + 1, by positivity, fun j => ?_⟩
  by_cases hj : j = 0
  · subst hj
    rw [fejerCoeff_apply_zero]
    calc ‖Function.extend n a 0 0 - w‖ ≤ ‖Function.extend n a 0 0‖ + ‖w‖ := norm_sub_le _ _
      _ ≤ |C| + ‖w‖ := by
          have h0 := hbound 0
          rw [pow_zero, mul_one] at h0
          linarith [norm_nonneg w]
      _ ≤ (|C| + ‖w‖ + 1) * (1 / 2 : ℝ) ^ 0 := by
          rw [pow_zero, mul_one]
          exact le_add_of_nonneg_right zero_le_one
  · rw [fejerCoeff_apply_of_ne hj]
    have h2j : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
    have hle : ‖Function.extend n a 0 j‖ ≤ |C| * (1 / 2 : ℝ) ^ j := by
      have h := hbound j
      rw [one_div, inv_pow, le_mul_inv_iff₀ h2j]
      exact h
    calc ‖Function.extend n a 0 j‖ ≤ |C| * (1 / 2 : ℝ) ^ j := hle
      _ ≤ (|C| + ‖w‖ + 1) * (1 / 2 : ℝ) ^ j := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          linarith [abs_nonneg C, norm_nonneg w]

/-! ### §3. A uniform root-free radius for the Taylor sections -/

/-- No Taylor section of `F` has a nonzero root in `‖z‖ ≤ δ`, for `δ` small
(PROOF.md §2: the `δ`-choice). -/
theorem taylorPoly_eval_ne_zero_of_norm_le {n : ℕ → ℕ} (hn : Function.Injective n)
    {a : ℕ → ℂ} {f : ℂ → ℂ} (hf : ∀ z, HasSum (fun k => a k * z ^ n k) (f z)) (w : ℂ)
    {B : ℝ} (hB : 0 < B) (hBb : ∀ j, ‖fejerCoeff n a w j‖ ≤ B * (1 / 2 : ℝ) ^ j)
    {s : ℕ} (hsmin : ∀ m < s, fejerCoeff n a w m = 0)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hδsmall : B * (1 / 2 : ℝ) ^ s * δ < ‖fejerCoeff n a w s‖)
    {N : ℕ} (hsN : s ≤ N) {z : ℂ} (hz0 : z ≠ 0) (hz : ‖z‖ ≤ δ) :
    (taylorPoly (fun z => f z - w) N).eval z ≠ 0 := by
  have hBnn : (0 : ℝ) ≤ B := hB.le
  intro hzero
  have heval : (taylorPoly (fun z => f z - w) N).eval z
      = ∑ m ∈ Finset.range (N + 1), fejerCoeff n a w m * z ^ m := by
    rw [eval_taylorPoly]
    apply Finset.sum_congr rfl
    intro m _
    rw [taylorCoeff_fejer hn hf w m]
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.range (N + 1))
    (fun m => s < m) (fun m => fejerCoeff n a w m * z ^ m)
  have hlow : ∑ m ∈ (Finset.range (N + 1)).filter (fun m => ¬ s < m),
      fejerCoeff n a w m * z ^ m = fejerCoeff n a w s * z ^ s := by
    apply Finset.sum_eq_single s
    · intro m hm hms
      rw [Finset.mem_filter] at hm
      have hlt : m < s := by omega
      rw [hsmin m hlt, zero_mul]
    · intro h
      exact absurd (Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by omega : s < N + 1), by omega⟩) h
  rw [heval] at hzero
  rw [← hsplit] at hzero
  rw [hlow] at hzero
  have hbs : fejerCoeff n a w s * z ^ s
      = -∑ m ∈ (Finset.range (N + 1)).filter (fun m => s < m),
          fejerCoeff n a w m * z ^ m :=
    eq_neg_of_add_eq_zero_right hzero
  have hzpos : (0 : ℝ) < ‖z‖ ^ s := pow_pos (norm_pos_iff.mpr hz0) s
  have hnorm : ‖fejerCoeff n a w s‖ * ‖z‖ ^ s
      ≤ ∑ m ∈ (Finset.range (N + 1)).filter (fun m => s < m),
          ‖fejerCoeff n a w m‖ * ‖z‖ ^ m := by
    calc ‖fejerCoeff n a w s‖ * ‖z‖ ^ s
        = ‖fejerCoeff n a w s * z ^ s‖ := by rw [norm_mul, norm_pow]
      _ = ‖∑ m ∈ (Finset.range (N + 1)).filter (fun m => s < m),
            fejerCoeff n a w m * z ^ m‖ := by rw [hbs, norm_neg]
      _ ≤ ∑ m ∈ (Finset.range (N + 1)).filter (fun m => s < m),
            ‖fejerCoeff n a w m * z ^ m‖ := norm_sum_le _ _
      _ = ∑ m ∈ (Finset.range (N + 1)).filter (fun m => s < m),
            ‖fejerCoeff n a w m‖ * ‖z‖ ^ m := by
          apply Finset.sum_congr rfl
          intro m _
          rw [norm_mul, norm_pow]
  have hbound : ∑ m ∈ (Finset.range (N + 1)).filter (fun m => s < m),
        ‖fejerCoeff n a w m‖ * ‖z‖ ^ m
      ≤ B * (1 / 2 : ℝ) ^ s * δ * ‖z‖ ^ s := by
    have hterm : ∀ m ∈ (Finset.range (N + 1)).filter (fun m => s < m),
        ‖fejerCoeff n a w m‖ * ‖z‖ ^ m
          ≤ B * (1 / 2 : ℝ) ^ s * (δ / 2) ^ (m - s) * ‖z‖ ^ s := by
      intro m hm
      rw [Finset.mem_filter] at hm
      have hms : s < m := hm.2
      have h1 : ‖z‖ ^ m = ‖z‖ ^ s * ‖z‖ ^ (m - s) := by
        rw [← pow_add]
        congr 1
        omega
      have h2 : ‖z‖ ^ (m - s) ≤ δ ^ (m - s) :=
        pow_le_pow_left₀ (norm_nonneg _) hz (m - s)
      have hle' : ‖z‖ ^ m ≤ ‖z‖ ^ s * δ ^ (m - s) := by
        rw [h1]
        exact mul_le_mul_of_nonneg_left h2 (pow_nonneg (norm_nonneg _) _)
      have hpow : (1 / 2 : ℝ) ^ m = (1 / 2 : ℝ) ^ s * (1 / 2 : ℝ) ^ (m - s) := by
        rw [← pow_add, show s + (m - s) = m by omega]
      have hdiv : (δ / 2 : ℝ) ^ (m - s) = δ ^ (m - s) * (1 / 2 : ℝ) ^ (m - s) := by
        rw [div_pow, div_pow, one_pow]
        ring
      calc ‖fejerCoeff n a w m‖ * ‖z‖ ^ m
          ≤ (B * (1 / 2 : ℝ) ^ m) * (‖z‖ ^ s * δ ^ (m - s)) :=
            mul_le_mul (hBb m) hle' (pow_nonneg (norm_nonneg _) _)
              (mul_nonneg hBnn (pow_nonneg (by norm_num) _))
        _ = B * (1 / 2 : ℝ) ^ s * (δ / 2) ^ (m - s) * ‖z‖ ^ s := by
            rw [hpow, hdiv]
            ring
    have hsumable : Summable (fun k : ℕ => (δ / 2 : ℝ) ^ (k + 1)) := by
      have h := (summable_geometric_of_lt_one (show (0 : ℝ) ≤ δ / 2 by positivity)
        (show δ / 2 < 1 by linarith)).mul_left (δ / 2)
      exact h.congr fun k => by rw [pow_succ']
    have htsum : ∑' k : ℕ, (δ / 2 : ℝ) ^ (k + 1) = (δ / 2) / (1 - δ / 2) := by
      have h2 : ∑' k : ℕ, (δ / 2 : ℝ) ^ (k + 1)
          = (δ / 2) * ∑' k : ℕ, (δ / 2 : ℝ) ^ k := by
        rw [← tsum_mul_left]
        apply tsum_congr
        intro k
        rw [pow_succ']
      rw [h2, tsum_geometric_of_lt_one (show (0 : ℝ) ≤ δ / 2 by positivity)
        (show δ / 2 < 1 by linarith)]
      ring
    have hle : (δ / 2) / (1 - δ / 2) ≤ δ := by
      rw [div_le_iff₀ (by linarith : (0 : ℝ) < 1 - δ / 2)]
      nlinarith [mul_nonneg hδ0.le (sub_nonneg.mpr hδ1)]
    have hgeo : ∑ m ∈ (Finset.range (N + 1)).filter (fun m => s < m), (δ / 2) ^ (m - s)
        ≤ δ := by
      have hset : (Finset.range (N + 1)).filter (fun m => s < m)
          = Finset.Ico (s + 1) (N + 1) := by
        ext m
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
        omega
      have hNeq : N + 1 - (s + 1) = N - s := by omega
      calc ∑ m ∈ (Finset.range (N + 1)).filter (fun m => s < m), (δ / 2) ^ (m - s)
          = ∑ k ∈ Finset.range (N - s), (δ / 2) ^ (k + 1) := by
            rw [hset, Finset.sum_Ico_eq_sum_range, hNeq]
            apply Finset.sum_congr rfl
            intro k _
            congr 1
            omega
        _ ≤ ∑' k : ℕ, (δ / 2) ^ (k + 1) :=
            Summable.sum_le_tsum _ (fun i _ => by positivity) hsumable
        _ = (δ / 2) / (1 - δ / 2) := htsum
        _ ≤ δ := hle
    calc ∑ m ∈ (Finset.range (N + 1)).filter (fun m => s < m),
          ‖fejerCoeff n a w m‖ * ‖z‖ ^ m
        ≤ ∑ m ∈ (Finset.range (N + 1)).filter (fun m => s < m),
            B * (1 / 2 : ℝ) ^ s * (δ / 2) ^ (m - s) * ‖z‖ ^ s :=
          Finset.sum_le_sum hterm
      _ = (B * (1 / 2 : ℝ) ^ s * ‖z‖ ^ s) *
            ∑ m ∈ (Finset.range (N + 1)).filter (fun m => s < m), (δ / 2) ^ (m - s) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro m _
          ring
      _ ≤ (B * (1 / 2 : ℝ) ^ s * ‖z‖ ^ s) * δ :=
          mul_le_mul_of_nonneg_left hgeo
            (mul_nonneg (mul_nonneg hBnn (pow_nonneg (by norm_num) _))
              (pow_nonneg (norm_nonneg _) _))
      _ = B * (1 / 2 : ℝ) ^ s * δ * ‖z‖ ^ s := by ring
  have hle : ‖fejerCoeff n a w s‖ ≤ B * (1 / 2 : ℝ) ^ s * δ := by
    by_contra hcon
    have hcon' : B * (1 / 2 : ℝ) ^ s * δ < ‖fejerCoeff n a w s‖ := lt_of_not_ge hcon
    have hlt := mul_lt_mul_of_pos_right hcon' hzpos
    exact absurd (le_trans hnorm hbound) (not_le.mpr hlt)
  exact absurd hle (not_le.mpr hδsmall)

/-! ### §4. The reciprocal support sum is bounded by the Fejér sum -/

theorem support_reciprocal_sum_le {n : ℕ → ℕ} (hn : StrictMono n) {a : ℕ → ℂ}
    {f : ℂ → ℂ} (hf : ∀ z, HasSum (fun k => a k * z ^ n k) (f z)) (w : ℂ)
    (hS : Summable (fun k => (n k : ℝ)⁻¹)) {N m : ℕ} (hm : 1 ≤ m) :
    ∑ j ∈ (taylorPoly (fun z => f z - w) N).support.filter (fun j => m < j), (j : ℝ)⁻¹
      ≤ ∑' k, (n k : ℝ)⁻¹ := by
  set s := (taylorPoly (fun z => f z - w) N).support.filter (fun j => m < j) with hs_def
  have hsub : s ⊆ (Finset.range (N + 1)).image n := by
    intro j hj
    rw [hs_def, Finset.mem_filter, Polynomial.mem_support_iff] at hj
    obtain ⟨hj1, hj2⟩ := hj
    rw [coeff_taylorPoly, taylorCoeff_fejer hn.injective hf w] at hj1
    have hjN : j ≤ N := by
      by_contra h
      rw [ite_eq_right h] at hj1
      exact hj1 rfl
    have hbj : fejerCoeff n a w j ≠ 0 := by
      rw [ite_eq_left hjN] at hj1
      exact hj1
    have hjrange : j ∈ Set.range n := by
      by_contra h
      exact hbj (fejerCoeff_eq_zero_of_not_mem_range h (by omega))
    obtain ⟨k, rfl⟩ := hjrange
    rw [Finset.mem_image]
    refine ⟨k, Finset.mem_range.mpr ?_, rfl⟩
    have hk : k ≤ n k := hn.id_le k
    omega
  calc ∑ j ∈ s, (j : ℝ)⁻¹
      ≤ ∑ j ∈ (Finset.range (N + 1)).image n, (j : ℝ)⁻¹ :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ => by positivity)
    _ = ∑ k ∈ Finset.range (N + 1), (n k : ℝ)⁻¹ := by
        rw [Finset.sum_image]
        intro x _ y _ h
        exact hn.injective h
    _ ≤ ∑' k, (n k : ℝ)⁻¹ :=
        Summable.sum_le_tsum _ (fun i _ => by positivity) hS

/-! ### §5. Root counting for the comparison polynomial -/

theorem countRootsInBall_eq_natDegree_of_all_lt {Q : ℂ[X]} {r : ℝ}
    (h : ∀ α ∈ Q.roots, ‖α‖ < r) :
    Q.countRootsInBall r = Q.natDegree := by
  have hsplit := IsAlgClosed.splits Q
  rw [Polynomial.splits_iff_card_roots] at hsplit
  have hfilter : Q.roots.filter (fun a => ‖a‖ < r) = Q.roots :=
    Multiset.filter_eq_self.mpr h
  unfold Polynomial.countRootsInBall
  rw [hfilter, hsplit]

theorem countRootsInBall_mul {P Q : ℂ[X]} (h : P * Q ≠ 0) (r : ℝ) :
    (P * Q).countRootsInBall r = P.countRootsInBall r + Q.countRootsInBall r := by
  unfold Polynomial.countRootsInBall
  rw [Polynomial.roots_mul h, Multiset.filter_add, Multiset.card_add]

theorem countRootsInBall_eq_zero_of_no_roots {P : ℂ[X]} {r : ℝ}
    (h : ∀ α ∈ P.roots, r ≤ ‖α‖) :
    P.countRootsInBall r = 0 := by
  unfold Polynomial.countRootsInBall
  rw [Multiset.card_eq_zero, Multiset.filter_eq_nil]
  intro a ha
  exact not_lt.mpr (h a ha)

/-! ### §6. The §3 assembly: Biernacki's theorem for Fejér gaps -/

/-- **Biernacki (1928), Fejér case.** A lacunary entire series with Fejér
gaps takes every value infinitely often. The proof is by contradiction:
fix `w` and suppose `F = f - w` has only finitely many zeros. Factor
`F = Q * E` with `Q` polynomial and `E` zero-free (`exists_poly_mul_exp`);
let `s` be the least index with a nonzero coefficient of `F` and
`D* = deg Q + s`. Root-escape gives at least `D* + 1` roots of a Taylor
section `P_N` inside any disc of radius above the uniform bound `R*`,
while Rouché at such a radius shows `P_N` has exactly `deg Q` roots
inside — contradiction, since `deg Q < D* + 1`. -/
theorem infinite_preimage_of_fejer_gaps {f : ℂ → ℂ} {n : ℕ → ℕ} (hn : HasFejerGaps n)
    {a : ℕ → ℂ} (ha : ∀ k, a k ≠ 0) (hf : ∀ z, HasSum (fun k => a k * z ^ n k) (f z))
    (w : ℂ) :
    {x : ℂ | f x = w}.Infinite := by
  intro hfin
  -- `F = f - w` is differentiable and not identically zero.
  have hFd : Differentiable ℂ (fun z => f z - w) :=
    Polya.differentiable_of_hasSum (hasSum_fejerCoeff hn.1.injective hf w)
  have hFne : ∃ z, (fun z => f z - w) z ≠ 0 := by
    by_contra hconst
    have hconst' : ∀ z, (fun z => f z - w) z = 0 := by
      intro z
      by_contra hz
      exact hconst ⟨z, hz⟩
    have hFw : (fun z => f z - w) = fun _ => (0 : ℂ) := funext hconst'
    have h1 : (0 : ℕ) < n 1 := lt_of_le_of_lt (Nat.zero_le _) (hn.1 zero_lt_one)
    have hcoef := taylorCoeff_fejer hn.1.injective hf w (n 1)
    rw [hFw, Polya.taylorCoeff, iteratedDeriv_const, ite_eq_right h1.ne', mul_zero,
      fejerCoeff_at_n hn.1.injective 1 (by omega : n 1 ≠ 0)] at hcoef
    exact ha 1 hcoef.symm
  have hFfin : {z : ℂ | (fun z => f z - w) z = 0}.Finite := by
    have hset : {z : ℂ | (fun z => f z - w) z = 0} = {x : ℂ | f x = w} := by
      ext z
      simp [sub_eq_zero]
    rw [hset]
    exact hfin
  -- Factor `F = Q * E`.
  obtain ⟨Q, q, hq, _, hFQ⟩ := Polya.exists_poly_mul_exp hFd hFne hFfin
  have hQ0 : Q ≠ 0 := by
    rintro rfl
    obtain ⟨z, hz⟩ := hFne
    exact hz (by show f z - w = 0; rw [hFQ z]; simp)
  -- Least support index, `D*`, `k₀`, `m`.
  obtain ⟨s, hs0, hsmin⟩ := exists_least_support hn.1 ha
  set Dstar := Q.natDegree + s with hDstar
  set k₀ := Dstar + 1 with hk₀
  set m := n k₀ with hm_def
  have hmD : Dstar < m := by
    have hk : k₀ ≤ n k₀ := hn.1.id_le k₀
    omega
  have hnk0 : n k₀ ≠ 0 := by
    have hk : k₀ ≤ n k₀ := hn.1.id_le k₀
    omega
  have hbm : fejerCoeff n a w m ≠ 0 := by
    rw [hm_def, fejerCoeff_at_n hn.1.injective k₀ hnk0]
    exact ha k₀
  have hm1 : 1 ≤ m := by
    have hk : k₀ ≤ n k₀ := hn.1.id_le k₀
    omega
  -- Coefficient bound and the root-free radius `δ`.
  obtain ⟨B, hB, hBb⟩ := exists_coeff_bound hn.1.injective hf w
  set δ := min 1 (‖fejerCoeff n a w s‖ / (2 * B * (1 / 2 : ℝ) ^ s)) with hδ_def
  have hδpos : 0 < δ := by
    rw [hδ_def]
    apply lt_min (by norm_num)
    apply div_pos (norm_pos_iff.mpr hs0)
    exact mul_pos (mul_pos (by norm_num) hB) (pow_pos (by norm_num) s)
  have hδ1 : δ ≤ 1 := by rw [hδ_def]; exact min_le_left _ _
  have hδsmall : B * (1 / 2 : ℝ) ^ s * δ < ‖fejerCoeff n a w s‖ := by
    have hBs : (0 : ℝ) < B * (1 / 2 : ℝ) ^ s :=
      mul_pos hB (pow_pos (by norm_num) s)
    have h1 : δ ≤ ‖fejerCoeff n a w s‖ / (2 * B * (1 / 2 : ℝ) ^ s) := by
      rw [hδ_def]; exact min_le_right _ _
    calc B * (1 / 2 : ℝ) ^ s * δ
        ≤ B * (1 / 2 : ℝ) ^ s * (‖fejerCoeff n a w s‖ / (2 * B * (1 / 2 : ℝ) ^ s)) :=
          mul_le_mul_of_nonneg_left h1 hBs.le
      _ = ‖fejerCoeff n a w s‖ / 2 := by
          have hne : (2 : ℝ) * B * (1 / 2 : ℝ) ^ s ≠ 0 :=
            mul_ne_zero (mul_ne_zero two_ne_zero (ne_of_gt hB))
              (pow_ne_zero _ (by norm_num : (1 / 2 : ℝ) ≠ 0))
          field_simp
      _ < ‖fejerCoeff n a w s‖ := by
          have hpos : (0 : ℝ) < ‖fejerCoeff n a w s‖ := norm_pos_iff.mpr hs0
          linarith
  -- The uniform root-escape bound.
  set S := ∑' k, (n k : ℝ)⁻¹
  set Cstar := Real.exp ((tailConstant m
      + |Real.log ‖fejerCoeff n a w s‖ - Real.log ‖fejerCoeff n a w m‖|
      + ((Dstar : ℝ) - s) * Real.log (1 / δ)) / ((m : ℝ) - Dstar)) with hCstar_def
  set Rstar := Cstar * Real.exp ((m : ℝ) * S / ((m : ℝ) - Dstar)) with hRstar_def
  have hCstar0 : 0 < Cstar := by rw [hCstar_def]; exact Real.exp_pos _
  have hRstar0 : 0 < Rstar := by
    rw [hRstar_def]
    exact mul_pos hCstar0 (Real.exp_pos _)
  -- Trailing degree of the Taylor sections is `s`.
  have hPNne : ∀ N : ℕ, m ≤ N → (taylorPoly (fun z => f z - w) N) ≠ 0 := by
    intro N hN hzero
    have h1 := congrArg (fun P : ℂ[X] => P.coeff m) hzero
    rw [coeff_taylorPoly, ite_eq_left hN, taylorCoeff_fejer hn.1.injective hf w] at h1
    simp at h1
    exact hbm h1
  have htdeg : ∀ N : ℕ, s ≤ N → (taylorPoly (fun z => f z - w) N).natTrailingDegree = s := by
    intro N hN
    apply le_antisymm
    · apply Polynomial.natTrailingDegree_le_of_ne_zero
      rw [coeff_taylorPoly, ite_eq_left hN, taylorCoeff_fejer hn.1.injective hf w]
      exact hs0
    · by_contra hlt
      have hlt' : (taylorPoly (fun z => f z - w) N).natTrailingDegree < s :=
        not_le.mp hlt
      have hPN : (taylorPoly (fun z => f z - w) N) ≠ 0 := by
        intro hzero
        have h1 := congrArg (fun P : ℂ[X] => P.coeff s) hzero
        rw [coeff_taylorPoly, ite_eq_left hN, taylorCoeff_fejer hn.1.injective hf w] at h1
        simp at h1
        exact hs0 h1
      have hmem := Polynomial.natTrailingDegree_mem_support_of_nonzero hPN
      rw [Polynomial.mem_support_iff] at hmem
      have hcoeff0 : (taylorPoly (fun z => f z - w) N).coeff
          ((taylorPoly (fun z => f z - w) N).natTrailingDegree) = 0 := by
        rw [coeff_taylorPoly]
        by_cases hj : (taylorPoly (fun z => f z - w) N).natTrailingDegree ≤ N
        · rw [ite_eq_left hj, taylorCoeff_fejer hn.1.injective hf w]
          exact hsmin _ hlt'
        · rw [ite_eq_right hj]
      exact hmem hcoeff0
  have hrootesc : ∀ N : ℕ, m ≤ N →
      rootModulus (taylorPoly (fun z => f z - w) N) Dstar ≤ Rstar := by
    intro N hN
    have hPN := hPNne N hN
    have htdegN := htdeg N (by omega : s ≤ N)
    have hcoeffm : (taylorPoly (fun z => f z - w) N).coeff m = fejerCoeff n a w m := by
      rw [coeff_taylorPoly, ite_eq_left hN, taylorCoeff_fejer hn.1.injective hf w]
    have htrail : (taylorPoly (fun z => f z - w) N).trailingCoeff = fejerCoeff n a w s := by
      show (taylorPoly (fun z => f z - w) N).coeff
          ((taylorPoly (fun z => f z - w) N).natTrailingDegree) = fejerCoeff n a w s
      rw [htdegN, coeff_taylorPoly, ite_eq_left (show s ≤ N by omega),
        taylorCoeff_fejer hn.1.injective hf w]
    have hδN : ∀ α ∈ (taylorPoly (fun z => f z - w) N).roots, α ≠ 0 → δ ≤ ‖α‖ := by
      intro α hα hα0
      by_contra hlt
      have hlt' : ‖α‖ < δ := not_le.mp hlt
      have hev : (taylorPoly (fun z => f z - w) N).eval α = 0 :=
        (Polynomial.mem_roots hPN).mp hα
      have hne := taylorPoly_eval_ne_zero_of_norm_le hn.1.injective hf w hB hBb hsmin
        hδpos hδ1 hδsmall (by omega : s ≤ N) hα0 (le_of_lt hlt')
      exact hne hev
    have hSN := support_reciprocal_sum_le hn.1 hf w hn.2 (N := N) hm1
    have hbound := root_escape_bound elimination_contraction
      (taylorPoly (fun z => f z - w) N) hPN Dstar m hmD (by rw [htdegN]; omega)
      (by rw [hcoeffm]; exact hbm) δ hδpos hδ1 hδN S hSN
    have hCeq : rootEscapeConstant (taylorPoly (fun z => f z - w) N) Dstar m δ = Cstar := by
      simp only [rootEscapeConstant, htrail, hcoeffm, htdegN, hCstar_def]
    rw [hCeq] at hbound
    exact hbound
  -- The radius `r` and the minima.
  set RQ := ∑ α ∈ Q.roots.toFinset, ‖α‖ with hRQ_def
  have hRQ0 : 0 ≤ RQ := by
    rw [hRQ_def]
    exact Finset.sum_nonneg (fun x _ => norm_nonneg x)
  set r := RQ + Rstar + 2 with hr_def
  have hr0 : 0 < r := by rw [hr_def]; linarith [hRQ0, hRstar0]
  have hQroots : ∀ α ∈ Q.roots, ‖α‖ < r := by
    intro α hα
    have hle : ‖α‖ ≤ RQ := by
      rw [hRQ_def]
      exact Finset.single_le_sum (fun x _ => norm_nonneg x) (Multiset.mem_toFinset.mpr hα)
    rw [hr_def]
    linarith [hRQ0, hRstar0]
  have hFcont : ContinuousOn (fun z : ℂ => ‖(fun z => f z - w) z‖) (Metric.sphere 0 r) :=
    (hFd.continuous.norm).continuousOn
  obtain ⟨z₀, hz₀mem, hz₀min⟩ := IsCompact.exists_isMinOn (isCompact_sphere 0 r)
    (show (Metric.sphere (0 : ℂ) r).Nonempty from
      ⟨(r : ℂ), by rw [Metric.mem_sphere, dist_eq_norm, sub_zero, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hr0]⟩) hFcont
  have hc1pos : 0 < ‖(fun z => f z - w) z₀‖ := by
    apply norm_pos_iff.mpr
    show f z₀ - w ≠ 0
    rw [hFQ z₀]
    apply mul_ne_zero _ (Complex.exp_ne_zero _)
    intro hQz
    have hz0root : z₀ ∈ Q.roots := (Polynomial.mem_roots hQ0).mpr hQz
    have hlt := hQroots z₀ hz0root
    rw [Metric.mem_sphere, dist_zero_right] at hz₀mem
    linarith
  set c₁ := ‖(fun z => f z - w) z₀‖
  have hc1gt : (0 : ℝ) < c₁ := hc1pos
  have hc1min : ∀ z ∈ Metric.sphere (0 : ℂ) r, c₁ ≤ ‖(fun z => f z - w) z‖ :=
    fun z hz => hz₀min hz
  have hEcont : ContinuousOn (fun z : ℂ => ‖Complex.exp (q z)‖) (Metric.closedBall 0 r) :=
    (hq.cexp.continuous.norm).continuousOn
  obtain ⟨z₁, _, hz₁min⟩ := IsCompact.exists_isMinOn (isCompact_closedBall 0 r)
    (show (Metric.closedBall (0 : ℂ) r).Nonempty from
      ⟨0, by rw [Metric.mem_closedBall, dist_self]; exact hr0.le⟩) hEcont
  have hc2pos : 0 < ‖Complex.exp (q z₁)‖ := norm_pos_iff.mpr (Complex.exp_ne_zero _)
  set c₂ := ‖Complex.exp (q z₁)‖
  have hc2gt : (0 : ℝ) < c₂ := hc2pos
  have hc2min : ∀ z ∈ Metric.closedBall (0 : ℂ) r, c₂ ≤ ‖Complex.exp (q z)‖ :=
    fun z hz => hz₁min hz
  obtain ⟨CQ, hCQ⟩ := IsCompact.exists_bound_of_continuousOn (isCompact_closedBall (0 : ℂ) r)
    (Polynomial.continuous Q).continuousOn
  have hCQ0 : 0 ≤ CQ := by
    have h0 : ‖Q.eval 0‖ ≤ CQ := hCQ 0 (by
      rw [Metric.mem_closedBall, dist_self]; exact hr0.le)
    exact le_trans (norm_nonneg _) h0
  have hCQ1 : (0 : ℝ) < CQ + 1 := by linarith [hCQ0]
  -- Choose the approximation indices.
  have hε2 : (0 : ℝ) < min (c₁ / (4 * (CQ + 1))) (c₂ / 2) :=
    lt_min (div_pos hc1gt (by linarith [hCQ0] : (0 : ℝ) < 4 * (CQ + 1)))
      (by linarith [hc2gt] : (0 : ℝ) < c₂ / 2)
  obtain ⟨N₀, hN₀⟩ := exists_taylorPoly_approx hFd hr0 (ε := c₁ / 4) (by linarith [hc1gt])
  obtain ⟨M₀, hM₀⟩ := exists_taylorPoly_approx hq.cexp hr0
    (ε := min (c₁ / (4 * (CQ + 1))) (c₂ / 2)) hε2
  set N := max N₀ m
  set PN := taylorPoly (fun z => f z - w) N
  set EM := taylorPoly (fun z => Complex.exp (q z)) M₀
  set G := Q * EM with hG_def
  have hNge : m ≤ N := le_max_right _ _
  -- `E_M` is nonzero and has no root inside the closed disc.
  have hEM0 : EM ≠ 0 := by
    intro hzero
    have h0 := hM₀ M₀ le_rfl 0 (by
      rw [Metric.mem_closedBall, dist_self]; exact hr0.le)
    have h1 : ‖EM.eval 0 - Complex.exp (q 0)‖ < c₂ / 2 :=
      lt_of_lt_of_le h0 (min_le_right _ _)
    have h2 : c₂ ≤ ‖Complex.exp (q 0)‖ := hc2min 0 (by
      rw [Metric.mem_closedBall, dist_self]; exact hr0.le)
    rw [hzero] at h1
    simp at h1
    linarith [h1, h2, hc2gt]
  have hEMnoroot : ∀ α ∈ EM.roots, r ≤ ‖α‖ := by
    intro α hα
    by_contra hlt
    have hlt' : ‖α‖ < r := not_le.mp hlt
    have hαball : α ∈ Metric.closedBall (0 : ℂ) r := by
      rw [Metric.mem_closedBall, dist_zero_right]; exact le_of_lt hlt'
    have h0 := hM₀ M₀ le_rfl α hαball
    have h1 : ‖EM.eval α - Complex.exp (q α)‖ < c₂ / 2 :=
      lt_of_lt_of_le h0 (min_le_right _ _)
    have h2 : c₂ ≤ ‖Complex.exp (q α)‖ := hc2min α hαball
    have hev : EM.eval α = 0 := (Polynomial.mem_roots hEM0).mp hα
    rw [hev] at h1
    simp at h1
    linarith [h1, h2, hc2gt]
  -- The Rouché comparison on the circle.
  have hcomp : ∀ z : ℂ, ‖z‖ = r → ‖PN.eval z - G.eval z‖ < ‖G.eval z‖ := by
    intro z hz
    have hzball : z ∈ Metric.closedBall (0 : ℂ) r := by
      rw [Metric.mem_closedBall, dist_zero_right, hz]
    have hzsph : z ∈ Metric.sphere (0 : ℂ) r := by
      rw [Metric.mem_sphere, dist_zero_right, hz]
    have hPNapprox := hN₀ N (le_max_left _ _) z hzball
    have hEMapprox := hM₀ M₀ le_rfl z hzball
    have hQle : ‖Q.eval z‖ ≤ CQ := hCQ z hzball
    have hQEm : ‖Q.eval z‖ * ‖EM.eval z - Complex.exp (q z)‖ < c₁ / 4 := by
      have h3 : ‖EM.eval z - Complex.exp (q z)‖ < c₁ / (4 * (CQ + 1)) :=
        lt_of_lt_of_le hEMapprox (min_le_left _ _)
      calc ‖Q.eval z‖ * ‖EM.eval z - Complex.exp (q z)‖
          ≤ CQ * (c₁ / (4 * (CQ + 1))) :=
            mul_le_mul hQle (le_of_lt h3) (norm_nonneg _) hCQ0
        _ = (c₁ / 4) * (CQ / (CQ + 1)) := by
            have hne : (CQ + 1 : ℝ) ≠ 0 := ne_of_gt hCQ1
            field_simp
        _ < c₁ / 4 := by
            have hdiv : CQ / (CQ + 1) < 1 := by
              rw [div_lt_one hCQ1]
              linarith [hCQ0]
            have hpos : (0 : ℝ) < c₁ / 4 := by linarith [hc1gt]
            calc (c₁ / 4) * (CQ / (CQ + 1)) < (c₁ / 4) * 1 :=
                  mul_lt_mul_of_pos_left hdiv hpos
              _ = c₁ / 4 := mul_one _
    have hFz : (fun z => f z - w) z = Q.eval z * Complex.exp (q z) := hFQ z
    have hGeval : G.eval z = Q.eval z * EM.eval z := by
      rw [hG_def, Polynomial.eval_mul]
    have hGne : 3 * c₁ / 4 ≤ ‖G.eval z‖ := by
      have h3 : c₁ ≤ ‖Q.eval z * Complex.exp (q z)‖ := by
        rw [← hFz]
        exact hc1min z hzsph
      have h4 : ‖Q.eval z * Complex.exp (q z)‖
          ≤ ‖G.eval z‖ + ‖G.eval z - Q.eval z * Complex.exp (q z)‖ := by
        have h := norm_sub_norm_le (Q.eval z * Complex.exp (q z)) (G.eval z)
        have h2 : ‖Q.eval z * Complex.exp (q z) - G.eval z‖
            = ‖G.eval z - Q.eval z * Complex.exp (q z)‖ := norm_sub_rev _ _
        linarith [h, h2]
      have h5 : ‖G.eval z - Q.eval z * Complex.exp (q z)‖ < c₁ / 4 := by
        have heq : G.eval z - Q.eval z * Complex.exp (q z)
            = Q.eval z * (EM.eval z - Complex.exp (q z)) := by
          rw [hGeval]; ring
        rw [heq, norm_mul]
        exact hQEm
      linarith [h3, h4, h5]
    have h6 : ‖(fun z => f z - w) z - G.eval z‖ < c₁ / 4 := by
      have heq : (fun z => f z - w) z - G.eval z
          = -(Q.eval z * (EM.eval z - Complex.exp (q z))) := by
        rw [hFz, hGeval]; ring
      rw [heq, norm_neg, norm_mul]
      exact hQEm
    have h7 : ‖PN.eval z - G.eval z‖
        ≤ ‖PN.eval z - (fun z => f z - w) z‖ + ‖(fun z => f z - w) z - G.eval z‖ := by
      have h := norm_add_le (PN.eval z - (fun z => f z - w) z)
        ((fun z => f z - w) z - G.eval z)
      simpa using h
    calc ‖PN.eval z - G.eval z‖
        ≤ ‖PN.eval z - (fun z => f z - w) z‖ + ‖(fun z => f z - w) z - G.eval z‖ := h7
      _ < c₁ / 4 + c₁ / 4 := add_lt_add hPNapprox h6
      _ = c₁ / 2 := by ring
      _ ≤ 3 * c₁ / 4 := by linarith [hc1gt]
      _ ≤ ‖G.eval z‖ := hGne
  have hGne0 : ∀ z : ℂ, ‖z‖ = r → G.eval z ≠ 0 := by
    intro z hz
    have hpos : 0 < ‖G.eval z‖ := lt_of_le_of_lt (norm_nonneg _) (hcomp z hz)
    exact norm_pos_iff.mp hpos
  have hrouche := Erdos517.rouche (f := PN) (g := G) hr0 hGne0 hcomp
  have hGcount : G.countRootsInBall r = Q.natDegree := by
    rw [hG_def, countRootsInBall_mul (mul_ne_zero hQ0 hEM0),
      countRootsInBall_eq_natDegree_of_all_lt hQroots,
      countRootsInBall_eq_zero_of_no_roots hEMnoroot, add_zero]
  -- Root-escape forces `D* + 1` roots of `P_N` inside; Rouché counts `deg Q`.
  have hesc := hrootesc N hNge
  have hlt : rootModulus PN Dstar < r := lt_of_le_of_lt hesc (by
    rw [hr_def]; linarith [hRQ0, hRstar0])
  have hDcard : Dstar < PN.roots.card := by
    rw [Polynomial.splits_iff_card_roots.mp (IsAlgClosed.splits PN)]
    have hle : m ≤ PN.natDegree := by
      apply Polynomial.le_natDegree_of_ne_zero
      show (taylorPoly (fun z => f z - w) N).coeff m ≠ 0
      rw [coeff_taylorPoly, ite_eq_left hNge, taylorCoeff_fejer hn.1.injective hf w]
      exact hbm
    omega
  have hcount := card_roots_lt_of_gt_rootModulus PN Dstar hDcard (ρ := r) hlt
  have hfinal : Dstar + 1 ≤ Q.natDegree := by
    calc Dstar + 1 ≤ (PN.roots.filter (fun α => ‖α‖ < r)).card := hcount
      _ = PN.countRootsInBall r := rfl
      _ = G.countRootsInBall r := hrouche
      _ = Q.natDegree := hGcount
  omega

/-! ### §7. The plug-in: `erdos_517.variants.fejer` and the `g`-constant corollary -/

/-- **Erdős 517, Fejér variant (Biernacki 1928).** If `f(z) = ∑ aₖ z^{nₖ}` is
entire with every `aₖ ≠ 0` and `n` has Fejér gaps (`∑ 1 / nₖ < ∞`), then `f`
takes every value infinitely often. No growth hypothesis. -/
theorem erdos_517.variants.fejer {f : ℂ → ℂ} {n : ℕ → ℕ} (hn : HasFejerGaps n)
    {a : ℕ → ℂ} (ha : ∀ k, a k ≠ 0) (hf : ∀ z, HasSum (fun k => a k * z ^ n k) (f z))
    (z : ℂ) :
    {x : ℂ | f x = z}.Infinite :=
  infinite_preimage_of_fejer_gaps hn ha hf z

/-- **The `g`-constant corollary.** If a lacunary Fejér entire function `f`
admits a representation `f z = P.eval z * Complex.exp (g z)` with `P` a
polynomial, then `g` is constant. In fact the representation itself is
impossible unless `g` is constant: Biernacki gives infinitely many zeros of
`f`, but `f z = 0` forces `P.eval z = 0` (the exponential never vanishes),
so the zero set of `f` is finite unless `P = 0`, in which case `f ≡ 0`
contradicts `taylorCoeff f (n 1) = a 1 ≠ 0`. Non-constancy of `g` is not
needed for the contradiction; the conclusion follows ex falso from the
impossible representation. -/
theorem fejer_g_constant {f : ℂ → ℂ} {n : ℕ → ℕ} (hn : HasFejerGaps n)
    {a : ℕ → ℂ} (ha : ∀ k, a k ≠ 0) (hf : ∀ z, HasSum (fun k => a k * z ^ n k) (f z))
    {P : ℂ[X]} {g : ℂ → ℂ} (hfg : ∀ z, f z = P.eval z * Complex.exp (g z)) :
    ∃ c, ∀ z, g z = c := by
  have hinf : {x : ℂ | f x = 0}.Infinite := infinite_preimage_of_fejer_gaps hn ha hf 0
  have hn1 : n 1 ≠ 0 := by
    have h1 : (0 : ℕ) < n 1 := lt_of_le_of_lt (Nat.zero_le _) (hn.1 zero_lt_one)
    omega
  by_contra _hcon
  have hfin : {x : ℂ | f x = 0}.Finite := by
    by_cases hP : P = 0
    · -- Then `f ≡ 0`, contradicting `taylorCoeff f (n 1) = a 1 ≠ 0`.
      exfalso
      have hcoef := taylorCoeff_fejer hn.1.injective hf (0 : ℂ) (n 1)
      have hF0 : (fun z => f z - (0 : ℂ)) = f := by funext z; simp
      rw [hF0, fejerCoeff_at_n hn.1.injective 1 hn1] at hcoef
      have hf0 : ∀ z, f z = 0 := by
        intro z
        rw [hfg z, hP]
        simp
      have htc0 : Polya.taylorCoeff f (n 1) = 0 := by
        have hfe : f = fun _ => (0 : ℂ) := funext hf0
        rw [hfe, Polya.taylorCoeff, iteratedDeriv_const, ite_eq_right hn1, mul_zero]
      rw [htc0] at hcoef
      exact ha 1 hcoef.symm
    · -- `f z = 0 → P.eval z = 0`, so the zero set is contained in `↑P.roots.toFinset`.
      have hsub : {x : ℂ | f x = 0} ⊆ ↑P.roots.toFinset := by
        intro z hz
        simp only [Set.mem_ofPred_eq] at hz
        rw [hfg z] at hz
        have hPz : P.eval z = 0 := by
          by_contra hne
          exact mul_ne_zero hne (Complex.exp_ne_zero _) hz
        simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hP]
        exact hPz
      exact Set.Finite.subset (Finset.finite_toSet _) hsub
  exact hinf hfin

#print axioms infinite_preimage_of_fejer_gaps
#print axioms erdos_517.variants.fejer
#print axioms fejer_g_constant

end Erdos517

