module
public import Mathlib
public import Erdos517.Factor

/-! # Fabry series with cancellations
The main input has the quantifiers of Formal Conjectures 517.
No analytic descent is assumed silently. -/

@[expose] public section
open Filter Set
namespace FabryTransfer

def Gaps (n : ℕ → ℕ) : Prop :=
  StrictMono n ∧ Tendsto (fun k => (n k : ℝ) / k) atTop atTop

def Main517 : Prop :=
  ∀ {f : ℂ → ℂ} {n : ℕ → ℕ}, Gaps n →
    ∀ {a : ℕ → ℂ}, (∀ k, a k ≠ 0) →
    (∀ z, HasSum (fun k => a k * z ^ n k) (f z)) →
    ∀ w : ℂ, {x : ℂ | f x = w}.Infinite

theorem subsequence {n m : ℕ → ℕ} (hn : Gaps n) (hm : StrictMono m) :
    Gaps (n ∘ m) := by
  refine ⟨hn.1.comp hm, tendsto_atTop_mono (f := fun k => (n k : ℝ) / k) ?_ hn.2⟩
  intro k
  exact div_le_div_of_nonneg_right (by exact_mod_cast hn.1.monotone (hm.id_le k))
    (Nat.cast_nonneg k)

theorem masked (H : Main517) {f : ℂ → ℂ} {n : ℕ → ℕ} (hn : Gaps n)
    {a : ℕ → ℂ} (ha : {k | a k ≠ 0}.Infinite)
    (hf : ∀ z, HasSum (fun k => a k * z ^ n k) (f z)) (w : ℂ) :
    {x : ℂ | f x = w}.Infinite := by
  classical
  let p := fun k => a k ≠ 0
  have hi : (Set.ofPred p).Infinite := ha
  have hm := Nat.nth_strictMono hi
  refine H (subsequence hn hm) (a := a ∘ Nat.nth p) (Nat.nth_mem_of_infinite hi) ?_ w
  intro z
  have hz : ∀ k ∉ Set.range (Nat.nth p), a k * z ^ n k = 0 := by
    rw [Nat.range_nth_of_infinite hi]
    intro k hk
    have h : ¬ a k ≠ 0 := hk
    rw [not_not.mp h, zero_mul]
  exact (hm.injective.hasSum_iff hz).mpr (hf z)

/-- A difference of dilates may cancel infinitely many coefficients. -/
theorem dilation (H : Main517) {f : ℂ → ℂ} {n : ℕ → ℕ} (hn : Gaps n)
    {a : ℕ → ℂ} (ha : ∀ k, a k ≠ 0)
    (hf : ∀ z, HasSum (fun k => a k * z ^ n k) (f z))
    (q c : ℂ) (hs : {k | q ^ n k ≠ c}.Infinite) (w : ℂ) :
    {x : ℂ | f (q * x) - c * f x = w}.Infinite := by
  refine masked H (f := fun x => f (q * x) - c * f x) hn
    (a := fun k => a k * (q ^ n k - c)) ?_ ?_ (w := w)
  · exact hs.mono fun k hk => mul_ne_zero (ha k) (sub_ne_zero.mpr hk)
  intro z
  have h := (hf (q * z)).sub ((hf z).mul_left c)
  convert h using 1
  funext k
  rw [mul_pow]
  ring

-- Local copy of the repository lemma in Erdos517/Main.lean for isolated replay.
theorem gaps_unbounded_of_hasFabryGaps {n : ℕ → ℕ} (hn : StrictMono n)
    (hfab : Tendsto (fun k => (n k : ℝ) / k) atTop atTop) (D : ℕ) :
    ∃ᶠ k in atTop, D < n (k + 1) - n k := by
  rw [Filter.frequently_atTop]
  intro K
  by_contra! hsmall
  -- For `k ≥ K`, `n k ≤ n K + D (k - K)`, so `n k / k ≤ n K + D` for `k ≥ max K 1`.
  have hlin : ∀ j, n (K + j) ≤ n K + D * j := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have := hsmall (K + j) (Nat.le_add_right K j)
      rw [← add_assoc]
      have hm : n (K + j) ≤ n (K + j + 1) := hn.monotone (Nat.le_succ _)
      rw [Nat.mul_succ]
      omega
  have hev := hfab.eventually_gt_atTop ((n K : ℝ) + D)
  obtain ⟨k, hk⟩ := (hev.and (eventually_ge_atTop (K + 1))).exists
  obtain ⟨hk1, hk2⟩ := hk
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hle : (n k : ℝ) ≤ (n K + D) * k := by
    have := hlin (k - K)
    rw [Nat.add_sub_cancel' (by omega)] at this
    have h' : (n k : ℝ) ≤ n K + D * (k - K : ℕ) := by exact_mod_cast this
    have h'' : ((k - K : ℕ) : ℝ) ≤ k := by exact_mod_cast Nat.sub_le k K
    have h1 : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
    have hnK : (0 : ℝ) ≤ n K := Nat.cast_nonneg _
    have hD : (0 : ℝ) ≤ D := Nat.cast_nonneg _
    nlinarith
  rw [lt_div_iff₀ hk0] at hk1
  linarith

open Finset in
theorem rank_bound {n m : ℕ → ℕ} (hn : StrictMono n) (hm : StrictMono m)
    {D M : ℕ} (hs : ∀ i, m i < M ∨ ∃ k s, s ≤ D ∧ m i = n k + s)
    (j K : ℕ) (hj : M + K * (D + 1) ≤ j) : n K ≤ m j := by
  by_contra! h
  have sub : (range (j+1)).image m ⊆ range M ∪
      ((range K ×ˢ range (D+1)).image fun x => n x.1 + x.2) := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    rcases hs i with hi' | ⟨k,s,hs',he⟩
    · exact mem_union_left _ (mem_range.mpr hi')
    have hlt := (hm.monotone (Nat.le_of_lt_succ (mem_range.mp hi))).trans_lt h
    have hk : k < K := hn.lt_iff_lt.mp (by omega)
    exact mem_union_right _ (mem_image.mpr ⟨(k,s),
      mem_product.mpr ⟨mem_range.mpr hk, mem_range.mpr (by exact Nat.lt_succ_of_le hs')⟩, he.symm⟩)
  have hc := (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add (Nat.le_refl _) Finset.card_image_le))
  rw [Finset.card_image_of_injective _ hm.injective, Finset.card_product, Finset.card_range, Finset.card_range,
    Finset.card_range, Finset.card_range] at hc
  omega

theorem spread {n m : ℕ → ℕ} (hn : Gaps n) (hm : StrictMono m)
    {D M : ℕ} (hs : ∀ i, m i < M ∨ ∃ k s, s ≤ D ∧ m i = n k + s) : Gaps m := by
  refine ⟨hm, tendsto_atTop.2 ?_⟩
  intro b
  let C := D + 1
  have hC : 0 < C := Nat.succ_pos _
  obtain ⟨N,hN⟩ := eventually_atTop.1
    (hn.2.eventually_ge_atTop (max b 0 * (M + 2 * (C : ℝ))))
  filter_upwards [eventually_ge_atTop (M + (N+1)*C)] with j hj
  let k := (j-M) / C
  have hk : N+1 ≤ k := (Nat.le_div_iff_mul_le hC).2 (by omega)
  have hd : k * C ≤ j-M := Nat.div_mul_le_self _ _
  have hlt : j-M < (k+1)*C := (Nat.div_lt_iff_lt_mul hC).mp (Nat.lt_succ_self k)
  have hr : (n k : ℝ) ≤ m j := by exact_mod_cast rank_bound hn.1 hm hs j k (by change M + k * C ≤ j; omega)
  have hj' : (j : ℝ) ≤ (M + 2 * (C : ℝ)) * k := by
    have hh : j ≤ (M + 2*C)*k := by
      rw [Nat.add_mul, Nat.mul_comm M, Nat.mul_comm (2*C), ← Nat.mul_assoc]
      rw [Nat.add_mul, Nat.one_mul] at hlt
      have hjk : j ≤ M + k*C + C := by omega
      nlinarith [Nat.mul_le_mul_right M (show 1 ≤ k by omega), Nat.mul_le_mul_right C (show 1 ≤ k by omega)]
    exact_mod_cast hh
  have hpos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hjpos : (0 : ℝ) < j := by
    exact_mod_cast (show 0 < j by have hp : 0 < (N+1)*C := Nat.mul_pos (Nat.succ_pos N) hC; omega)
  apply (le_div_iff₀ hjpos).2
  calc
    _ ≤ max b 0 * j := mul_le_mul_of_nonneg_right (le_max_left _ _) hjpos.le
    _ ≤ max b 0 * ((M + 2 * (C : ℝ)) * k) :=
      mul_le_mul_of_nonneg_left hj' (le_max_right _ _)
    _ ≤ (n k : ℝ) := by rw [← mul_assoc]; exact (le_div_iff₀ hpos).1 (hN k (by omega))
    _ ≤ _ := hr

/-- The output agrees past M with a variable finite band. -/
def Band (a b : ℕ → ℂ) (T : ℕ → ℕ → ℂ) (D M : ℕ) : Prop :=
  ∀ j ≥ M, b j = ∑ s ∈ Finset.range (D+1),
    if s ≤ j then a (j-s) * T s (j-s) else 0

theorem band_support {a b : ℕ → ℂ} {T : ℕ → ℕ → ℂ} {D M : ℕ}
    (hb : Band a b T D M) {n : ℕ → ℕ} (ha : ∀ j, a j ≠ 0 ↔ j ∈ Set.range n)
    (j : ℕ) (hj : b j ≠ 0) : j < M ∨ ∃ k s, s ≤ D ∧ j = n k + s := by
  by_cases h : j < M
  · exact Or.inl h
  right
  rw [hb j (by omega)] at hj
  obtain ⟨s,hs,ht⟩ := Finset.exists_ne_zero_of_sum_ne_zero hj
  have hsj : s ≤ j := by by_contra hh; simp [hh] at ht
  have hne : a (j-s) ≠ 0 := by intro hh; simp [hh] at ht
  obtain ⟨k,hk⟩ := (ha _).mp hne
  exact ⟨k,s,Nat.le_of_lt_succ (Finset.mem_range.mp hs),by omega⟩

theorem edge {a b : ℕ → ℂ} {T : ℕ → ℕ → ℂ} {D M : ℕ}
    (hb : Band a b T D M) {n : ℕ → ℕ} (hn : StrictMono n)
    (ha : ∀ j, a j ≠ 0 ↔ j ∈ Set.range n)
    (k : ℕ) (hk : M ≤ n k + D) (hg : D < n (k+1) - n k) :
    b (n k+D) = a (n k) * T D (n k) := by
  rw [hb _ hk, Finset.sum_eq_single_of_mem D (Finset.mem_range.mpr (Nat.lt_succ_self D))]
  · simp
  intro s hs hne
  have hsd := Finset.mem_range.mp hs
  have hz : a (n k+D-s) = 0 := by
    by_contra hh
    obtain ⟨i,hi⟩ := (ha _).mp hh
    have h₁ : k < i := hn.lt_iff_lt.mp (by omega)
    have h₂ := hn.monotone (show k+1 ≤ i by omega)
    omega
  simp [hz]

theorem output_gaps {a b : ℕ → ℂ} {T : ℕ → ℕ → ℂ} {D M : ℕ}
    (hb : Band a b T D M) {n : ℕ → ℕ} (hn : Gaps n)
    (ha : ∀ j, a j ≠ 0 ↔ j ∈ Set.range n)
    (ht : ∀ᶠ j in atTop, T D j ≠ 0) :
    ∃ m, Gaps m ∧ ∀ j, b j ≠ 0 ↔ j ∈ Set.range m := by
  classical
  let p := fun j => b j ≠ 0
  have hi : (Set.ofPred p).Infinite := by
    intro hf
    obtain ⟨B,hB⟩ := hf.bddAbove
    have hg := gaps_unbounded_of_hasFabryGaps hn.1 hn.2 D
    obtain ⟨k,hk,htk,hbig⟩ := (hg.and_eventually
      ((hn.1.tendsto_atTop.eventually ht).and (eventually_gt_atTop (B+M)))).exists
    have hkn : k ≤ n k := hn.1.id_le k
    have hmem : n k+D ∈ Set.ofPred p := by
      change b (n k+D) ≠ 0
      rw [edge hb hn.1 ha k (by omega) hk]
      exact mul_ne_zero ((ha _).mpr ⟨k,rfl⟩) htk
    have := hB hmem
    omega
  refine ⟨Nat.nth p, spread hn (Nat.nth_strictMono hi) (M := M) (D := D) ?_, ?_⟩
  · exact fun i => band_support hb ha _ (Nat.nth_mem_of_infinite hi i)
  · intro j
    rw [Nat.range_nth_of_infinite hi]
    rfl

theorem transfer (H : Main517) {a b : ℕ → ℂ} {T : ℕ → ℕ → ℂ} {D M : ℕ}
    (hb : Band a b T D M) {n : ℕ → ℕ} (hn : Gaps n)
    (ha : ∀ j, a j ≠ 0 ↔ j ∈ Set.range n)
    (ht : ∀ᶠ j in atTop, T D j ≠ 0)
    {g : ℂ → ℂ} (hg : ∀ z, HasSum (fun j => b j * z ^ j) (g z)) (w : ℂ) :
    {z : ℂ | g z = w}.Infinite := by
  obtain ⟨m,hm,hs⟩ := output_gaps hb hn ha ht
  refine H hm (a := b ∘ m) (fun i => (hs _).mpr ⟨i,rfl⟩) ?_ w
  intro z
  have hz : ∀ j ∉ Set.range m, b j * z ^ j = 0 := by
    intro j hj
    rw [not_not.mp (mt (hs j).mp hj), zero_mul]
  exact (hm.1.injective.hasSum_iff hz).mpr (hg z)

/-- Equality at the cut permits complete cancellation of the edge coefficient. -/
theorem boundary :
    (∑ s ∈ Finset.range 2, (if 1 - s = 0 then (1 : ℂ) else -1)) ≠ (1 : ℂ) := by
  norm_num [Finset.sum_range_succ]

open Finset Polynomial

private theorem shift_sum {a : ℕ → ℂ} {z v : ℂ}
    (h : HasSum (fun i => a i * z ^ i) v) (s : ℕ) :
    HasSum (fun j => (if s ≤ j then a (j-s) else 0) * z ^ j) (z ^ s * v) := by
  have hi : Function.Injective (fun i : ℕ => s+i) := fun _ _ he => Nat.add_left_cancel he
  have hz : ∀ j ∉ Set.range (fun i : ℕ => s+i),
      (if s ≤ j then a (j-s) else 0) * z ^ j = 0 := by
    intro j hj
    have hlt : ¬ s ≤ j := fun hsj => hj ⟨j-s,Nat.add_sub_of_le hsj⟩
    simp [hlt]
  apply (hi.hasSum_iff hz).mp
  convert h.mul_left (z ^ s) using 1
  funext i
  simp [pow_add, mul_left_comm]

private theorem sum_series (S : Finset ℕ) (a : ℕ → ℕ → ℂ) (v : ℕ → ℂ) (z : ℂ)
    (h : ∀ s, HasSum (fun i => a s i * z ^ i) (v s)) :
    HasSum (fun j => (∑ s ∈ S, if s ≤ j then a s (j-s) else 0) * z ^ j)
      (∑ s ∈ S, z ^ s * v s) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert s S hs ih =>
    simpa only [sum_insert hs, add_mul] using (shift_sum (h s) s).add ih

theorem polynomial_target (H : Main517) {n : ℕ → ℕ} (hn : Gaps n)
    {a : ℕ → ℂ} (ha : ∀ j, a j ≠ 0 ↔ j ∈ Set.range n)
    {f : ℂ → ℂ} (hf : ∀ z, HasSum (fun j => a j * z ^ j) (f z))
    (Q P : ℂ[X]) (hQ : Q ≠ 0) :
    {z : ℂ | Q.eval z * f z = P.eval z}.Infinite := by
  let b := fun j => (∑ s ∈ range (Q.natDegree+1),
    if s ≤ j then a (j-s) * Q.coeff s else 0) - P.coeff j
  have hb : Band a b (fun s _ => Q.coeff s) Q.natDegree (P.natDegree+1) := by
    intro j hj
    simp only [b, coeff_eq_zero_of_natDegree_lt (show P.natDegree < j by omega), sub_zero]
  have hg : ∀ z, HasSum (fun j => b j * z ^ j) (Q.eval z * f z - P.eval z) := by
    intro z
    have h₁ := sum_series (range (Q.natDegree+1)) (fun s i => a i * Q.coeff s)
      (fun s => f z * Q.coeff s) z (fun s => by
        convert (hf z).mul_right (Q.coeff s) using 1
        funext i
        ring)
    have h₂ : HasSum (fun j => P.coeff j * z ^ j) (P.eval z) := by
      rw [Polynomial.eval_eq_sum_range]
      apply hasSum_sum_of_ne_finset_zero
      intro j hj
      rw [coeff_eq_zero_of_natDegree_lt (show P.natDegree < j by
        simp only [Finset.mem_range] at hj; omega), zero_mul]
    have he : (∑ s ∈ range (Q.natDegree+1), z ^ s * (f z * Q.coeff s)) =
        Q.eval z * f z := by
      rw [Polynomial.eval_eq_sum_range, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [he] at h₁
    simpa only [b, sub_mul] using h₁.sub h₂
  simpa only [sub_eq_zero] using transfer H hb hn ha
    (Eventually.of_forall fun _ => Polynomial.leadingCoeff_ne_zero.mpr hQ)
    (g := fun z => Q.eval z * f z - P.eval z) hg 0

theorem rational_target (H : Main517) {n : ℕ → ℕ} (hn : Gaps n)
    {a : ℕ → ℂ} (ha : ∀ k, a k ≠ 0)
    {f : ℂ → ℂ} (hf : ∀ z, HasSum (fun k => a k * z ^ n k) (f z))
    (Q P : ℂ[X]) (hQ : Q ≠ 0) :
    {z : ℂ | Q.eval z ≠ 0 ∧ f z = P.eval z / Q.eval z}.Infinite := by
  classical
  let d := Function.extend n a (0 : ℕ → ℂ)
  have hd : ∀ j, d j ≠ 0 ↔ j ∈ Set.range n := by
    intro j
    by_cases hj : j ∈ Set.range n
    · obtain ⟨k,rfl⟩ := hj
      exact iff_of_true (by simpa only [d, hn.1.injective.extend_apply] using ha k)
        ⟨k,rfl⟩
    · have hzero : d j = 0 := Function.extend_apply' _ _ _ hj
      simp [hzero,hj]
  have hs : ∀ z, HasSum (fun j => d j * z ^ j) (f z) := by
    intro z
    have hz : ∀ j ∉ Set.range n, d j * z ^ j = 0 := by
      intro j hj
      rw [not_not.mp (mt (hd j).mp hj), zero_mul]
    apply (hn.1.injective.hasSum_iff hz).mp
    simpa only [Function.comp_def,d,hn.1.injective.extend_apply] using hf z
  have h := polynomial_target H hn hd hs Q P hQ
  apply (h.sdiff Q.roots.toFinset.finite_toSet).mono
  rintro z ⟨hz,hz'⟩
  have hne : Q.eval z ≠ 0 := fun he => hz' (Multiset.mem_toFinset.mpr
    ((Polynomial.mem_roots hQ).mpr he))
  exact ⟨hne,(eq_div_iff hne).mpr ((mul_comm _ _).trans hz)⟩


-- Taylor-series uniqueness from Erdos517/Coeff.lean, isolated for replay.
open Nat in
noncomputable def taylorCoeff (f : ℂ → ℂ) (m : ℕ) : ℂ := (m ! : ℂ)⁻¹ * iteratedDeriv m f 0

/-- A power series that converges everywhere is a power series expansion on the whole plane. -/
theorem hasFPowerSeriesOnBall_of_hasSum {d : ℕ → ℂ} {f : ℂ → ℂ}
    (h : ∀ z : ℂ, HasSum (fun m => d m * z ^ m) (f z)) :
    HasFPowerSeriesOnBall f (FormalMultilinearSeries.ofScalars ℂ d) 0 ⊤ := by
  set p := FormalMultilinearSeries.ofScalars ℂ d
  have hrad : p.radius = ⊤ := by
    refine ENNReal.eq_top_of_forall_nnreal_le fun r => ?_
    have ht : Tendsto (fun m => d m * ((r : ℝ) : ℂ) ^ m) atTop (nhds 0) :=
      (h (r : ℝ)).summable.tendsto_atTop_zero
    obtain ⟨C, hC⟩ := ht.norm.bddAbove_range
    refine p.le_radius_of_bound C fun m => ?_
    have := hC ⟨m, rfl⟩
    simpa [p, FormalMultilinearSeries.ofScalars_norm, norm_pow, Complex.norm_real] using this
  exact
    { r_le := hrad.ge
      r_pos := ENNReal.zero_lt_top
      hasSum := fun {y} _ => by
        simpa [p, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, mul_comm] using h y }

/-- A power series that converges everywhere defines an entire function. -/
theorem differentiable_of_hasSum {d : ℕ → ℂ} {f : ℂ → ℂ}
    (h : ∀ z : ℂ, HasSum (fun m => d m * z ^ m) (f z)) : Differentiable ℂ f := fun z =>
  ((hasFPowerSeriesOnBall_of_hasSum h).analyticAt_of_mem (by simp)).differentiableAt

/-- A power series that sums to zero everywhere has zero coefficients. -/
theorem eq_zero_of_hasSum_zero {d : ℕ → ℂ} (h : ∀ z : ℂ, HasSum (fun m => d m * z ^ m) 0) :
    d = 0 := by
  have hp := (hasFPowerSeriesOnBall_of_hasSum (f := fun _ => (0 : ℂ)) h).hasFPowerSeriesAt.eq_zero
  exact (FormalMultilinearSeries.ofScalars_series_eq_zero (E := ℂ)).mp hp

/-- Re-index a lacunary series as an ordinary power series. -/
theorem hasSum_extend {n : ℕ → ℕ} (hn : Function.Injective n) {a : ℕ → ℂ} {f : ℂ → ℂ}
    (hsum : ∀ z, HasSum (fun k => a k * z ^ n k) (f z)) (z : ℂ) :
    HasSum (fun m => Function.extend n a 0 m * z ^ m) (f z) := by
  have hx : (fun m => Function.extend n a 0 m * z ^ m) =
      Function.extend n (fun k => a k * z ^ n k) 0 := by
    funext m
    by_cases hm : ∃ k, n k = m
    · obtain ⟨k, rfl⟩ := hm
      simp [hn.extend_apply]
    · simp [Function.extend_apply' _ _ _ hm]
  rw [hx, hasSum_extend_zero hn]
  exact hsum z

/-- Two power series expansions of the same function on `ℂ` have equal coefficients. -/
theorem taylorCoeff_eq_of_hasSum {f : ℂ → ℂ} (hf : Differentiable ℂ f) {e : ℕ → ℂ}
    (he : ∀ z, HasSum (fun m => e m * z ^ m) (f z)) (m : ℕ) : e m = taylorCoeff f m := by
  have ht : ∀ z, HasSum (fun m => taylorCoeff f m * z ^ m) (f z) := fun z => by
    have := Complex.hasSum_taylorSeries_of_entire hf 0 z
    simpa [taylorCoeff, smul_eq_mul, mul_comm, mul_left_comm, mul_assoc] using this
  have h0 := eq_zero_of_hasSum_zero (d := fun m => e m - taylorCoeff f m) fun z => by
    simpa [sub_mul] using (he z).sub (ht z)
  exact sub_eq_zero.mp (congrFun h0 m)


open Nat in
private theorem euler_step {a : ℕ → ℂ} {f : ℂ → ℂ}
    (hf : ∀ z, HasSum (fun j => a j * z ^ j) (f z)) (z : ℂ) :
    HasSum (fun j => (a j * j) * z ^ j) (z * deriv f z) := by
  have hd := differentiable_of_hasSum hf
  have hd' : Differentiable ℂ (deriv f) := hd.deriv
  have hs : HasSum (fun j => taylorCoeff (deriv f) j * z ^ j) (deriv f z) := by
    simpa [taylorCoeff, smul_eq_mul, mul_comm, mul_left_comm, mul_assoc] using
      Complex.hasSum_taylorSeries_of_entire hd' 0 z
  have h := shift_sum hs 1
  rw [pow_one] at h
  convert h using 1
  funext j
  cases j with
  | zero => simp
  | succ j =>
    rw [taylorCoeff_eq_of_hasSum hd hf (j+1)]
    rw [ite_eq_left (show 1 ≤ j+1 by omega), Nat.add_sub_cancel, taylorCoeff, taylorCoeff,
      iteratedDeriv_succ', factorial_succ, Nat.cast_mul]
    have hp : (j ! : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos j).ne'
    have hq : ((j+1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero j)
    field_simp

noncomputable def theta (f : ℂ → ℂ) (z : ℂ) := z * deriv f z

private theorem theta_pow {a : ℕ → ℂ} {f : ℂ → ℂ}
    (hf : ∀ z, HasSum (fun j => a j * z ^ j) (f z)) (k : ℕ) :
    ∀ z, HasSum (fun j => (a j * (j : ℂ) ^ k) * z ^ j) (theta^[k] f z) := by
  induction k with
  | zero => simpa using hf
  | succ k ih =>
    intro z
    rw [Function.iterate_succ_apply']
    simpa only [theta, pow_succ, mul_assoc] using
      euler_step (a := fun j => a j * (j : ℂ) ^ k) ih z

noncomputable def applySymbol (P : ℂ[X]) (f : ℂ → ℂ) (z : ℂ) :=
  ∑ k ∈ range (P.natDegree+1), P.coeff k * theta^[k] f z

private theorem symbol_series {a : ℕ → ℂ} {f : ℂ → ℂ}
    (hf : ∀ z, HasSum (fun j => a j * z ^ j) (f z)) (P : ℂ[X]) (z : ℂ) :
    HasSum (fun j => (a j * P.eval (j : ℂ)) * z ^ j) (applySymbol P f z) := by
  simp only [Polynomial.eval_eq_sum_range, Finset.mul_sum, Finset.sum_mul, applySymbol]
  generalize range (P.natDegree+1) = S
  induction S using Finset.induction_on with
  | empty => simp
  | @insert k S hk ih =>
    simp only [sum_insert hk]
    apply HasSum.add _ ih
    convert (theta_pow hf k z).mul_left (P.coeff k) using 1
    funext j
    ring

noncomputable def operator (D : ℕ) (T : ℕ → ℂ[X]) (f : ℂ → ℂ) (z : ℂ) :=
  ∑ s ∈ range (D+1), z ^ s * applySymbol (T s) f z

theorem operator_band {a : ℕ → ℂ} {f : ℂ → ℂ}
    (hf : ∀ z, HasSum (fun j => a j * z ^ j) (f z))
    (D : ℕ) (T : ℕ → ℂ[X]) (P : ℂ[X]) :
    ∃ b, Band a b (fun s j => (T s).eval (j : ℂ)) D (P.natDegree+1) ∧
      ∀ z, HasSum (fun j => b j * z ^ j) (operator D T f z - P.eval z) := by
  let b := fun j => (∑ s ∈ range (D+1),
    if s ≤ j then a (j-s) * (T s).eval ((j-s : ℕ) : ℂ) else 0) - P.coeff j
  refine ⟨b, ?_, ?_⟩
  · intro j hj
    simp only [b, coeff_eq_zero_of_natDegree_lt (show P.natDegree < j by omega), sub_zero]
  intro z
  have h₁ := sum_series (range (D+1)) (fun s i => a i * (T s).eval (i : ℂ))
    (fun s => applySymbol (T s) f z) z (fun s => symbol_series hf (T s) z)
  have h₂ : HasSum (fun j => P.coeff j * z ^ j) (P.eval z) := by
    rw [Polynomial.eval_eq_sum_range]
    apply hasSum_sum_of_ne_finset_zero
    intro j hj
    rw [coeff_eq_zero_of_natDegree_lt (show P.natDegree < j by
      simp only [Finset.mem_range] at hj; omega), zero_mul]
  simpa only [operator, b, sub_mul] using h₁.sub h₂

theorem top_nonzero {P : ℂ[X]} (h : P ≠ 0) :
    ∀ᶠ j : ℕ in atTop, P.eval (j : ℂ) ≠ 0 := by
  have hi : Function.Injective (fun j : ℕ => (j : ℂ)) := Nat.cast_injective
  have hf := P.roots.toFinset.finite_toSet.preimage hi.injOn
  obtain ⟨B,hB⟩ := hf.bddAbove
  filter_upwards [eventually_gt_atTop B] with j hj
  exact fun he => (not_le.mpr hj) (hB (show (j : ℂ) ∈ P.roots.toFinset from
    Multiset.mem_toFinset.mpr ((Polynomial.mem_roots h).mpr he)))

/-- Unconditional closure under polynomial Euler operators and finite edits. -/
theorem operator_fabry {n : ℕ → ℕ} (hn : Gaps n)
    {a : ℕ → ℂ} (ha : ∀ k, a k ≠ 0)
    {f : ℂ → ℂ} (hf : ∀ z, HasSum (fun k => a k * z ^ n k) (f z))
    (D : ℕ) (T : ℕ → ℂ[X]) (ht : T D ≠ 0) (P : ℂ[X]) :
    ∃ (m : ℕ → ℕ) (c : ℕ → ℂ), Gaps m ∧ (∀ i, c i ≠ 0) ∧
      ∀ z, HasSum (fun i => c i * z ^ m i) (operator D T f z - P.eval z) := by
  classical
  have ha' : ∀ j, Function.extend n a (0 : ℕ → ℂ) j ≠ 0 ↔ j ∈ Set.range n := by
    intro j
    by_cases hj : j ∈ Set.range n
    · obtain ⟨k,rfl⟩ := hj
      exact iff_of_true (by simpa only [hn.1.injective.extend_apply] using ha k) ⟨k,rfl⟩
    · simp [Function.extend_apply' _ _ _ (show ¬ ∃ k, n k = j from hj),hj]
  obtain ⟨b,hb,hs⟩ := operator_band (hasSum_extend hn.1.injective hf) D T P
  obtain ⟨m,hm,he⟩ := output_gaps hb hn ha' (top_nonzero ht)
  refine ⟨m,b ∘ m,hm,fun i => (he _).mpr ⟨i,rfl⟩,?_⟩
  intro z
  have hz : ∀ j ∉ Set.range m, b j * z ^ j = 0 := by
    intro j hj
    rw [not_not.mp (mt (he j).mp hj), zero_mul]
  exact (hm.1.injective.hasSum_iff hz).mpr (hs z)

theorem operator_target (H : Main517) {n : ℕ → ℕ} (hn : Gaps n)
    {a : ℕ → ℂ} (ha : ∀ k, a k ≠ 0)
    {f : ℂ → ℂ} (hf : ∀ z, HasSum (fun k => a k * z ^ n k) (f z))
    (D : ℕ) (T : ℕ → ℂ[X]) (ht : T D ≠ 0) (P : ℂ[X]) :
    {z : ℂ | operator D T f z = P.eval z}.Infinite := by
  obtain ⟨m,c,hm,hc,hs⟩ := operator_fabry hn ha hf D T ht P
  simpa only [sub_eq_zero] using H (f := fun z => operator D T f z - P.eval z) hm hc hs 0

theorem operator_rational (H : Main517) {n : ℕ → ℕ} (hn : Gaps n)
    {a : ℕ → ℂ} (ha : ∀ k, a k ≠ 0)
    {f : ℂ → ℂ} (hf : ∀ z, HasSum (fun k => a k * z ^ n k) (f z))
    (D : ℕ) (T : ℕ → ℂ[X]) (ht : T D ≠ 0) (Q P : ℂ[X]) (hQ : Q ≠ 0) :
    {z : ℂ | Q.eval z ≠ 0 ∧ operator D T f z = P.eval z / Q.eval z}.Infinite := by
  obtain ⟨m,c,hm,hc,hs⟩ := operator_fabry hn ha hf D T ht 0
  have hs' : ∀ z, HasSum (fun k => c k * z ^ m k) (operator D T f z) := by
    simpa using hs
  exact rational_target H hm hc hs' Q P hQ

/-- No nontrivial normalized linear differential equation with polynomial RHS. -/
theorem no_polynomial_rhs {n : ℕ → ℕ} (hn : Gaps n)
    {a : ℕ → ℂ} (ha : ∀ k, a k ≠ 0)
    {f : ℂ → ℂ} (hf : ∀ z, HasSum (fun k => a k * z ^ n k) (f z))
    (D : ℕ) (T : ℕ → ℂ[X]) (ht : T D ≠ 0) (P : ℂ[X]) :
    ¬ ∀ z, operator D T f z = P.eval z := by
  intro he
  obtain ⟨m,c,hm,hc,hs⟩ := operator_fabry hn ha hf D T ht P
  have hz : ∀ z, HasSum (fun k => c k * z ^ m k) ((fun _ : ℂ => (0 : ℂ)) z) := by
    intro z
    simpa only [he z, sub_self] using hs z
  have hu := eq_zero_of_hasSum_zero (d := Function.extend m c 0)
    (hasSum_extend (f := fun _ => 0) hm.1.injective hz)
  apply hc 0
  simpa only [hm.1.injective.extend_apply, Pi.zero_apply] using congrFun hu (m 0)

/-! ## Exact recurrence for a finite zero set -/

def Conv (a h : ℕ → ℂ) (j : ℕ) : ℂ :=
  ∑ i ∈ range (j+1), a i * h (j-i)

def EntireSeq (a : ℕ → ℂ) : Prop :=
  ∀ z : ℂ, Summable (fun j => a j * z ^ j)

def Relation517 (a : ℕ → ℂ) (P : ℂ[X]) (h : ℕ → ℂ) : Prop :=
  ∀ j, Conv (fun i => a i * i) P.coeff j = Conv a h j

def NoRelation : Prop :=
  ∀ {n : ℕ → ℕ}, Gaps n → ∀ {a : ℕ → ℂ}, EntireSeq a →
    (∀ j, a j ≠ 0 ↔ j ∈ Set.range n) →
    ∀ {P : ℂ[X]}, P ≠ 0 → ∀ {h}, EntireSeq h → ¬ Relation517 a P h

private theorem cauchy517 {a b : ℕ → ℂ} {z u v : ℂ}
    (ha : HasSum (fun i => a i * z ^ i) u) (hb : HasSum (fun i => b i * z ^ i) v) :
    HasSum (fun j => Conv a b j * z ^ j) (u*v) := by
  have ht := hasSum_sum_range_mul_of_summable_norm ha.summable.norm hb.summable.norm
  rw [ha.tsum_eq, hb.tsum_eq] at ht
  convert ht using 1
  funext j
  rw [Conv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  have he := Nat.add_sub_of_le (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
  rw [show z^j = z^i * z^(j-i) by rw [← pow_add, he]]
  ring

private theorem relation_iff {a h : ℕ → ℂ} {F H : ℂ → ℂ}
    (ha : ∀ z, HasSum (fun i => a i * z ^ i) (F z))
    (hh : ∀ z, HasSum (fun i => h i * z ^ i) (H z)) (P : ℂ[X]) :
    Relation517 a P h ↔ ∀ z, theta F z * P.eval z = F z * H z := by
  have hp : ∀ z, HasSum (fun i => P.coeff i * z ^ i) (P.eval z) := by
    intro z
    rw [Polynomial.eval_eq_sum_range]
    apply hasSum_sum_of_ne_finset_zero
    intro i hi
    rw [coeff_eq_zero_of_natDegree_lt (show P.natDegree < i by
      simp only [Finset.mem_range] at hi; omega), zero_mul]
  have hl := fun z => cauchy517 (a := fun i => a i * i) (euler_step ha z) (hp z)
  have hr := fun z => cauchy517 (ha z) (hh z)
  constructor
  · intro e z
    have h₁ := hl z
    simp only [show Conv (fun i => a i * i) P.coeff = Conv a h from funext e] at h₁
    exact h₁.unique (hr z)
  intro e
  have hu := eq_zero_of_hasSum_zero
    (d := fun j => Conv (fun i => a i * i) P.coeff j - Conv a h j) fun z => by
      have ez := e z
      unfold theta at ez
      simpa only [sub_mul, ez, sub_self] using (hl z).sub (hr z)
  exact fun j => sub_eq_zero.mp (congrFun hu j)

private theorem factor_relation {F : ℂ → ℂ} (hd : Differentiable ℂ F)
    (hne : ∃ z, F z ≠ 0) (hfin : {z | F z = 0}.Finite) :
    ∃ (P : ℂ[X]) (H : ℂ → ℂ), P ≠ 0 ∧ Differentiable ℂ H ∧
      ∀ z, theta F z * P.eval z = F z * H z := by
  obtain ⟨P,q,hq,_,he⟩ := Erdos517.Polya.exists_poly_mul_exp hd hne hfin
  have hP : P ≠ 0 := by
    obtain ⟨z,hz⟩ := hne
    intro hh
    rw [he,hh,eval_zero,zero_mul] at hz
    exact hz rfl
  refine ⟨P, fun z => z * ((derivative P).eval z + P.eval z * deriv q z), hP,
    differentiable_id.mul ((derivative P).differentiable.add (P.differentiable.mul hq.deriv)), ?_⟩
  intro z
  have hh := (P.hasDerivAt z).mul (hq z).hasDerivAt.cexp
  unfold theta
  have e : F = (fun z => P.eval z) * (fun z => Complex.exp (q z)) := funext he
  rw [e, hh.deriv, Pi.mul_apply]
  ring

private theorem zeros_subset {F H : ℂ → ℂ} (hd : Differentiable ℂ F)
    (hh : Differentiable ℂ H) (hne : ∃ z, F z ≠ 0)
    {P : ℂ[X]} (he : ∀ z, theta F z * P.eval z = F z * H z) :
    ∀ x, F x = 0 → x = 0 ∨ P.eval x = 0 := by
  intro x hx
  by_contra! h
  have hf := hd.analyticAt x
  have ht : analyticOrderAt F x ≠ ⊤ := by
    intro ht
    obtain ⟨z,hz⟩ := hne
    have hAF : AnalyticOnNhd ℂ F Set.univ := fun y _ => hd.analyticAt y
    exact hz (hAF.eqOn_zero_of_preconnected_of_frequently_eq_zero
      isPreconnected_univ (Set.mem_univ x) ((analyticOrderAt_eq_top.mp ht).filter_mono nhdsWithin_le_nhds).frequently
      (Set.mem_univ z))
  have ho : analyticOrderAt (deriv F) x + 1 = analyticOrderAt F x := by
    simpa only [hx, sub_zero] using hf.analyticOrderAt_deriv_add_one
  have ha : AnalyticAt ℂ (fun z => z * P.eval z) x :=
    (differentiable_id.mul P.differentiable).analyticAt x
  have e : (fun z => z * P.eval z) • deriv F = H • F := by
    funext z
    change (z * P.eval z) * deriv F z = H z * F z
    rw [mul_comm (H z), ← he, theta]
    ring
  have hr := analyticOrderAt_smul ha hf.deriv
  rw [e, analyticOrderAt_smul (hh.analyticAt x) hf,
    ha.analyticOrderAt_eq_zero.mpr (mul_ne_zero h.1 h.2),zero_add] at hr
  have hle : analyticOrderAt F x ≤ analyticOrderAt (deriv F) x :=
    by rw [← hr]; exact le_add_self
  have hdne : analyticOrderAt (deriv F) x ≠ ⊤ := by
    intro htop
    rw [htop, top_add] at ho
    exact ht ho.symm
  rw [← ho] at hle
  generalize analyticOrderAt (deriv F) x = v at hdne hle
  cases v with
  | top => exact hdne rfl
  | coe v => exact Nat.not_succ_le_self v (by exact_mod_cast hle)

private theorem nonzero_sum {a : ℕ → ℂ} {F : ℂ → ℂ}
    (ha : ∀ z, HasSum (fun j => a j * z ^ j) (F z)) {i : ℕ} (hi : a i ≠ 0) :
    ∃ z, F z ≠ 0 := by
  by_contra! h
  have hu := eq_zero_of_hasSum_zero (d := a) fun z => by rw [← h z]; exact ha z
  exact hi (congrFun hu i)

theorem finite_zeros_iff_relation {a : ℕ → ℂ} {F : ℂ → ℂ}
    (ha : ∀ z, HasSum (fun j => a j * z ^ j) (F z)) {i : ℕ} (hi : a i ≠ 0) :
    {z | F z = 0}.Finite ↔ ∃ P : ℂ[X], P ≠ 0 ∧ ∃ h, EntireSeq h ∧ Relation517 a P h := by
  have hd := differentiable_of_hasSum ha
  have hne := nonzero_sum ha hi
  constructor
  · intro hf
    obtain ⟨P,H,hP,hH,he⟩ := factor_relation hd hne hf
    have hs : ∀ z, HasSum (fun j => taylorCoeff H j * z ^ j) (H z) := fun z => by
      simpa [taylorCoeff, smul_eq_mul, mul_comm, mul_left_comm, mul_assoc] using
        Complex.hasSum_taylorSeries_of_entire hH 0 z
    exact ⟨P,hP,taylorCoeff H,fun z => (hs z).summable,(relation_iff ha hs P).mpr he⟩
  rintro ⟨P,hP,h,hh,he⟩
  let H := fun z : ℂ => ∑' j, h j * z^j
  have hs : ∀ z, HasSum (fun j => h j * z ^ j) (H z) := fun z => (hh z).hasSum
  have hz := zeros_subset hd (differentiable_of_hasSum hs) hne ((relation_iff ha hs P).mp he)
  apply (P.roots.toFinset.finite_toSet.insert (0 : ℂ)).subset
  intro z hzz
  rcases hz z hzz with h0|hroot
  · exact Or.inl h0
  exact Or.inr (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP).mpr hroot))

theorem main_iff_noRelation : Main517 ↔ NoRelation := by
  constructor
  · intro H n hn a ha hs P hP h hh hr
    let F := fun z : ℂ => ∑' j, a j * z ^ j
    have hf : ∀ z, HasSum (fun j => a j * z ^ j) (F z) := fun z => (ha z).hasSum
    have hne : ∀ k, (a ∘ n) k ≠ 0 := fun k => (hs _).mpr ⟨k,rfl⟩
    have hz : ∀ z, HasSum (fun k => (a ∘ n) k * z ^ n k) (F z) := by
      intro z
      have he : ∀ j ∉ Set.range n, a j * z ^ j = 0 := by
        intro j hj
        rw [not_not.mp (mt (hs j).mp hj), zero_mul]
      exact (hn.1.injective.hasSum_iff he).mpr (hf z)
    exact H hn hne hz 0 ((finite_zeros_iff_relation hf (i := n 0) (hne 0)).mpr
      ⟨P,hP,h,hh,hr⟩)
  intro H f n hn a ha hf w hw
  obtain ⟨m,c,hm,hc,hs⟩ := operator_fabry hn ha hf 0 (fun _ => 1) one_ne_zero (C w)
  have ht : ∀ z, HasSum (fun k => c k * z ^ m k) (f z - w) := by
    simpa [operator,applySymbol] using hs
  let d := Function.extend m c (0 : ℕ → ℂ)
  have hd : ∀ j, d j ≠ 0 ↔ j ∈ Set.range m := by
    intro j
    by_cases hj : j ∈ Set.range m
    · obtain ⟨k,rfl⟩ := hj
      exact iff_of_true (by simpa only [d,hm.1.injective.extend_apply] using hc k) ⟨k,rfl⟩
    · simp [d,Function.extend_apply' _ _ _ (show ¬ ∃ k, m k = j from hj),hj]
  have hu : ∀ z, HasSum (fun j => d j * z ^ j) (f z - w) :=
    hasSum_extend (f := fun z => f z - w) hm.1.injective ht
  have hfin : {z | f z - w = 0}.Finite := by simpa only [sub_eq_zero] using hw
  obtain ⟨P,hP,h,hh,hr⟩ := (finite_zeros_iff_relation (F := fun z => f z - w)
    hu ((hd _).mpr ⟨0,rfl⟩)).mp hfin
  exact H hm (fun z => (hu z).summable) hd hP hh hr

/-- Every shift in a gap gives a row with the same earlier coefficients. -/
theorem gap_row {n : ℕ → ℕ} (hn : StrictMono n) {a h : ℕ → ℂ} {P : ℂ[X]}
    (ha : ∀ j, a j ≠ 0 ↔ j ∈ Set.range n) (hr : Relation517 a P h)
    {k s : ℕ} (hD : P.natDegree ≤ s) (hg : s < n (k+1) - n k) :
    (∑ i ∈ range (n k), a i * h (n k+s-i)) =
      a (n k) * ((n k : ℂ) * P.coeff s - h s) := by
  have hole : ∀ i, n k < i → i ≤ n k+s → a i = 0 := by
    intro i hi hi'
    by_contra hne
    obtain ⟨j,rfl⟩ := (ha i).mp hne
    have hj := hn.lt_iff_lt.mp hi
    have := hn.monotone (show k+1 ≤ j by omega)
    omega
  have he := hr (n k+s)
  unfold Conv at he
  have hl : (∑ i ∈ range (n k+s+1), a i * (i : ℂ) * P.coeff (n k+s-i)) =
      a (n k) * (n k : ℂ) * P.coeff s := by
    rw [Finset.sum_eq_single_of_mem (n k) (Finset.mem_range.mpr (by omega))]
    · rw [Nat.add_sub_cancel_left]
    intro i hi hne
    have hh := Finset.mem_range.mp hi
    by_cases hlt : i < n k
    · rw [coeff_eq_zero_of_natDegree_lt (show P.natDegree < n k+s-i by omega), mul_zero]
    rw [hole i (by omega) (by omega),zero_mul,zero_mul]
  have hright : (∑ i ∈ range (n k+s+1), a i * h (n k+s-i)) =
      ∑ i ∈ range (n k+1), a i * h (n k+s-i) := by
    symm
    refine Finset.sum_subset (Finset.range_mono (by omega)) ?_
    intro i hi hi'
    simp only [Finset.mem_range] at hi hi'
    rw [hole i (by omega) (by omega),zero_mul]
  rw [hl,hright,Finset.sum_range_succ,Nat.add_sub_cancel_left] at he
  rw [mul_sub,← mul_assoc,eq_sub_iff_add_eq]
  exact he.symm

theorem gap_opposition {n : ℕ → ℕ} (hn : StrictMono n) {a h : ℕ → ℂ} {P : ℂ[X]}
    (ha : ∀ j, a j ≠ 0 ↔ j ∈ Set.range n) (hr : Relation517 a P h)
    {k s : ℕ} (hD : P.natDegree < s) (hg : s < n (k+1) - n k) (hs : h s ≠ 0) :
    ∃ j < k, ((a (n j) * h (n k+s-n j)) / (a (n k)*h s)).re < 0 := by
  have he := gap_row hn ha hr hD.le hg
  have hne : a (n k)*h s ≠ 0 := mul_ne_zero ((ha _).mpr ⟨k,rfl⟩) hs
  have hsum : (∑ i ∈ range (n k), ((a i * h (n k+s-i)) / (a (n k)*h s)).re) = -1 := by
    rw [← Complex.re_sum, ← Finset.sum_div, he, coeff_eq_zero_of_natDegree_lt hD,
      mul_zero, zero_sub, mul_neg, neg_div, div_self hne]
    simp
  by_contra! hbad
  have hnon : 0 ≤ ∑ i ∈ range (n k), ((a i * h (n k+s-i)) / (a (n k)*h s)).re := by
    apply Finset.sum_nonneg
    intro i hi
    by_cases hz : a i = 0
    · simp [hz]
    obtain ⟨j,rfl⟩ := (ha _).mp hz
    exact hbad j (hn.lt_iff_lt.mp (Finset.mem_range.mp hi))
  linarith

theorem infinite_symbol {n : ℕ → ℕ} (hn : Gaps n) {a h : ℕ → ℂ} {P : ℂ[X]}
    (ha : ∀ j, a j ≠ 0 ↔ j ∈ Set.range n) (hP : P ≠ 0)
    (hr : Relation517 a P h) : {s | h s ≠ 0}.Infinite := by
  intro hf
  have htail : ∀ s, P.natDegree < s → h s = 0 := by
    by_contra! hex
    obtain ⟨s,hs,hne⟩ := hex
    have hmem : s ∈ hf.toFinset := hf.mem_toFinset.mpr hne
    let t := hf.toFinset.max' ⟨s,hmem⟩
    have ht : h t ≠ 0 := hf.mem_toFinset.mp (Finset.max'_mem _ _)
    have hst : s ≤ t := Finset.le_max' _ _ hmem
    obtain ⟨k,hk⟩ := (gaps_unbounded_of_hasFabryGaps hn.1 hn.2 t).exists
    obtain ⟨j,hj,hj'⟩ := gap_opposition hn.1 ha hr (hs.trans_le hst) hk ht
    have he : h (n k+t-n j) = 0 := by
      by_contra hh
      have hlt := hn.1 hj
      have hu : n k+t-n j ≤ t := Finset.le_max' _ _ (hf.mem_toFinset.mpr hh)
      omega
    simp [he] at hj'
  have hlock : ∀ k, P.natDegree < n (k+1)-n k →
      (n k : ℂ) * P.leadingCoeff = h P.natDegree := by
    intro k hk
    have he := gap_row hn.1 ha hr (s := P.natDegree) le_rfl hk
    rw [Finset.sum_eq_zero (fun i hi => by
      have := Finset.mem_range.mp hi
      rw [htail _ (by omega),mul_zero])] at he
    exact sub_eq_zero.mp ((mul_eq_zero.mp he.symm).resolve_left ((ha _).mpr ⟨k,rfl⟩))
  have hg := gaps_unbounded_of_hasFabryGaps hn.1 hn.2 P.natDegree
  obtain ⟨i,hi⟩ := hg.exists
  obtain ⟨j,hj,hij⟩ := (hg.and_eventually (eventually_gt_atTop i)).exists
  have he := mul_right_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hP)
    ((hlock i hi).trans (hlock j hj).symm)
  exact (hn.1 hij).ne (by exact_mod_cast he)

/-- One predecessor controls the whole chosen linear functional, with sharp averaging
factor 1/k. The predecessor is allowed to depend on the functional. -/
theorem gap_dual {n : ℕ → ℕ} (hn : StrictMono n) {a h : ℕ → ℂ} {P : ℂ[X]}
    (ha : ∀ j, a j ≠ 0 ↔ j ∈ Set.range n) (hr : Relation517 a P h)
    {k : ℕ} (hk : 0 < k) (S : Finset ℕ) (u : ℕ → ℂ)
    (hw : ∀ s ∈ S, P.natDegree < s ∧ s < n (k+1) - n k)
    (hu : ∑ s ∈ S, u s * h s ≠ 0) :
    ∃ j < k, ((a (n j) * (∑ s ∈ S, u s * h (n k+s-n j))) /
      (a (n k) * (∑ s ∈ S, u s * h s))).re ≤ -1 / (k : ℝ) := by
  have row : ∀ s ∈ S, (∑ j ∈ range k, a (n j) * h (n k+s-n j)) = -(a (n k)*h s) := by
    intro s hs
    obtain ⟨hD,hg⟩ := hw s hs
    have he := gap_row hn ha hr hD.le hg
    rw [coeff_eq_zero_of_natDegree_lt hD,mul_zero,zero_sub,mul_neg] at he
    rw [← he]
    let v := fun i => a i * h (n k+s-i)
    have hsub : (range k).image n ⊆ range (n k) := by
      intro i hi
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
      exact Finset.mem_range.mpr (hn (Finset.mem_range.mp hj))
    have hsum : ∑ i ∈ (range k).image n, v i = ∑ i ∈ range (n k), v i := by
      refine Finset.sum_subset hsub ?_
      intro i hi hi'
      have hzero : a i = 0 := by
        by_contra hh
        obtain ⟨j,rfl⟩ := (ha _).mp hh
        exact hi' (Finset.mem_image.mpr ⟨j,Finset.mem_range.mpr
          (hn.lt_iff_lt.mp (Finset.mem_range.mp hi)),rfl⟩)
      simp [v,hzero]
    rw [Finset.sum_image hn.injective.injOn] at hsum
    exact hsum
  let L := fun j => a (n j) * (∑ s ∈ S, u s * h (n k+s-n j))
  let B := a (n k) * (∑ s ∈ S, u s * h s)
  have hB : B ≠ 0 := mul_ne_zero ((ha _).mpr ⟨k,rfl⟩) hu
  have he : ∑ j ∈ range k, L j = -B := by
    simp only [L,B,Finset.mul_sum]
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun s hs => ?_
    simp_rw [show ∀ j, a (n j) * (u s * h (n k+s-n j)) = u s * (a (n j) * h (n k+s-n j)) from fun _ => mul_left_comm _ _ _]
    rw [← Finset.mul_sum,row s hs]
    ring
  have ht : ∑ j ∈ range k, (L j / B).re = -1 := by
    rw [← Complex.re_sum, ← Finset.sum_div, he, neg_div, div_self hB]
    simp
  by_contra! hbad
  have hlt : (∑ _j ∈ range k, (-1 : ℝ) / k) < ∑ j ∈ range k, (L j / B).re :=
    Finset.sum_lt_sum_of_nonempty ⟨0,Finset.mem_range.mpr hk⟩
      (fun j hj => hbad j (Finset.mem_range.mp hj))
  rw [ht,Finset.sum_const,Finset.card_range,nsmul_eq_mul,
    mul_comm (k : ℝ), div_mul_cancel₀ _ (show (k : ℝ) ≠ 0 by positivity)] at hlt
  exact lt_irrefl _ hlt

/-- A nonpolynomial entire series cannot satisfy even an eventual fixed forward recurrence. -/
theorem no_forward {h : ℕ → ℂ} (hh : EntireSeq h) (hi : {s | h s ≠ 0}.Infinite)
    (D r : ℕ) (c : Fin r → ℂ) :
    ¬ ∀ s > D, h s = ∑ i : Fin r, c i * h (s + (i.val + 1)) := by
  intro hr
  let R : ℝ := (∑ i, ‖c i‖) + 1
  have hR : 1 ≤ R := by
    unfold R
    exact le_add_of_nonneg_left (Finset.sum_nonneg (fun _ _ => norm_nonneg _))
  have hp : 0 < R := lt_of_lt_of_le zero_lt_one hR
  let v := fun j => ‖h j‖ * R ^ j
  obtain ⟨j,hj,hjD⟩ := hi.exists_gt D
  have vj : 0 < v j := mul_pos (norm_pos_iff.mpr hj) (pow_pos hp _)
  have ht : Tendsto v atTop (nhds 0) := by
    simpa [v,norm_mul,norm_pow,Complex.norm_real,abs_of_pos hp,Real.norm_eq_abs] using
      (hh (R : ℂ)).tendsto_atTop_zero.norm
  obtain ⟨N,hN⟩ := eventually_atTop.1 (ht.eventually (gt_mem_nhds vj))
  have hjN : j < N := lt_of_not_ge fun hle => (lt_irrefl _) (hN j hle)
  obtain ⟨s,hs,hmax⟩ := Finset.exists_max_image (Finset.Ico (D+1) N) v
    ⟨j, Finset.mem_Ico.mpr ⟨hjD,hjN⟩⟩
  have hDs : D < s := (Finset.mem_Ico.mp hs).1
  have hv := hmax j (Finset.mem_Ico.mpr ⟨hjD,hjN⟩)
  have hvs : 0 < v s := vj.trans_le hv
  have hdec : ∀ i : Fin r, ‖h (s+(i.val+1))‖ * R ≤ ‖h s‖ := by
    intro i
    have hle : v (s+(i.val+1)) ≤ v s := by
      by_cases hlt : s+(i.val+1) < N
      · exact hmax _ (Finset.mem_Ico.mpr ⟨by omega,hlt⟩)
      exact (hN _ (le_of_not_gt hlt)).le.trans hv
    apply le_of_mul_le_mul_right _ (pow_pos hp s)
    rw [mul_assoc,← pow_succ']
    exact (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hR (show s+1 ≤ s+(i.val+1) by omega)) (norm_nonneg _)).trans hle
  have hspos : 0 < ‖h s‖ := pos_of_mul_pos_left hvs (pow_nonneg hp.le _)
  have hcon : ‖h s‖ * R ≤ (∑ i, ‖c i‖) * ‖h s‖ := by
    calc
      _ ≤ (∑ i, ‖c i * h (s+(i.val+1))‖) * R := by
        apply mul_le_mul_of_nonneg_right _ hp.le
        exact (congrArg norm (hr s hDs)).le.trans (norm_sum_le _ _)
      _ ≤ _ := by
        rw [Finset.sum_mul, Finset.sum_mul]
        apply Finset.sum_le_sum
        intro i _
        rw [norm_mul,mul_assoc]
        exact mul_le_mul_of_nonneg_left (hdec i) (norm_nonneg _)
  unfold R at hcon
  nlinarith

open Submodule LinearMap in
theorem kill_near {h : ℕ → ℂ} (hh : EntireSeq h) (hi : {s | h s ≠ 0}.Infinite)
    (D r : ℕ) :
    ∃ (S : Finset ℕ) (u : ℕ → ℂ), (∀ s ∈ S, D < s) ∧
      (∑ s ∈ S, u s * h s) ≠ 0 ∧
      ∀ d : ℕ, 0 < d → d ≤ r → (∑ s ∈ S, u s * h (s+d)) = 0 := by
  classical
  let L := fun d : ℕ => Finsupp.linearCombination ℂ
    (fun s : ℕ => if D < s then h (s+d) else 0)
  let A := fun i : Fin r => L (i.val+1)
  have hsep : ¬ (⨅ i, LinearMap.ker (A i)) ≤ LinearMap.ker (L 0) := by
    intro hle
    obtain ⟨c,hc⟩ := (mem_span_range_iff_exists_fun ℂ).mp (mem_span_of_iInf_ker_le_ker hle)
    apply no_forward hh hi D r c
    intro s hs
    have he := LinearMap.congr_fun hc (Finsupp.single s 1)
    simpa [A,L,LinearMap.sum_apply,hs] using he.symm
  obtain ⟨u,hu,hne⟩ := Set.not_subset.mp (show ¬ (↑(⨅ i, LinearMap.ker (A i)) : Set (ℕ →₀ ℂ)) ⊆
    ↑(LinearMap.ker (L 0)) from hsep)
  have he : ∀ d, L d u = ∑ s ∈ u.support.filter (fun s => D < s), u s * h (s+d) := by
    intro d
    simp [L,Finsupp.linearCombination_apply,Finsupp.sum,Finset.sum_filter,mul_ite]
  refine ⟨u.support.filter (fun s => D < s),u,fun s hs => (Finset.mem_filter.mp hs).2,?_,?_⟩
  · have h0 : L 0 u ≠ 0 := fun e => hne (LinearMap.mem_ker.mpr e)
    simpa only [he,Nat.add_zero] using h0
  intro d hd hdr
  rw [← he]
  let i : Fin r := ⟨d-1,by omega⟩
  have hle : (⨅ j, LinearMap.ker (A j)) ≤ LinearMap.ker (A i) :=
    iInf_le (fun j => LinearMap.ker (A j)) i
  have hz : L ((d-1)+1) u = 0 := LinearMap.mem_ker.mp (show u ∈ LinearMap.ker (A i) from hle hu)
  rwa [Nat.sub_add_cancel hd] at hz

/-- A fixed filter deletes a prescribed neighbourhood simultaneously at all long gaps. -/
theorem distant_opposition {n : ℕ → ℕ} (hn : Gaps n) {a h : ℕ → ℂ} {P : ℂ[X]}
    (ha : ∀ j, a j ≠ 0 ↔ j ∈ Set.range n) (hP : P ≠ 0)
    (hh : EntireSeq h) (hr : Relation517 a P h) (r : ℕ) :
    ∃ (W : ℕ) (S : Finset ℕ) (u : ℕ → ℂ),
      (∀ s ∈ S, P.natDegree < s ∧ s ≤ W) ∧
      (∑ s ∈ S, u s * h s) ≠ 0 ∧
      (∀ d : ℕ, 0 < d → d ≤ r → (∑ s ∈ S, u s * h (s+d)) = 0) ∧
      ∀ k : ℕ, 0 < k → W < n (k+1) - n k →
      ∃ j < k, r < n k - n j ∧
        ((a (n j) * (∑ s ∈ S, u s * h (n k+s-n j))) /
          (a (n k) * (∑ s ∈ S, u s * h s))).re ≤ -1 / (k : ℝ) := by
  obtain ⟨S,u,hS,hu,hzero⟩ := kill_near hh (infinite_symbol hn ha hP hr) P.natDegree r
  obtain ⟨W,hW⟩ := S.finite_toSet.bddAbove
  refine ⟨W,S,u,fun s hs => ⟨hS s hs,hW hs⟩,hu,hzero,?_⟩
  intro k hk hg
  obtain ⟨j,hj,he⟩ := gap_dual hn.1 ha hr hk S u
    (fun s hs => ⟨hS s hs,lt_of_le_of_lt (hW hs) hg⟩) hu
  refine ⟨j,hj,?_,he⟩
  by_contra! hnear
  have hlt := hn.1 hj
  have hz : (∑ s ∈ S, u s * h (n k+s-n j)) = 0 := by
    simp_rw [show ∀ s, n k+s-n j = s+(n k-n j) from fun s => by omega]
    exact hzero _ (by omega) hnear
  rw [hz,mul_zero,zero_div,Complex.zero_re] at he
  exact (not_lt_of_ge he) (div_neg_of_neg_of_pos (by norm_num) (by positivity))

/-! ## Reflecting two arbitrary cuts -/

/-- The coefficient read from a prefix, normalized by its final coefficient. -/
noncomputable def prefixProbe (a h : ℕ → ℂ) (P : ℂ[X]) (N d : ℕ) : ℂ :=
  (∑ i ∈ range (N+1), a i * h (N + (P.natDegree+d) - i)) /
    (a N * P.leadingCoeff)

theorem probe_profile {n : ℕ → ℕ} (hn : StrictMono n) {a h : ℕ → ℂ} {P : ℂ[X]}
    (ha : ∀ j, a j ≠ 0 ↔ j ∈ Set.range n) (hP : P ≠ 0)
    (hr : Relation517 a P h) {k d : ℕ}
    (hg : P.natDegree + d < n (k+1)-n k) :
    prefixProbe a h P (n k) d = if d = 0 then (n k : ℂ) else 0 := by
  have he := gap_row hn ha hr (Nat.le_add_right P.natDegree d) hg
  have hne : a (n k) ≠ 0 := (ha _).mpr ⟨k,rfl⟩
  have hl := Polynomial.leadingCoeff_ne_zero.mpr hP
  rw [prefixProbe,Finset.sum_range_succ,he,Nat.add_sub_cancel_left,
    div_eq_iff (mul_ne_zero hne hl)]
  split
  · rename_i hd
    subst d
    rw [Nat.add_zero,show P.coeff P.natDegree = P.leadingCoeff from rfl]
    ring
  · rename_i hd
    rw [coeff_eq_zero_of_natDegree_lt (show P.natDegree < P.natDegree+d by omega)]
    ring

/-- Read the first prefix on the positive backward distances in the second. -/
noncomputable def response (a h : ℕ → ℂ) (P : ℂ[X]) (M N : ℕ) : ℂ :=
  ∑ j ∈ range N, a j / a N * prefixProbe a h P M (N-j)

theorem reflect_prefix (a h : ℕ → ℂ) (P : ℂ[X]) (M N : ℕ)
    (hM : a M ≠ 0) (hN : a N ≠ 0) :
    response a h P M N + prefixProbe a h P M 0 =
      response a h P N M + prefixProbe a h P N 0 := by
  have full : ∀ X Y : ℕ, a Y ≠ 0 → response a h P X Y + prefixProbe a h P X 0 =
      ∑ j ∈ range (Y+1), ∑ i ∈ range (X+1),
        a j / a Y * (a i * h (X + (P.natDegree + (Y-j)) - i) / (a X * P.leadingCoeff)) := by
    intro X Y hy
    have he : response a h P X Y + prefixProbe a h P X 0 =
        ∑ j ∈ range (Y+1), a j / a Y * prefixProbe a h P X (Y-j) := by
      rw [Finset.sum_range_succ,div_self hy,one_mul,Nat.sub_self]
      rfl
    rw [he]
    simp only [prefixProbe,Finset.sum_div,Finset.mul_sum]
  rw [full M N hN, full N M hM, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
  have h₁ := Finset.mem_range.mp hi
  have h₂ := Finset.mem_range.mp hj
  rw [show M + (P.natDegree + (N-j)) - i = N + (P.natDegree + (M-i)) - j by omega]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

/-- No relative-size assumption on the two gaps, and no analytic growth premise. -/
theorem two_gap_identity {n : ℕ → ℕ} (hn : StrictMono n) {a h : ℕ → ℂ} {P : ℂ[X]}
    (ha : ∀ j, a j ≠ 0 ↔ j ∈ Set.range n) (hP : P ≠ 0)
    (hr : Relation517 a P h) {l k : ℕ}
    (hl : P.natDegree < n (l+1)-n l) (hk : P.natDegree < n (k+1)-n k) :
    response a h P (n l) (n k) - response a h P (n k) (n l) =
      (n k : ℂ) - (n l : ℂ) := by
  have he := reflect_prefix a h P (n l) (n k) ((ha _).mpr ⟨l,rfl⟩) ((ha _).mpr ⟨k,rfl⟩)
  rw [probe_profile hn ha hP hr (k := l) (d := 0) hl,
    probe_profile hn ha hP hr (k := k) (d := 0) hk] at he
  simp only [↓reduceIte] at he
  linear_combination he

/-- Only distances reaching the opposite gap, minus the polynomial degree, contribute. -/
theorem response_tail {n : ℕ → ℕ} (hn : StrictMono n) {a h : ℕ → ℂ} {P : ℂ[X]}
    (ha : ∀ j, a j ≠ 0 ↔ j ∈ Set.range n) (hP : P ≠ 0)
    (hr : Relation517 a P h) (l : ℕ) (N : ℕ) :
    response a h P (n l) N =
      ∑ j ∈ (range N).filter (fun j => n (l+1)-n l ≤ P.natDegree+(N-j)),
        a j / a N * prefixProbe a h P (n l) (N-j) := by
  symm
  refine Finset.sum_subset (Finset.filter_subset _ _) ?_
  intro j hj ho
  have hlt := Finset.mem_range.mp hj
  have hg : P.natDegree+(N-j) < n (l+1)-n l :=
    lt_of_not_ge fun he => ho (Finset.mem_filter.mpr ⟨hj,he⟩)
  rw [probe_profile hn ha hP hr hg,ite_eq_right (show N-j ≠ 0 by omega),mul_zero]

theorem one_sided_exact {n : ℕ → ℕ} (hn : StrictMono n) {a h : ℕ → ℂ} {P : ℂ[X]}
    (ha : ∀ j, a j ≠ 0 ↔ j ∈ Set.range n) (hP : P ≠ 0)
    (hr : Relation517 a P h) {l k : ℕ}
    (hl : P.natDegree < n (l+1)-n l) (hk : P.natDegree + n l < n (k+1)-n k) :
    response a h P (n l) (n k) = (n k : ℂ) - (n l : ℂ) := by
  have he := two_gap_identity hn ha hP hr hl (show P.natDegree < n (k+1)-n k by omega)
  have hz : response a h P (n k) (n l) = 0 := by
    rw [response_tail hn ha hP hr]
    apply Finset.sum_eq_zero
    intro j hj
    have := (Finset.mem_filter.mp hj).2
    omega
  rwa [hz,sub_zero] at he

private theorem response_lt {n : ℕ → ℕ} (hn : StrictMono n) {a h : ℕ → ℂ} {P : ℂ[X]}
    (ha : ∀ j, a j ≠ 0 ↔ j ∈ Set.range n) (hr : Relation517 a P h) (hP : P ≠ 0)
    {l k : ℕ} (hk : 0 < k) (B : ℝ) (hB : 0 < B)
    (hne : ¬ ∃ i < k, n (l+1)-n l ≤ P.natDegree + (n k-n i) ∧
      B ≤ (a (n i) / a (n k) * prefixProbe a h P (n l) (n k-n i)).re) :
    (response a h P (n l) (n k)).re < k * B := by
  let v := fun j => a j / a (n k) * prefixProbe a h P (n l) (n k-j)
  have hsub : (range k).image n ⊆ range (n k) := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
    exact Finset.mem_range.mpr (hn (Finset.mem_range.mp hj))
  have hsum : ∑ i ∈ (range k).image n, v i = ∑ i ∈ range (n k), v i := by
    refine Finset.sum_subset hsub ?_
    intro i hi hi'
    have hzero : a i = 0 := by
      by_contra hh
      obtain ⟨j,rfl⟩ := (ha _).mp hh
      exact hi' (Finset.mem_image.mpr ⟨j,Finset.mem_range.mpr
        (hn.lt_iff_lt.mp (Finset.mem_range.mp hi)),rfl⟩)
    simp [v,hzero]
  rw [Finset.sum_image hn.injective.injOn] at hsum
  change (∑ i ∈ range (n k), v i).re < _
  rw [← hsum,Complex.re_sum]
  have hlt : (∑ i ∈ range k, (v (n i)).re) < ∑ _i ∈ range k, B := by
    apply Finset.sum_lt_sum_of_nonempty ⟨0,Finset.mem_range.mpr hk⟩
    intro i hi
    have hik := Finset.mem_range.mp hi
    by_cases hfar : n (l+1)-n l ≤ P.natDegree+(n k-n i)
    · exact lt_of_not_ge fun he => hne ⟨i,hik,hfar,he⟩
    have hpos := hn hik
    unfold v
    rw [probe_profile hn ha hP hr (lt_of_not_ge hfar),
      ite_eq_right (show n k-n i ≠ 0 by omega),mul_zero,Complex.zero_re]
    exact hB
  simpa only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] using hlt

/-- The factor grows like n_k / k. The cutoff depends only on the earlier
support endpoint and the degree. No upper bound on the multiplier is needed. -/
theorem explicit_escape {n : ℕ → ℕ} (hn : StrictMono n) {a h : ℕ → ℂ} {P : ℂ[X]}
    (ha : ∀ j, a j ≠ 0 ↔ j ∈ Set.range n) (hP : P ≠ 0)
    (hr : Relation517 a P h) {l k : ℕ} (hlk : l < k)
    (hl : P.natDegree < n (l+1)-n l) (hk : P.natDegree + n l < n (k+1)-n k) :
    ∃ i < k, n (l+1)-n l ≤ P.natDegree + (n k-n i) ∧
      ((n k : ℝ) - n l) / k ≤
        (a (n i) / a (n k) * prefixProbe a h P (n l) (n k-n i)).re := by
  have hpos : 0 < k := by omega
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hpos
  have hlt : (n l : ℝ) < n k := by exact_mod_cast hn hlk
  by_contra hbad
  have h := response_lt hn ha hr hP (l := l) hpos _ (div_pos (sub_pos.mpr hlt) hk') hbad
  rw [one_sided_exact hn ha hP hr hl hk,Complex.sub_re,Complex.natCast_re,Complex.natCast_re,
    mul_comm (k : ℝ),div_mul_cancel₀ _ hk'.ne'] at h
  exact lt_irrefl _ h

/-- For one fixed earlier prefix, the required signed response diverges
along all sufficiently wide later gaps, which occur cofinally. -/
theorem unbounded_escape {n : ℕ → ℕ} (hn : Gaps n) {a h : ℕ → ℂ} {P : ℂ[X]}
    (ha : ∀ j, a j ≠ 0 ↔ j ∈ Set.range n) (hP : P ≠ 0)
    (hr : Relation517 a P h) (r : ℕ) :
    ∃ l, P.natDegree + r < n (l+1)-n l ∧
      ∀ B : ℝ, ∃ᶠ k in atTop, P.natDegree + n l < n (k+1)-n k ∧
        ∃ i < k, r < n k-n i ∧
          B < (a (n i) / a (n k) * prefixProbe a h P (n l) (n k-n i)).re := by
  obtain ⟨l,hl⟩ := (gaps_unbounded_of_hasFabryGaps hn.1 hn.2 (P.natDegree+r)).exists
  refine ⟨l,hl,?_⟩
  intro B
  have hg := gaps_unbounded_of_hasFabryGaps hn.1 hn.2 (P.natDegree+n l)
  refine (hg.and_eventually ((eventually_gt_atTop l).and
    (hn.2.eventually_gt_atTop (B + (n l : ℝ))))).mono ?_
  rintro k ⟨hk,hlk,hb⟩
  obtain ⟨i,hi,hfar,he⟩ := explicit_escape hn.1 ha hP hr hlk (by omega) hk
  refine ⟨hk,i,hi,by omega,lt_of_lt_of_le ?_ he⟩
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hk0 : (0 : ℝ) < k := by linarith
  change B + (n l : ℝ) < (n k : ℝ) / k at hb
  rw [lt_div_iff₀ hk0] at hb ⊢
  nlinarith [Nat.cast_nonneg (α := ℝ) (n l)]

/-- Entireness and infinite support alone give no uniform shift cutoff even
for distance one. This test does not assert a Fabry relation for the edited series. -/
theorem delay_one {h : ℕ → ℂ} (hh : EntireSeq h) (hi : {s | h s ≠ 0}.Infinite)
    (W : ℕ) : ∃ b : ℕ → ℂ, EntireSeq b ∧ {s | b s ≠ 0}.Infinite ∧
      (∀ s ≤ W+1, b s = 1) ∧
      ∀ (S : Finset ℕ) (u : ℕ → ℂ), (∀ s ∈ S, s ≤ W) →
        (∑ s ∈ S, u s * b (s+1)) = 0 → (∑ s ∈ S, u s * b s) = 0 := by
  let b := fun s => if s ≤ W+1 then (1 : ℂ) else h s
  have hb : ∀ s ≤ W+1, b s = 1 := fun _ hs => ite_eq_left hs
  refine ⟨b,?_,?_,hb,?_⟩
  · intro z
    let t := fun j => b j * z ^ j - h j * z ^ j
    have ht : HasSum t (∑ j ∈ range (W+2), t j) := by
      apply hasSum_sum_of_ne_finset_zero
      intro j hj
      have hlt : ¬ j ≤ W+1 := fun he => hj (Finset.mem_range.mpr (by omega))
      simp [t,b,hlt]
    simpa only [t,sub_add_cancel] using ht.summable.add (hh z)
  · apply hi.mono
    intro i he
    change b i ≠ 0
    by_cases hle : i ≤ W+1
    · rw [hb i hle]
      exact one_ne_zero
    simpa only [b,ite_eq_right hle] using (show h i ≠ 0 from he)
  intro S u hS hz
  rw [← hz]
  exact Finset.sum_congr rfl fun s hs => by
    have := hS s hs
    rw [hb s (by omega),hb (s+1) (by omega)]

/-! ## Simultaneous charging across separated prefix cuts -/

namespace Charge

def nearPart (G M : ℕ) := (Finset.range (M+1)).filter fun i => M-i < G
def farPart (G M : ℕ) := (Finset.range (M+1)).filter fun i => ¬ M-i < G

def Cut (n : ℕ → ℕ) (D G M : ℕ) : Prop :=
  ∃ k, n k = M ∧ D + G ≤ n (k+1) - n k

private theorem near_mem {i G M : ℕ} (hi : i ∈ nearPart G M) :
    i ≤ M ∧ M-i < G :=
  ⟨Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp hi).1),
    (Finset.mem_filter.mp hi).2⟩

private theorem far_mem {i G M : ℕ} (hi : i ∈ farPart G M) :
    i ≤ M ∧ G ≤ M-i :=
  ⟨Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp hi).1),
    le_of_not_gt (Finset.mem_filter.mp hi).2⟩

theorem disjoint_cuts {n : ℕ → ℕ} (hn : StrictMono n) {D G M N : ℕ}
    (hm : Cut n D G M) (hk : Cut n D G N) (hne : M ≠ N) :
    Disjoint (nearPart G M) (nearPart G N) := by
  obtain ⟨l,rfl,hl⟩ := hm
  obtain ⟨k,rfl,hk⟩ := hk
  apply Finset.disjoint_left.mpr
  intro i hi hj
  obtain ⟨hi₁,hi₂⟩ := near_mem hi
  obtain ⟨hj₁,hj₂⟩ := near_mem hj
  rcases lt_trichotomy l k with h|h|h
  · have := hn.monotone (show l+1 ≤ k by omega)
    omega
  · exact hne (congrArg n h)
  · have := hn.monotone (show k+1 ≤ l by omega)
    omega

variable {n : ℕ → ℕ} {a h : ℕ → ℂ} {P : ℂ[X]} {G M N : ℕ}

noncomputable def term (a h : ℕ → ℂ) (D M N i j : ℕ) :=
  a i * a j * h (D + ((M-i)+(N-j)))

noncomputable def strip (a h : ℕ → ℂ) (D G M N : ℕ) :=
  ∑ i ∈ nearPart G M, ∑ j ∈ farPart G N, term a h D M N i j

private theorem short_full (hn : StrictMono n)
    (ha : ∀ j, a j ≠ 0 ↔ j ∈ Set.range n) (hP : P ≠ 0)
    (hr : Relation517 a P h) (hG : 0 < G) (hk : Cut n P.natDegree G N) (M : ℕ) :
    (∑ i ∈ nearPart G M, ∑ j ∈ Finset.range (N+1), term a h P.natDegree M N i j)
      = a M * a N * P.leadingCoeff * (N : ℂ) := by
  obtain ⟨k,rfl,hk⟩ := hk
  have row : ∀ i ∈ nearPart G M, (∑ j ∈ Finset.range (n k+1),
      term a h P.natDegree M (n k) i j) =
      a i * ((if M-i = 0 then (n k : ℂ) else 0) * (a (n k) * P.leadingCoeff)) := by
    intro i hi
    have hd := (near_mem hi).2
    have hv := probe_profile hn ha hP hr (k := k) (d := M-i) (by omega)
    rw [prefixProbe,div_eq_iff (mul_ne_zero ((ha _).mpr ⟨k,rfl⟩)
      (Polynomial.leadingCoeff_ne_zero.mpr hP))] at hv
    rw [← hv, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' := Finset.mem_range.mp hj
    unfold term
    rw [show P.natDegree + ((M-i)+(n k-j)) = n k + (P.natDegree + (M-i)) - j by omega,
      mul_assoc]
  rw [Finset.sum_congr rfl row, Finset.sum_eq_single_of_mem M
    (show M ∈ nearPart G M by simp [nearPart,hG])]
  · simp only [Nat.sub_self,↓reduceIte]
    ring
  intro i hi hne
  have := (near_mem hi).1
  rw [ite_eq_right (show M-i ≠ 0 by omega),zero_mul,mul_zero]

/-- The near-near rectangle disappears exactly before taking norms. -/
theorem strip_identity (hn : StrictMono n)
    (ha : ∀ j, a j ≠ 0 ↔ j ∈ Set.range n) (hP : P ≠ 0)
    (hr : Relation517 a P h) (hG : 0 < G) (hm : Cut n P.natDegree G M)
    (hk : Cut n P.natDegree G N) :
    strip a h P.natDegree G M N - strip a h P.natDegree G N M =
      a M * a N * P.leadingCoeff * ((N : ℂ) - M) := by
  let corner := fun X Y => ∑ i ∈ nearPart G X, ∑ j ∈ nearPart G Y,
    term a h P.natDegree X Y i j
  have splitRow : ∀ X Y, Cut n P.natDegree G Y →
      corner X Y + strip a h P.natDegree G X Y =
        a X * a Y * P.leadingCoeff * (Y : ℂ) := by
    intro X Y hy
    rw [← short_full hn ha hP hr hG hy X]
    unfold corner strip
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact Finset.sum_filter_add_sum_filter_not (Finset.range (Y+1))
      (fun j => Y-j < G) _
  have symm : corner M N = corner N M := by
    unfold corner
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    unfold term
    rw [Nat.add_comm (M-i) (N-j),mul_comm (a i) (a j)]
  linear_combination splitRow M N hk - splitRow N M hm - symm


/-- A cell is recorded by the two endpoints and the two input degrees. -/
abbrev Cell := Σ _ : ℕ × ℕ, ℕ × ℕ

def cells (S : Finset ℕ) (G : ℕ) : Finset Cell :=
  (S ×ˢ S).sigma (fun p => nearPart G p.1 ×ˢ farPart G p.2)

def ticket (x : Cell) : (ℕ × ℕ) × ℕ :=
  (x.2, (x.1.1-x.2.1)+(x.1.2-x.2.2))

theorem unique_charge (hn : StrictMono n) {D : ℕ} {S : Finset ℕ}
    (hc : ∀ M ∈ S, Cut n D G M) : Set.InjOn ticket ↑(cells S G) := by
  rintro ⟨⟨M,N⟩,i,j⟩ hx ⟨⟨U,V⟩,p,q⟩ hy he
  simp only [cells,Finset.mem_coe,Finset.mem_sigma,Finset.mem_product] at hx hy
  simp only [ticket,Prod.mk.injEq] at he
  obtain ⟨⟨rfl,rfl⟩,hd⟩ := he
  have heq : M = U := by
    by_contra hne
    exact Finset.disjoint_left.mp
      (disjoint_cuts hn (hc _ hx.1.1) (hc _ hy.1.1) hne) hx.2.1 hy.2.1
  subst U
  have h₁ := (far_mem hx.2.2).1
  have h₂ := (far_mem hy.2.2).1
  have hev : N = V := by omega
  subst V
  rfl

noncomputable def weight (a : ℕ → ℂ) (R : ℝ) (i : ℕ) := ‖a i‖ * R^i

noncomputable def price (a h : ℕ → ℂ) (D : ℕ) (R : ℝ) (t : (ℕ × ℕ) × ℕ) :=
  weight a R t.1.1 * weight a R t.1.2 * (‖h (D+t.2)‖ * R^t.2)

private theorem strip_bound (a h : ℕ → ℂ) (D G M N : ℕ) {R : ℝ} (hR : 0 ≤ R) :
    ‖strip a h D G M N‖ * R^(M+N) ≤
      ∑ ij ∈ nearPart G M ×ˢ farPart G N, price a h D R (ticket ⟨(M,N),ij⟩) := by
  rw [Finset.sum_product]
  unfold strip
  refine le_trans (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (pow_nonneg hR _)) ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  refine le_trans (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (pow_nonneg hR _)) ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j hj => ?_
  have hi' := (near_mem hi).1
  have hj' := (far_mem hj).1
  simp only [term,price,ticket,weight,norm_mul]
  rw [show M+N = i+j+((M-i)+(N-j)) by omega,pow_add,pow_add R i j]
  exact le_of_eq (by ring)

theorem all_strips (hn : StrictMono n) {D L : ℕ} {S : Finset ℕ}
    (hc : ∀ M ∈ S, Cut n D G M) (hl : ∀ M ∈ S, M ≤ L)
    (a h : ℕ → ℂ) {R : ℝ} (hR : 0 ≤ R) :
    (∑ M ∈ S, ∑ N ∈ S, ‖strip a h D G M N‖ * R^(M+N)) ≤
      (∑ i ∈ Finset.range (L+1), weight a R i)^2 *
      ∑ d ∈ Finset.Icc G (2*L), ‖h (D+d)‖ * R^d := by
  let U := Finset.range (L+1)
  let T := (U ×ˢ U) ×ˢ Finset.Icc G (2*L)
  have hsub : (cells S G).image ticket ⊆ T := by
    intro x hx
    obtain ⟨⟨⟨M,N⟩,i,j⟩,he,rfl⟩ := Finset.mem_image.mp hx
    simp only [cells,Finset.mem_sigma,Finset.mem_product] at he
    obtain ⟨hi,_⟩ := near_mem he.2.1
    obtain ⟨hj,hgj⟩ := far_mem he.2.2
    have hm := hl M he.1.1
    have hk := hl N he.1.2
    simp only [T,U,ticket,Finset.mem_product,Finset.mem_range,Finset.mem_Icc]
    omega
  have htotal : ∑ t ∈ T, price a h D R t =
      (∑ i ∈ U, weight a R i)^2 * ∑ d ∈ Finset.Icc G (2*L), ‖h (D+d)‖ * R^d := by
    unfold T
    rw [Finset.sum_product]
    simp only [price,← Finset.mul_sum,← Finset.sum_mul]
    rw [Finset.sum_product]
    simp only [← Finset.mul_sum,← Finset.sum_mul,sq]
  refine le_trans (b := ∑ x ∈ cells S G, price a h D R (ticket x)) ?_ ?_
  · unfold cells
    rw [Finset.sum_sigma, Finset.sum_product]
    exact Finset.sum_le_sum fun M _ => Finset.sum_le_sum fun N _ =>
      strip_bound a h D G M N hR
  · rw [← htotal]
    exact Finset.sum_le_sum_of_injOn ticket (unique_charge hn hc) hsub
      (fun _ _ => le_rfl) (fun t _ _ => by unfold price weight; positivity)


/-- Simultaneous inequality with no coefficient ratios and no cut-count factor. -/
theorem simultaneous (hn : StrictMono n)
    (ha : ∀ j, a j ≠ 0 ↔ j ∈ Set.range n) (hP : P ≠ 0)
    (hr : Relation517 a P h) (hG : 0 < G) {S : Finset ℕ} {L : ℕ}
    (hc : ∀ M ∈ S, Cut n P.natDegree G M) (hl : ∀ M ∈ S, M ≤ L)
    {R : ℝ} (hR : 0 ≤ R) :
    (∑ M ∈ S, ∑ N ∈ S,
      weight a R M * weight a R N * ‖P.leadingCoeff‖ * |(N : ℝ) - M|) ≤
      2 * ((∑ i ∈ Finset.range (L+1), weight a R i)^2 *
        ∑ d ∈ Finset.Icc G (2*L), ‖h (P.natDegree+d)‖ * R^d) := by
  let b := fun M N => ‖strip a h P.natDegree G M N‖ * R^(M+N)
  have hpair : ∀ M ∈ S, ∀ N ∈ S,
      weight a R M * weight a R N * ‖P.leadingCoeff‖ * |(N : ℝ) - M| ≤
      b M N + b N M := by
    intro M hm N hk
    have ht := norm_sub_le (strip a h P.natDegree G M N) (strip a h P.natDegree G N M)
    rw [strip_identity hn ha hP hr hG (hc M hm) (hc N hk),norm_mul,norm_mul,norm_mul,
      show (N : ℂ) - M = ((N : ℝ) - M : ℝ) by simp,
      Complex.norm_real, Real.norm_eq_abs] at ht
    unfold b weight
    rw [Nat.add_comm N M,← add_mul]
    convert mul_le_mul_of_nonneg_right ht (pow_nonneg hR (M+N)) using 1
    rw [pow_add]
    ring
  have hsum := Finset.sum_le_sum (s := S) fun M hm =>
    Finset.sum_le_sum (s := S) fun N hk => hpair M hm N hk
  simp only [Finset.sum_add_distrib] at hsum
  have hsym : (∑ M ∈ S, ∑ N ∈ S, b N M) = ∑ M ∈ S, ∑ N ∈ S, b M N := Finset.sum_comm
  rw [hsym,← two_mul] at hsum
  exact hsum.trans (mul_le_mul_of_nonneg_left (all_strips hn hc hl a h hR) (by norm_num))


/-- An entire comparison sequence that pays the unsigned estimate using only
the constant coefficient. It does not solve the exact recurrence. -/
noncomputable def comparison (a : ℕ → ℂ) (i : ℕ) := a i * i

theorem comparison_entire (ha : EntireSeq a) : EntireSeq (comparison a) := by
  let F := fun z : ℂ => ∑' i, a i * z ^ i
  have hf : ∀ z, HasSum (fun i => a i * z ^ i) (F z) := fun z => (ha z).hasSum
  exact fun z => (euler_step hf z).summable

theorem comparison_fails (h0 : a 0 = 1) {m : ℕ} (hm : 0 < m) (hne : a m ≠ 0)
    (hmin : ∀ j, 0 < j → j < m → a j = 0) :
    ¬ Relation517 a 1 (comparison a) := by
  intro hr
  have he := hr (2*m)
  unfold Conv at he
  have hl : (∑ i ∈ Finset.range (2*m+1), a i * (i : ℂ) * (1 : ℂ[X]).coeff (2*m-i)) =
      comparison a (2*m) := by
    rw [Finset.sum_eq_single_of_mem (2*m) (Finset.mem_range.mpr (by omega))]
    · simp [comparison]
    intro i hi hne'
    have := Finset.mem_range.mp hi
    rw [coeff_eq_zero_of_natDegree_lt (show (1 : ℂ[X]).natDegree < 2*m-i by
      rw [natDegree_one]; omega),mul_zero]
  let v := fun i => a i * comparison a (2*m-i)
  have hs : (∑ i ∈ ({0,m} : Finset ℕ), v i) = ∑ i ∈ Finset.range (2*m+1), v i := by
    apply Finset.sum_subset
    · intro i hi
      simp only [Finset.mem_insert,Finset.mem_singleton] at hi
      exact Finset.mem_range.mpr (by omega)
    intro i hi hi'
    simp only [Finset.mem_insert,Finset.mem_singleton] at hi'
    have := Finset.mem_range.mp hi
    unfold v comparison
    by_cases hlt : i < m
    · rw [hmin i (by omega) hlt,zero_mul]
    by_cases heq : i = 2*m
    · simp [heq]
    rw [hmin (2*m-i) (by omega) (by omega),zero_mul,mul_zero]
  rw [hl] at he
  have ht := he.trans hs.symm
  rw [Finset.sum_pair (show 0 ≠ m by omega)] at ht
  unfold v at ht
  rw [h0,one_mul,Nat.sub_zero,show 2*m-m = m by omega] at ht
  have hz : a m * comparison a m = 0 := by linear_combination -ht
  exact mul_ne_zero hne (mul_ne_zero hne (by exact_mod_cast hm.ne')) hz


/-- The unsigned bound alone is compatible with every normalized input series.
It does not even require a growth assumption. -/
theorem comparison_pays (hn : StrictMono n) (h0 : a 0 = 1)
    {S : Finset ℕ} {L : ℕ}
    (hc : ∀ M ∈ S, Cut n (1 : ℂ[X]).natDegree G M) (hl : ∀ M ∈ S, M ≤ L)
    {R : ℝ} (hR : 0 ≤ R) :
    (∑ M ∈ S, ∑ N ∈ S,
      weight a R M * weight a R N * ‖(1 : ℂ[X]).leadingCoeff‖ * |(N : ℝ) - M|) ≤
      2 * ((∑ i ∈ Finset.range (L+1), weight a R i)^2 *
        ∑ d ∈ Finset.Icc G (2*L), ‖comparison a ((1 : ℂ[X]).natDegree+d)‖ * R^d) := by
  let U := Finset.range (L+1)
  let w := weight a R
  let v := fun j => if G ≤ j then w j * (j : ℝ) else 0
  have hw : ∀ j, 0 ≤ w j := by intro j; unfold w weight; positivity
  have hv : ∀ j, 0 ≤ v j := by
    intro j
    unfold v
    split
    · exact mul_nonneg (hw _) (Nat.cast_nonneg _)
    · exact le_rfl
  have hpair : ∀ M ∈ S, ∀ N ∈ S,
      w M * w N * ‖(1 : ℂ[X]).leadingCoeff‖ * |(N : ℝ) - M| ≤ w M * v N + v M * w N := by
    intro M hm N hk
    have hd : |(N : ℝ) - M| ≤ (if G ≤ N then (N : ℝ) else 0) +
        (if G ≤ M then (M : ℝ) else 0) := by
      by_cases he : M = N
      · subst N
        simp only [sub_self,abs_zero]
        split <;> positivity
      have hsep : G ≤ M ∨ G ≤ N := by
        by_contra! hbad
        exact Finset.disjoint_left.mp (disjoint_cuts hn (hc _ hm) (hc _ hk) he)
          (show 0 ∈ nearPart G M by simp [nearPart,hbad.1])
          (show 0 ∈ nearPart G N by simp [nearPart,hbad.2])
      have hM : (0 : ℝ) ≤ M := Nat.cast_nonneg _
      have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg _
      rw [abs_le]
      split_ifs with h₁ h₂ h₃
      · constructor <;> linarith
      · have hlt : (M : ℝ) < N := by exact_mod_cast (show M < N by omega)
        constructor <;> linarith
      · have hlt : (N : ℝ) < M := by exact_mod_cast (show N < M by omega)
        constructor <;> linarith
      · omega
    rw [leadingCoeff_one,norm_one,mul_one]
    refine (mul_le_mul_of_nonneg_left hd (mul_nonneg (hw M) (hw N))).trans_eq ?_
    unfold v
    split_ifs <;> ring
  have hss : S ⊆ U := fun i hi => Finset.mem_range.mpr (Nat.lt_succ_of_le (hl i hi))
  have hsumw : (∑ i ∈ S, w i) ≤ (∑ i ∈ U, w i)^2 := by
    have h1 : 1 ≤ ∑ i ∈ U, w i := by
      have hz : w 0 = 1 := by simp [w,weight,h0]
      exact hz.symm.le.trans (Finset.single_le_sum (f := w) (fun i _ => hw i)
        (show 0 ∈ U by simp [U]))
    exact (Finset.sum_le_sum_of_subset_of_nonneg hss (fun i _ _ => hw i)).trans (by nlinarith)
  have hsumv : (∑ j ∈ S, v j) ≤
      ∑ d ∈ Finset.Icc G (2*L), ‖comparison a ((1 : ℂ[X]).natDegree+d)‖ * R^d := by
    unfold v
    rw [← Finset.sum_filter]
    have ht : S.filter (fun j => G ≤ j) ⊆ Finset.Icc G (2*L) := by
      intro i hi
      obtain ⟨hi,hg⟩ := Finset.mem_filter.mp hi
      have := hl i hi
      exact Finset.mem_Icc.mpr ⟨hg,by omega⟩
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ht
      (fun i _ _ => mul_nonneg (hw i) (Nat.cast_nonneg i))) ?_
    refine Finset.sum_le_sum fun i _ => le_of_eq ?_
    simp only [w,weight,comparison,natDegree_one,Nat.zero_add,norm_mul,Complex.norm_natCast]
    ring
  have he := Finset.sum_le_sum (s := S) fun M hm =>
    Finset.sum_le_sum (s := S) fun N hk => hpair M hm N hk
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul] at he
  rw [mul_comm (∑ i ∈ S, v i),← two_mul] at he
  exact he.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul hsumw hsumv (Finset.sum_nonneg fun i _ => hv i) (sq_nonneg _)) (by norm_num))


/-! A dual test combines the signed rows at the same multiplier degree
before taking norms. All test data are independent of the unknown h. -/

noncomputable def rowCoeff (a : ℕ → ℂ) (G M N d : ℕ) :=
  strip a (fun x => if x = d then 1 else 0) 0 G M N

private theorem decompose (a h : ℕ → ℂ) (D G M N L : ℕ) (hm : M ≤ L) (hk : N ≤ L) :
    strip a h D G M N =
      ∑ d ∈ Finset.Icc G (2*L), rowCoeff a G M N d * h (D+d) := by
  unfold rowCoeff strip
  simp only [Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j hj => ?_
  have h₁ := (near_mem hi).1
  obtain ⟨h₂,h₃⟩ := far_mem hj
  have hd : (M-i)+(N-j) ∈ Finset.Icc G (2*L) := Finset.mem_Icc.mpr (by omega)
  rw [Finset.sum_eq_single_of_mem _ hd]
  · simp [term]
  intro d _ hne
  simp [term,Ne.symm hne]

noncomputable def signal (a : ℕ → ℂ) (S : Finset (ℕ × ℕ)) (c : ℕ × ℕ → ℂ) :=
  ∑ p ∈ S, c p * (a p.1 * a p.2 * ((p.2 : ℂ) - p.1))

noncomputable def loadAt (a : ℕ → ℂ) (G : ℕ) (S : Finset (ℕ × ℕ))
    (c : ℕ × ℕ → ℂ) (d : ℕ) :=
  ∑ p ∈ S, c p * (rowCoeff a G p.1 p.2 d - rowCoeff a G p.2 p.1 d)

def Allowed (n : ℕ → ℕ) (D G L : ℕ) (S : Finset (ℕ × ℕ)) : Prop :=
  ∀ p ∈ S, Cut n D G p.1 ∧ Cut n D G p.2 ∧ p.1 ≤ L ∧ p.2 ≤ L

theorem signed_identity (hn : StrictMono n)
    (ha : ∀ j, a j ≠ 0 ↔ j ∈ Set.range n) (hP : P ≠ 0)
    (hr : Relation517 a P h) (hG : 0 < G) {L : ℕ} {S : Finset (ℕ × ℕ)}
    (hs : Allowed n P.natDegree G L S) (c : ℕ × ℕ → ℂ) :
    signal a S c * P.leadingCoeff =
      ∑ d ∈ Finset.Icc G (2*L), loadAt a G S c d * h (P.natDegree+d) := by
  unfold signal loadAt
  simp only [Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p hp => ?_
  obtain ⟨hm,hk,hm',hk'⟩ := hs p hp
  have he := strip_identity hn ha hP hr hG hm hk
  rw [decompose a h _ _ _ _ L hm' hk',decompose a h _ _ _ _ L hk' hm'] at he
  simp only [mul_assoc (c p),sub_mul,← Finset.mul_sum,Finset.sum_sub_distrib]
  linear_combination -c p * he

/-- A sufficient condition involving only the input coefficients and support. -/
def SignedTests (n : ℕ → ℕ) (a : ℕ → ℂ) : Prop :=
  ∀ D : ℕ, ∃ R : ℝ, 0 < R ∧ ∀ K : ℕ, ∃ (G L : ℕ) (S : Finset (ℕ × ℕ))
      (c : ℕ × ℕ → ℂ), K < G ∧ Allowed n D G L S ∧ signal a S c = 1 ∧
      (∑ d ∈ Finset.Icc G (2*L), ‖loadAt a G S c d‖ / R^(D+d)) ≤ 1

theorem signed_exclusion (hn : StrictMono n) (ha : ∀ j, a j ≠ 0 ↔ j ∈ Set.range n)
    (ht : SignedTests n a) (hP : P ≠ 0) (hh : EntireSeq h) :
    ¬ Relation517 a P h := by
  intro hr
  obtain ⟨R,hR,hgen⟩ := ht P.natDegree
  have hpos := norm_pos_iff.mpr (Polynomial.leadingCoeff_ne_zero.mpr hP)
  have hdec : Tendsto (fun j => ‖h j‖ * R^j) atTop (nhds 0) := by
    simpa [norm_mul,norm_pow,Complex.norm_real,abs_of_pos hR,Real.norm_eq_abs] using
      (hh (R : ℂ)).tendsto_atTop_zero.norm
  obtain ⟨K,hK⟩ := eventually_atTop.1
    (hdec.eventually (gt_mem_nhds (half_pos hpos)))
  obtain ⟨G,L,S,c,hG,hs,hsig,hcost⟩ := hgen K
  have he := signed_identity hn ha hP hr (by omega : 0 < G) hs c
  rw [hsig,one_mul] at he
  have hab : ‖P.leadingCoeff‖ ≤ ‖P.leadingCoeff‖ / 2 := by
    calc
      _ = ‖∑ d ∈ Finset.Icc G (2*L), loadAt a G S c d * h (P.natDegree+d)‖ :=
        congrArg norm he
      _ ≤ ∑ d ∈ Finset.Icc G (2*L), ‖loadAt a G S c d * h (P.natDegree+d)‖ :=
        norm_sum_le _ _
      _ ≤ (∑ d ∈ Finset.Icc G (2*L), ‖loadAt a G S c d‖ / R^(P.natDegree+d)) *
          (‖P.leadingCoeff‖ / 2) := by
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun d hd => ?_
        have hgd := (Finset.mem_Icc.mp hd).1
        have hv := (hK (P.natDegree+d) (by omega)).le
        rw [norm_mul,div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_assoc]
        exact mul_le_mul_of_nonneg_left hv (norm_nonneg _)
      _ ≤ _ := mul_le_of_le_one_left (half_pos hpos).le hcost
  linarith


theorem infinite_zeros_of_signed_tests {F : ℂ → ℂ} (hn : StrictMono n)
    (ha : ∀ j, a j ≠ 0 ↔ j ∈ Set.range n)
    (hf : ∀ z, HasSum (fun j => a j * z ^ j) (F z))
    (ht : SignedTests n a) : {z | F z = 0}.Infinite := by
  intro hfin
  obtain ⟨P,hP,h,hh,hr⟩ := (finite_zeros_iff_relation hf ((ha _).mpr ⟨0,rfl⟩)).mp hfin
  exact signed_exclusion hn ha ht hP hh hr

/-- A width-dependent comparison. It is only required to pass reflected tests. -/
noncomputable def shifted (a : ℕ → ℂ) (B d : ℕ) := (d : ℂ) * a (B+d) / a B

def Separated (a : ℕ → ℂ) : Prop :=
  ∀ i j, a i ≠ 0 → a j ≠ 0 → i < j → 4*i ≤ j

private theorem unique_cell (hs : Separated a) {B i j K : ℕ}
    (hb : a B ≠ 0) (hm : a M ≠ 0) (hk : a N ≠ 0) (hi : a i ≠ 0)
    (hj : a j ≠ 0) (ht : a K ≠ 0) (bm : B ≤ M) (bn : B ≤ N)
    (hG : 0 < G) (hg : G ≤ 3*B) (h₁ : i ∈ nearPart G M)
    (h₂ : j ∈ farPart G N) (he : K = B+((M-i)+(N-j))) :
    i = M ∧ j = B := by
  obtain ⟨him,hmi⟩ := near_mem h₁
  obtain ⟨hjn,hnj⟩ := far_mem h₂
  have hj4 := hs j N hj hk (by omega)
  have hbk : B < K := by omega
  have him' : i = M := by
    by_contra hne
    have hi4 := hs i M hi hm (by omega)
    have hmb : M = B := by
      by_contra hh
      have := hs B M hb hm (by omega)
      omega
    by_cases hn : N = B
    · have := hs B K hb ht hbk
      omega
    have hn4 := hs B N hb hk (by omega)
    have heq : K = N := by
      rcases lt_trichotomy K N with hl|hl|hl
      · have := hs K N ht hk hl
        omega
      · exact hl
      · have := hs N K hk ht hl
        omega
    have hbj : B < j := by omega
    have := hs B j hb hj hbj
    omega
  refine ⟨him',?_⟩
  rcases lt_trichotomy K N with hl|hl|hl
  · have := hs K N ht hk hl
    omega
  · omega
  · have := hs N K hk ht hl
    omega

theorem shifted_strip (hs : Separated a) {B : ℕ}
    (hb : a B ≠ 0) (hm : a M ≠ 0) (hk : a N ≠ 0)
    (bm : B ≤ M) (bn : B ≤ N) (hG : 0 < G) (hg : G ≤ 3*B) :
    strip a (shifted a B) 0 G M N = a M * a N * ((N : ℂ) - B) := by
  have vanish : ∀ i ∈ nearPart G M, ∀ j ∈ farPart G N,
      ¬ (i = M ∧ j = B) → term a (shifted a B) 0 M N i j = 0 := by
    intro i hi j hj hne
    by_cases h₁ : a i = 0
    · simp [term,h₁]
    by_cases h₂ : a j = 0
    · simp [term,h₂]
    have ht : a (B+((M-i)+(N-j))) = 0 := by
      by_contra hh
      exact hne (unique_cell hs hb hm hk h₁ h₂ hh bm bn hG hg hi hj rfl)
    simp [term,shifted,ht]
  have hmem : M ∈ nearPart G M := by simp [nearPart,hG]
  unfold strip
  rw [Finset.sum_eq_single_of_mem M hmem]
  · by_cases hn : N = B
    · subst N
      rw [sub_self,mul_zero]
      refine Finset.sum_eq_zero fun j hj => vanish M hmem j hj ?_
      have := (far_mem hj).2
      omega
    have := hs B N hb hk (by omega)
    have hmem' : B ∈ farPart G N :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),by omega⟩
    rw [Finset.sum_eq_single_of_mem B hmem']
    · simp only [term,shifted,Nat.sub_self,Nat.zero_add,Nat.add_sub_of_le bn,
        Nat.cast_sub bn]
      field_simp
    intro j hj hne
    exact vanish M hmem j hj (by simp [hne])
  intro i hi hne
  exact Finset.sum_eq_zero fun j hj => vanish i hi j hj (by simp [hne])

/-- Even all signed rows at a common width can have a rapidly decaying
width-dependent solution. The tail assumption is uniform in the base B. -/
theorem fixed_width_obstruction (hn : StrictMono n)
    (hg : ∀ k, n (k+1) = 4 * n k)
    (ha : ∀ j, a j ≠ 0 ↔ j ∈ Set.range n) (hsep : Separated a)
    (htail : ∀ R : ℝ, 0 < R → ∃ K : ℕ, ∀ B d : ℕ, a B ≠ 0 → K < d →
        ‖shifted a B d‖ * R^d ≤ 1/2) : ¬ SignedTests n a := by
  intro ht
  obtain ⟨R,hR,hgen⟩ := ht 0
  obtain ⟨K,hK⟩ := htail R hR
  obtain ⟨G,L,S,c,hG,hs,hsig,hcost⟩ := hgen K
  have hex : ∃ l, G ≤ 3 * n l := ⟨G,by have h : G ≤ n G := hn.id_le G; omega⟩
  let l := Nat.find hex
  let B := n l
  have hb : a B ≠ 0 := (ha _).mpr ⟨l,rfl⟩
  have hgb : G ≤ 3*B := Nat.find_spec hex
  have hc : ∀ X, Cut n 0 G X → a X ≠ 0 ∧ B ≤ X := by
    rintro X ⟨k,rfl,hk⟩
    rw [hg] at hk
    exact ⟨(ha _).mpr ⟨k,rfl⟩,hn.monotone (Nat.find_min' hex (show G ≤ 3*n k by omega))⟩
  have he : signal a S c =
      ∑ d ∈ Finset.Icc G (2*L), loadAt a G S c d * shifted a B d := by
    unfold signal loadAt
    simp only [Finset.sum_mul]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p hp => ?_
    obtain ⟨hm,hk,hm',hk'⟩ := hs p hp
    obtain ⟨h₁,h₂⟩ := hc _ hm
    obtain ⟨h₃,h₄⟩ := hc _ hk
    have e₁ := shifted_strip hsep hb h₁ h₃ h₂ h₄ (by omega : 0 < G) hgb
    have e₂ := shifted_strip hsep hb h₃ h₁ h₄ h₂ (by omega : 0 < G) hgb
    rw [decompose a _ _ _ _ _ L hm' hk'] at e₁
    rw [decompose a _ _ _ _ _ L hk' hm'] at e₂
    simp only [Nat.zero_add] at e₁ e₂
    simp only [mul_assoc (c p),sub_mul,← Finset.mul_sum,Finset.sum_sub_distrib,e₁,e₂]
    ring
  rw [hsig] at he
  simp only [Nat.zero_add] at hcost
  have hab : (1 : ℝ) ≤ 1/2 := by
    calc
      _ = ‖∑ d ∈ Finset.Icc G (2*L), loadAt a G S c d * shifted a B d‖ := by
        rw [← he,norm_one]
      _ ≤ ∑ d ∈ Finset.Icc G (2*L), ‖loadAt a G S c d * shifted a B d‖ :=
        norm_sum_le _ _
      _ ≤ (∑ d ∈ Finset.Icc G (2*L), ‖loadAt a G S c d‖ / R^d) * (1/2) := by
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun d hd => ?_
        have hgd := (Finset.mem_Icc.mp hd).1
        rw [norm_mul,div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_assoc]
        exact mul_le_mul_of_nonneg_left (hK B d hb (by omega)) (norm_nonneg _)
      _ ≤ _ := mul_le_of_le_one_left (by norm_num) hcost
  norm_num at hab


noncomputable def facInv (j : ℕ) : ℂ := (j.factorial : ℂ)⁻¹

private theorem facInv_entire : EntireSeq facInv := by
  intro z
  apply Summable.of_norm
  simpa [facInv,norm_mul,norm_inv,norm_pow,div_eq_mul_inv,mul_comm] using
    Real.summable_pow_div_factorial ‖z‖

private theorem factorial_tail (a : ℕ → ℂ) (ha : ∀ i, a i ≠ 0 → a i = facInv i)
    (R : ℝ) (hR : 0 < R) : ∃ K : ℕ, ∀ B d : ℕ, a B ≠ 0 → K < d →
        ‖shifted a B d‖ * R^d ≤ 1/2 := by
  have ht : Tendsto (fun j => ‖comparison facInv j‖ * R^j) atTop (nhds 0) := by
    simpa [norm_mul,norm_pow,Complex.norm_real,abs_of_pos hR,Real.norm_eq_abs] using
      (comparison_entire facInv_entire (R : ℂ)).tendsto_atTop_zero.norm
  obtain ⟨K,hK⟩ := eventually_atTop.1 (ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2)))
  refine ⟨K,?_⟩
  intro B d hB hd
  apply le_trans _ (hK d hd.le).le
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg hR.le _)
  by_cases hz : a (B+d) = 0
  · simp [shifted,hz]
  have hh : (B.factorial : ℝ) * d.factorial ≤ (B+d).factorial := by
    exact_mod_cast Nat.le_of_dvd (Nat.factorial_pos _) (Nat.factorial_mul_factorial_dvd_factorial_add B d)
  rw [shifted,ha _ hz,ha _ hB,comparison]
  simp only [facInv,norm_mul,norm_inv,Complex.norm_natCast,div_inv_eq_mul]
  have hp : (0 : ℝ) < d.factorial := by exact_mod_cast Nat.factorial_pos d
  have hq : (0 : ℝ) < (B+d).factorial := by exact_mod_cast Nat.factorial_pos (B+d)
  rw [mul_assoc,mul_comm _ (d : ℝ)]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  rw [← div_eq_inv_mul,div_le_iff₀ hq,← div_eq_inv_mul,le_div_iff₀ hp]
  exact hh

/-- A genuine Fabry input defeating the universal fixed-width test proposal. -/
theorem factorial_countermodel :
    ∃ (n : ℕ → ℕ) (a : ℕ → ℂ), Gaps n ∧ EntireSeq a ∧
      (∀ j, a j ≠ 0 ↔ j ∈ Set.range n) ∧ ¬ SignedTests n a := by
  classical
  let n := fun k : ℕ => 4^k
  let a := fun j => if j ∈ Set.range n then facInv j else 0
  have hg : ∀ k, n (k+1) = 4 * n k := fun k => pow_succ' _ _
  have hn : StrictMono n := strictMono_nat_of_lt_succ fun k => by
    have hpos : 0 < n k := by unfold n; positivity
    rw [hg]
    omega
  have ha : ∀ j, a j ≠ 0 ↔ j ∈ Set.range n := by
    intro j
    have hne : facInv j ≠ 0 := inv_ne_zero (by exact_mod_cast (Nat.factorial_pos j).ne')
    simp [a,hne]
  have hs : Separated a := by
    intro i j hi hj hij
    obtain ⟨k,rfl⟩ := (ha i).mp hi
    obtain ⟨l,rfl⟩ := (ha j).mp hj
    rw [← hg]
    exact hn.monotone (hn.lt_iff_lt.mp hij)
  refine ⟨n,a,⟨hn,?_⟩,?_,ha,fixed_width_obstruction hn hg ha hs
    (factorial_tail a (fun i hi => ite_eq_left ((ha i).mp hi)))⟩
  · have hl : ∀ k, k*k ≤ n k := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [hg]
        by_cases h : k = 0
        · subst k; norm_num [n]
        nlinarith [show 1 ≤ k by omega]
    refine tendsto_atTop_mono (f := fun k : ℕ => (k : ℝ)) ?_ tendsto_natCast_atTop_atTop
    intro k
    by_cases hk : k = 0
    · simp [hk]
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < k)]
    exact_mod_cast hl k
  intro z
  refine Summable.of_norm_bounded (facInv_entire z).norm ?_
  intro i
  by_cases hi : i ∈ Set.range n
  · simp only [a,ite_eq_left hi,le_refl]
  · rw [show a i = 0 from ite_eq_right hi,zero_mul,norm_zero]
    exact norm_nonneg _


/-! ## A single entire multiplier passing all widths -/

def OneClass (a : ℕ → ℂ) : Prop := a 0 = 1 ∧ ∀ i, a i ≠ 0 → i = 0 ∨ i % 5 = 1

noncomputable def tailSeq (a : ℕ → ℂ) (i : ℕ) : ℂ := if i = 0 then 0 else a i

noncomputable def surrogate (a : ℕ → ℂ) (j : ℕ) : ℂ :=
  comparison a j - Conv (tailSeq a) (comparison a) j

private theorem conv_entire {b : ℕ → ℂ} (ha : EntireSeq a) (hb : EntireSeq b) :
    EntireSeq (Conv a b) :=
  fun z => (cauchy517 (a := a) (b := b) (z := z) (ha z).hasSum (hb z).hasSum).summable

theorem surrogate_entire (ha : EntireSeq a) : EntireSeq (surrogate a) := by
  have hu : EntireSeq (tailSeq a) := by
    intro z
    have hh : Summable (fun i : ℕ => if i = 0 then a 0 else (0 : ℂ)) :=
      (hasSum_ite_eq 0 (a 0)).summable
    convert (ha z).sub hh using 1
    funext i
    by_cases hi : i = 0 <;> simp [tailSeq,hi]
  have hc := comparison_entire ha
  intro z
  simpa only [surrogate,sub_mul] using (hc z).sub (conv_entire hu hc z)

private theorem tail_mod (hc : OneClass a) (i : ℕ) (hi : tailSeq a i ≠ 0) : i % 5 = 1 := by
  by_cases hz : i = 0
  · simp [tailSeq,hz] at hi
  exact (hc.2 i (by simpa [tailSeq,hz] using hi)).resolve_left hz

private theorem square_mod (hc : OneClass a) (m : ℕ)
    (he : Conv (tailSeq a) (comparison a) m ≠ 0) : m % 5 = 2 := by
  obtain ⟨i,hi,hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero he
  have him := Finset.mem_range.mp hi
  have ht := tail_mod hc i (left_ne_zero_of_mul hne)
  have hu : a (m-i) * ((m-i : ℕ) : ℂ) ≠ 0 := right_ne_zero_of_mul hne
  have hv := hc.2 _ (left_ne_zero_of_mul hu)
  have hw : m-i ≠ 0 := by intro h; simp [h] at hu
  omega

theorem exact_residual (hc : OneClass a) (m : ℕ) :
    Conv a (surrogate a) m = comparison a m -
      Conv (tailSeq a) (Conv (tailSeq a) (comparison a)) m := by
  have hsplit : ∀ i, a i = (if i = 0 then 1 else 0) + tailSeq a i := by
    intro i
    by_cases hi : i = 0 <;> simp [hi,tailSeq,hc.1]
  have hv : Conv a (surrogate a) m = surrogate a m + Conv (tailSeq a) (surrogate a) m := by
    unfold Conv
    conv_lhs => enter [2,i]; rw [hsplit i,add_mul]
    rw [Finset.sum_add_distrib,Finset.sum_eq_single_of_mem 0
      (Finset.mem_range.mpr (by omega : 0 < m+1))]
    · simp
    intro i _ hi
    simp [hi]
  rw [hv]
  simp only [surrogate,Conv,mul_sub,Finset.sum_sub_distrib]
  ring

theorem missed_row (hc : OneClass a) {m : ℕ} (hm : m % 5 ≠ 3) :
    Conv a (surrogate a) m = comparison a m := by
  rw [exact_residual hc,sub_eq_self]
  refine Finset.sum_eq_zero fun i hi => ?_
  have him := Finset.mem_range.mp hi
  by_contra hne
  have hw := tail_mod hc i (left_ne_zero_of_mul hne)
  have hv := square_mod hc (m-i) (right_ne_zero_of_mul hne)
  omega

theorem fails_at_three (hc : OneClass a) (h1 : a 1 ≠ 0) :
    ¬ Relation517 a 1 (surrogate a) := by
  intro hr
  have he := hr 3
  rw [exact_residual hc] at he
  have h2 : a 2 = 0 := by
    by_contra hh
    have := hc.2 2 hh
    omega
  have h3 : a 3 = 0 := by
    by_contra hh
    have := hc.2 3 hh
    omega
  have hp : (1 : ℂ[X]).coeff 2 = 0 :=
    Polynomial.coeff_eq_zero_of_natDegree_lt (by simp)
  norm_num [Conv,Finset.sum_range_succ,tailSeq,comparison,h2,h3,hp,h1] at he

private theorem surrogate_short (hn : StrictMono n)
    (ha : ∀ j, a j ≠ 0 ↔ j ∈ Set.range n) (hc : OneClass a)
    (hG : 0 < G) (hm : Cut n 0 G M) (hk : Cut n 0 G N) :
    (∑ i ∈ nearPart G M, ∑ j ∈ Finset.range (N+1), term a (surrogate a) 0 M N i j)
      = a M * a N * (N : ℂ) := by
  obtain ⟨k,rfl,hk⟩ := hk
  obtain ⟨l,rfl,hl⟩ := hm
  have hnz := hc.2 (n k) ((ha _).mpr ⟨k,rfl⟩)
  have hmz := hc.2 (n l) ((ha _).mpr ⟨l,rfl⟩)
  have hole : ∀ j, n k < j → j < n k + G → a j = 0 := by
    intro j hj hj'
    by_contra hh
    obtain ⟨p,rfl⟩ := (ha _).mp hh
    have hp := hn.lt_iff_lt.mp hj
    have := hn.monotone (show k+1 ≤ p by omega)
    omega
  have row : ∀ i ∈ nearPart G (n l),
      (∑ j ∈ Finset.range (n k+1), term a (surrogate a) 0 (n l) (n k) i j) =
      a i * comparison a (n k+(n l-i)) := by
    intro i hi
    obtain ⟨hi₁,hi₂⟩ := near_mem hi
    by_cases hz : a i = 0
    · simp [term,hz]
    have hiz := hc.2 i hz
    rw [← missed_row hc (show (n k+(n l-i)) % 5 ≠ 3 by omega)]
    unfold Conv
    rw [Finset.mul_sum]
    refine Eq.trans ?_ (Finset.sum_subset (Finset.range_mono
      (show n k+1 ≤ n k+(n l-i)+1 by omega)) ?_)
    · refine Finset.sum_congr rfl fun j hj => ?_
      have := Finset.mem_range.mp hj
      unfold term
      rw [show 0 + ((n l-i)+(n k-j)) = n k+(n l-i)-j by omega,mul_assoc]
    intro j hj hj'
    simp only [Finset.mem_range] at hj hj'
    rw [hole j (by omega) (by omega),zero_mul,mul_zero]
  rw [Finset.sum_congr rfl row, Finset.sum_eq_single_of_mem (n l)
    (show n l ∈ nearPart G (n l) by simp [nearPart,hG])]
  · simp [comparison,mul_assoc]
  intro i hi hne
  obtain ⟨hi₁,hi₂⟩ := near_mem hi
  unfold comparison
  rw [hole (n k + (n l-i)) (by omega) (by omega),zero_mul,mul_zero]

/-- The same entire comparison satisfies every reflected pair at every width. -/
theorem all_widths (hn : StrictMono n)
    (ha : ∀ j, a j ≠ 0 ↔ j ∈ Set.range n) (hc : OneClass a)
    (hG : 0 < G) (hm : Cut n 0 G M) (hk : Cut n 0 G N) :
    strip a (surrogate a) 0 G M N - strip a (surrogate a) 0 G N M =
      a M * a N * ((N : ℂ) - M) := by
  let corner := fun X Y => ∑ i ∈ nearPart G X, ∑ j ∈ nearPart G Y,
    term a (surrogate a) 0 X Y i j
  have splitRow : ∀ X Y, Cut n 0 G X → Cut n 0 G Y →
      corner X Y + strip a (surrogate a) 0 G X Y = a X * a Y * (Y : ℂ) := by
    intro X Y hx hy
    rw [← surrogate_short hn ha hc hG hx hy]
    unfold corner strip
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact Finset.sum_filter_add_sum_filter_not (Finset.range (Y+1))
      (fun j => Y-j < G) _
  have symm : corner M N = corner N M := by
    unfold corner
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    unfold term
    rw [Nat.add_comm (M-i) (N-j),mul_comm (a i) (a j)]
  linear_combination splitRow M N hm hk - splitRow N M hk hm - symm

theorem reflected_countermodel (hn : StrictMono n)
    (ha : ∀ j, a j ≠ 0 ↔ j ∈ Set.range n) (hc : OneClass a)
    (he : EntireSeq a) (h1 : a 1 ≠ 0) :
    ∃ h, EntireSeq h ∧ ¬ Relation517 a 1 h ∧
      ∀ G M N, 0 < G → Cut n 0 G M → Cut n 0 G N →
      strip a h 0 G M N - strip a h 0 G N M = a M * a N * ((N : ℂ) - M) :=
  ⟨surrogate a, surrogate_entire he, fails_at_three hc h1,
    fun _ _ _ hg hm hk => all_widths hn ha hc hg hm hk⟩

end Charge
#print axioms FabryTransfer.Charge.reflected_countermodel
#print axioms FabryTransfer.Charge.surrogate_entire
#print axioms FabryTransfer.Charge.exact_residual
#print axioms FabryTransfer.Charge.fails_at_three
#print axioms FabryTransfer.Charge.all_widths
#print axioms FabryTransfer.Charge.factorial_countermodel
#print axioms FabryTransfer.Charge.infinite_zeros_of_signed_tests
#print axioms FabryTransfer.Charge.shifted_strip
#print axioms FabryTransfer.Charge.fixed_width_obstruction
#print axioms FabryTransfer.Charge.signed_identity
#print axioms FabryTransfer.Charge.signed_exclusion
#print axioms FabryTransfer.Charge.comparison_entire
#print axioms FabryTransfer.Charge.comparison_fails
#print axioms FabryTransfer.Charge.comparison_pays

namespace Spine

variable {a : ℕ → ℂ} {m : ℕ}

def Pivot (a : ℕ → ℂ) (m : ℕ) : Prop := a m ≠ 0 ∧ ∀ i < m, a i = 0

/-- Solve one row of P θA = AH by reflecting the earlier columns.
    No convergence condition enters this finite recursion. -/
noncomputable def row (a : ℕ → ℂ) (m : ℕ) (k : ℕ) : ℂ[X] →ₗ[ℂ] ℂ :=
  (a m)⁻¹ • ((∑ i ∈ range (m+k+1), (a i * i) • Polynomial.lcoeff ℂ (m+k-i)) -
    ∑ i ∈ (range k).attach, a (m+k-i.val) • row a m i.val)
termination_by k
decreasing_by exact Finset.mem_range.mp i.property

noncomputable def quotient (a : ℕ → ℂ) (m : ℕ) (P : ℂ[X]) (k : ℕ) := row a m k P

theorem step (a : ℕ → ℂ) (m : ℕ) (P : ℂ[X]) (k : ℕ) :
    quotient a m P k = (a m)⁻¹ * (Conv (fun i => a i * i) P.coeff (m+k) -
      ∑ i ∈ range k, a (m+k-i) * quotient a m P i) := by
  unfold quotient
  conv_lhs => rw [row]
  rw [← Finset.sum_attach (range k) (fun i => a (m+k-i) * row a m i P)]
  simp only [Conv,LinearMap.smul_apply,LinearMap.sub_apply,LinearMap.sum_apply,
    smul_eq_mul,Polynomial.lcoeff_apply]

private theorem split (hp : Pivot a m) (h : ℕ → ℂ) (k : ℕ) :
    Conv a h (m+k) = (∑ i ∈ range k, a (m+k-i) * h i) + a m * h k := by
  unfold Conv
  rw [← Finset.sum_range_reflect, show m+k+1 = k+1+m by omega, Finset.sum_range_add,
    Finset.sum_range_succ]
  have he : ∀ i ≤ k, m+k-(k+1+m-1-i) = i := by intros; omega
  rw [Finset.sum_eq_zero (s := range m) (by
    intro i hi
    have := mem_range.mp hi
    rw [hp.2 _ (by omega), zero_mul]), add_zero, he k le_rfl,
    show k+1+m-1-k = m by omega]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [he i (by have := mem_range.mp hi; omega), show k+1+m-1-i = m+k-i by omega]

theorem relation_iff_quotient (hp : Pivot a m) (P : ℂ[X]) (h : ℕ → ℂ) :
    Relation517 a P h ↔ h = quotient a m P := by
  constructor
  · intro hr
    funext k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      rw [step,hr,split hp]
      have he := Finset.sum_congr (s₁ := range k) (s₂ := range k) rfl
        (fun i hi => congrArg (fun v => a (m+k-i) * v) (ih i (mem_range.mp hi)))
      rw [he,add_sub_cancel_left,inv_mul_cancel_left₀ hp.1]
  rintro rfl j
  by_cases hj : m ≤ j
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hj
    rw [split hp]
    conv_rhs => enter [2,2]; rw [step]
    rw [mul_inv_cancel_left₀ hp.1]
    ring
  unfold Conv
  refine Finset.sum_congr rfl fun i hi => ?_
  have := mem_range.mp hi
  simp only [hp.2 i (by omega),zero_mul]

/-- Exact all-row criterion, including a possible zero at the origin. -/
theorem finite_iff (hp : Pivot a m) {F : ℂ → ℂ}
    (hf : ∀ z, HasSum (fun i => a i * z ^ i) (F z)) :
    {z | F z = 0}.Finite ↔ ∃ P : ℂ[X], P ≠ 0 ∧ EntireSeq (quotient a m P) := by
  rw [finite_zeros_iff_relation hf hp.1]
  simp only [relation_iff_quotient hp, exists_eq_right]

theorem entire_iff (h : ℕ → ℂ) :
    EntireSeq h ↔ ∀ R : ℕ, ∃ B : ℝ, ∀ k, ‖h k‖ * (R : ℝ)^k ≤ B := by
  constructor
  · intro hh R
    obtain ⟨B,hB⟩ := (hh (R : ℂ)).tendsto_atTop_zero.norm.bddAbove_range
    exact ⟨B,fun k => by simpa [norm_mul,norm_pow] using hB ⟨k,rfl⟩⟩
  intro hh z
  obtain ⟨R,hR⟩ := exists_nat_gt ‖z‖
  have hr := (norm_nonneg z).trans_lt hR
  obtain ⟨B,hB⟩ := hh R
  have hs := summable_geometric_of_lt_one (div_nonneg (norm_nonneg z) hr.le)
    ((div_lt_one hr).mpr hR)
  refine Summable.of_norm_bounded (hs.mul_left B) fun k => ?_
  rw [norm_mul,norm_pow]
  calc
    _ = ‖h k‖ * (R : ℝ)^k * (‖z‖ / R)^k := by rw [div_pow]; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (hB k) (by positivity)


variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]

noncomputable def boundedRows (a : ℕ → ℂ) (m : ℕ) (L : V →ₗ[ℂ] ℂ[X]) (R : ℕ) :
    Submodule ℂ V where
  carrier := {v | ∃ B : ℝ, ∀ k, ‖quotient a m (L v) k‖ * (R : ℝ)^k ≤ B}
  zero_mem' := ⟨0,fun k => by simp [quotient]⟩
  add_mem' := by
    rintro x y ⟨B,hB⟩ ⟨C,hC⟩
    refine ⟨B+C,fun k => ?_⟩
    simp only [quotient,map_add]
    exact (mul_le_mul_of_nonneg_right (norm_add_le _ _) (by positivity : 0 ≤ (R : ℝ)^k)).trans
      (by rw [add_mul]; exact add_le_add (hB k) (hC k))
  smul_mem' := by
    rintro c x ⟨B,hB⟩
    refine ⟨‖c‖ * B,fun k => ?_⟩
    simp only [quotient,map_smul,norm_smul,mul_assoc]
    exact mul_le_mul_of_nonneg_left (hB k) (norm_nonneg c)

omit [FiniteDimensional ℂ V] in
private theorem down (L : V →ₗ[ℂ] ℂ[X]) {r s : ℕ} (hrs : r ≤ s) :
    boundedRows a m L s ≤ boundedRows a m L r := by
  rintro v ⟨B,hB⟩
  exact ⟨B,fun k => (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity : 0 ≤ (r : ℝ)) (by exact_mod_cast hrs : (r : ℝ) ≤ s) k)
    (norm_nonneg _)).trans (hB k)⟩

/-- One integer radius detects the entire quotient subspace exactly. -/
theorem common_radius (a : ℕ → ℂ) (m : ℕ) (L : V →ₗ[ℂ] ℂ[X]) :
    ∃ R : ℕ, ∀ v, v ∈ boundedRows a m L R ↔ EntireSeq (quotient a m (L v)) := by
  classical
  let U := boundedRows a m L
  have hex : ∃ d, ∃ r, Module.finrank ℂ (U r) = d := ⟨_,0,rfl⟩
  obtain ⟨R,hR⟩ := Nat.find_spec hex
  refine ⟨R,fun v => ?_⟩
  rw [entire_iff]
  refine ⟨fun hv s => ?_,fun h => h R⟩
  have he : U (max R s) = U R := by
    apply Submodule.eq_of_le_of_finrank_le (down L (le_max_left _ _))
    rw [hR]
    exact Nat.find_min' hex ⟨max R s,rfl⟩
  exact down L (le_max_right R s) (show v ∈ U (max R s) by rwa [he])


/-- A nondecreasing count of discarded indices. Its increases may be clustered. -/
def Thin (t : ℕ → ℕ) : Prop :=
  Monotone t ∧ ∀ L : ℕ, ∃ C : ℕ, ∀ k, L * t (k+1) ≤ k+C

private theorem rhs_entire (ha : EntireSeq a) (P : ℂ[X]) :
    EntireSeq (Conv (fun i => a i * i) P.coeff) := by
  intro z
  have hp : HasSum (fun i => P.coeff i * z ^ i) (P.eval z) := by
    rw [Polynomial.eval_eq_sum_range]
    apply hasSum_sum_of_ne_finset_zero
    intro i hi
    rw [coeff_eq_zero_of_natDegree_lt (show P.natDegree < i by
      simp only [Finset.mem_range] at hi; omega), zero_mul]
  exact (cauchy517 (a := Charge.comparison a) (Charge.comparison_entire ha z).hasSum hp).summable

open Charge in
private theorem push_row (hp : Pivot a m) {h : ℕ → ℂ} {P : ℂ[X]}
    (hr : Relation517 a P h) {r : ℝ} (hr0 : 0 < r)
    {A B U : ℝ} (hu : 0 ≤ U) (k : ℕ)
    (ha : ∑ j ∈ range (m+k+1), weight a r j ≤ A)
    (hb : weight (Conv (fun i => a i * i) P.coeff) r (m+k) ≤ B)
    (hi : ∀ i < k, weight h r i ≤ U) :
    weight a r m * weight h r k ≤ B + A * U := by
  have he := hr (m+k)
  rw [split hp] at he
  have hs : a m * h k = Conv (fun i => a i * i) P.coeff (m+k) -
      ∑ i ∈ range k, a (m+k-i) * h i := by rw [he,add_sub_cancel_left]
  have ht : (∑ i ∈ range k, weight a r (m+k-i)) ≤ A := by
    refine le_trans ?_ ha
    refine Finset.sum_le_sum_of_injOn (fun i => m+k-i) ?_ ?_ (fun _ _ => le_rfl)
      (fun _ _ _ => by unfold weight; positivity)
    · intro i hi j hj hij
      simp only [Finset.mem_coe,Finset.mem_range] at hi hj
      change m+k-i = m+k-j at hij
      omega
    intro i hi
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hi
    exact Finset.mem_range.mpr (by omega)
  calc
    _ = ‖a m * h k‖ * r^(m+k) := by unfold weight; rw [norm_mul,pow_add]; ring
    _ ≤ B + (∑ i ∈ range k, ‖a (m+k-i) * h i‖) * r^(m+k) := by
      rw [hs]
      refine le_trans (mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans
        (add_le_add le_rfl (norm_sum_le _ _))) (by positivity : 0 ≤ r^(m+k))) ?_
      rw [add_mul]
      exact add_le_add hb le_rfl
    _ ≤ B + A * U := by
      apply add_le_add le_rfl
      refine le_trans ?_ (mul_le_mul_of_nonneg_right ht hu)
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_le_sum fun i hi' => ?_
      have hik := Finset.mem_range.mp hi'
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (hi i hik)
        (by unfold weight; positivity : 0 ≤ weight a r (m+k-i)))
      unfold weight
      rw [norm_mul,show r^(m+k) = r^(m+k-i) * r^i by rw [← pow_add,Nat.sub_add_cancel (by omega)]]
      exact le_of_eq (by ring)

def Budget (L : ℕ) (t : ℕ → ℕ) : Prop :=
  Monotone t ∧ ∃ C : ℕ, ∀ k, L * t (k+1) ≤ k+C

open Charge in
theorem positive_recovery (hp : Pivot a m) (ha : EntireSeq a)
    {R : ℕ} (hR : 0 < R) :
    ∃ L : ℕ, 0 < L ∧ ∀ (P : ℂ[X]) {t : ℕ → ℕ}, Budget L t →
      (∃ B : ℝ, ∀ k, t k = t (k+1) → weight (quotient a m P) (2*R) k ≤ B) →
      ∃ B : ℝ, ∀ k, weight (quotient a m P) R k ≤ B := by
  let r : ℝ := 2*R
  have hr : 0 < r := by unfold r; positivity
  have hs : Summable (weight a r) := by
    unfold weight
    simpa [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr] using
      (ha (r : ℂ)).norm
  let A := ∑' i, weight a r i
  have hA : ∀ k, ∑ i ∈ range k, weight a r i ≤ A :=
    fun k => hs.sum_le_tsum _ (fun i _ => by unfold weight; positivity)
  let K := max 1 ((1+A) / weight a r m)
  have hk : 1 ≤ K := le_max_left _ _
  have hw : 0 < weight a r m := mul_pos (norm_pos_iff.mpr hp.1) (pow_pos hr _)
  have hk' : 1+A ≤ K * weight a r m := (div_le_iff₀ hw).mp (le_max_right _ _)
  obtain ⟨L,hL⟩ := pow_unbounded_of_one_lt K (by norm_num : (1 : ℝ) < 2)
  have hl : 0 < L := by
    by_contra! h
    rw [show L = 0 by omega,pow_zero] at hL
    exact hk.not_gt hL
  refine ⟨L,hl,?_⟩
  intro P t ht hg
  let h := quotient a m P
  obtain ⟨B,hB⟩ := (entire_iff _).mp (rhs_entire ha P) (2*R)
  obtain ⟨D,hD⟩ := hg
  let E := max 1 (max B D)
  have he : 1 ≤ E := le_max_left _ _
  have he0 : 0 < E := by linarith
  have hb : B ≤ E := le_max_of_le_right (le_max_left _ _)
  have hd : D ≤ E := le_max_of_le_right (le_max_right _ _)
  have bound : ∀ k, weight h r k ≤ E * K ^ t (k+1) := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      by_cases hz : t k = t (k+1)
      · exact (hD k hz).trans (hd.trans (le_mul_of_one_le_right he0.le (one_le_pow₀ hk)))
      let U := E * K ^ t k
      have heu : E ≤ U := le_mul_of_one_le_right he0.le (one_le_pow₀ hk)
      have hu := he0.le.trans heu
      have hstep : t k+1 ≤ t (k+1) := Nat.succ_le_of_lt ((ht.1 (Nat.le_succ _)).lt_of_ne hz)
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hk hstep) he0.le)
      rw [pow_succ,← mul_assoc]
      apply le_of_mul_le_mul_left _ hw
      have hc : Relation517 a P h := (relation_iff_quotient hp P h).mpr rfl
      refine le_trans (push_row hp hc hr hu k (hA _) (B := B) ?_ ?_) ?_
      · simpa only [weight,r,Nat.cast_mul,Nat.cast_ofNat] using hB (m+k)
      · intro i hi
        exact (ih i hi).trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ hk (ht.1 hi)) he0.le)
      calc
        _ ≤ U + A * U := add_le_add (hb.trans heu) le_rfl
        _ = (1+A)*U := by ring
        _ ≤ K * weight a r m * U := mul_le_mul_of_nonneg_right hk' hu
        _ = weight a r m * (E * K ^ t k * K) := by unfold U; ring
  obtain ⟨C,hC⟩ := ht.2
  refine ⟨E * 2^C,fun k => ?_⟩
  have ht' : K ^ t (k+1) ≤ (2 : ℝ)^k * 2^C := by
    rw [← pow_add]
    exact (pow_le_pow_left₀ (by linarith : 0 ≤ K) hL.le _).trans
      (by rw [← pow_mul]; exact pow_le_pow_right₀ (by norm_num) (hC k))
  apply le_of_mul_le_mul_left _ (by positivity : (0 : ℝ) < 2^k)
  calc
    _ = weight h r k := by unfold weight h r; rw [mul_pow]; ring
    _ ≤ _ := bound k
    _ ≤ E * (2^k * 2^C) := mul_le_mul_of_nonneg_left ht' he0.le
    _ = _ := by ring

open Charge in
theorem sparse_recovery (hp : Pivot a m) (ha : EntireSeq a) (P : ℂ[X])
    {t : ℕ → ℕ} (ht : Thin t) {R : ℕ} (hR : 0 < R)
    (hg : ∃ B : ℝ, ∀ k, t k = t (k+1) → weight (quotient a m P) (2*R) k ≤ B) :
    ∃ B : ℝ, ∀ k, weight (quotient a m P) R k ≤ B := by
  obtain ⟨L,_,hl⟩ := positive_recovery hp ha hR
  exact hl P ⟨ht.1,ht.2 L⟩ hg

def Windows (a : ℕ → ℂ) (m : ℕ) : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (L : E →ₗ[ℂ] ℂ[X]) (K : Set E), IsCompact K → (∀ v ∈ K, L v ≠ 0) →
    ∃ R J : ℕ, 0 < J ∧ ∀ {t : ℕ → ℕ}, Budget J t → ∀ (B : ℝ) (N : ℕ), ∃ M : ℕ, ∀ v ∈ K,
      ∃ k ∈ Finset.Icc N M, t k = t (k+1) ∧ B < ‖quotient a m (L v) k‖ * (R : ℝ)^k

theorem family_windows (hpiv : Pivot a m) (ha : EntireSeq a)
    (L : V →ₗ[ℂ] ℂ[X]) {K : Set V} (hK : IsCompact K)
    (he : ∀ v ∈ K, ¬ EntireSeq (quotient a m (L v))) :
    ∃ R J : ℕ, 0 < J ∧ ∀ {t : ℕ → ℕ}, Budget J t → ∀ (B : ℝ) (N : ℕ), ∃ M : ℕ, ∀ v ∈ K,
      ∃ k ∈ Finset.Icc N M, t k = t (k+1) ∧ B < ‖quotient a m (L v) k‖ * (R : ℝ)^k := by
  obtain ⟨r,hr⟩ := common_radius a m L
  let R := 2*(r+1)
  obtain ⟨J,hj,hrec⟩ := positive_recovery hpiv ha (Nat.succ_pos r)
  refine ⟨R,J,hj,?_⟩
  intro t ht B N
  let w := fun k (v : V) => ‖quotient a m (L v) k‖ * (R : ℝ)^k
  let O := fun k => {v : V | (N ≤ k ∧ t k = t (k+1)) ∧ B < w k v}
  have ho : ∀ k, IsOpen (O k) := by
    intro k
    by_cases hk : N ≤ k ∧ t k = t (k+1)
    · simp only [O,hk,true_and]
      exact isOpen_lt continuous_const
        (((row a m k).comp L).continuous_of_finiteDimensional.norm.mul continuous_const)
    simp [O,hk]
  have hc : K ⊆ ⋃ k, O k := by
    intro v hv
    rw [Set.mem_iUnion]
    by_contra h
    apply he v hv
    apply (hr v).mp
    apply down L (Nat.le_succ r)
    apply hrec (L v) ht
    obtain ⟨C,hC⟩ := ((Finset.range N).finite_toSet.image (fun k => w k v)).bddAbove
    refine ⟨max B C,fun k heq => ?_⟩
    have hw : Charge.weight (quotient a m (L v)) (2 * ((r+1 : ℕ) : ℝ)) k = w k v := by
      simp only [Charge.weight,w,R,Nat.cast_mul,Nat.cast_ofNat]
    rw [hw]
    rcases lt_or_ge k N with hk|hk
    · exact (hC ⟨k,Finset.mem_range.mpr hk,rfl⟩).trans (le_max_right _ _)
    exact le_max_of_le_left (le_of_not_gt fun hlt => h ⟨k,⟨hk,heq⟩,hlt⟩)
  obtain ⟨S,hS⟩ := hK.elim_finite_subcover O ho hc
  refine ⟨S.sup id,fun v hv => ?_⟩
  obtain ⟨k,hk⟩ := Set.mem_iUnion.mp (hS hv)
  obtain ⟨hs,hw⟩ := Set.mem_iUnion.mp hk
  exact ⟨k,Finset.mem_Icc.mpr ⟨hw.1.1,Finset.le_sup (f := id) hs⟩,hw.1.2,hw.2⟩

theorem windows_iff (hpiv : Pivot a m) (ha : EntireSeq a) :
    Windows a m ↔ ∀ P : ℂ[X], P ≠ 0 → ¬ EntireSeq (quotient a m P) := by
  constructor
  · intro hw P hp he
    let L : ℂ →ₗ[ℂ] ℂ[X] := LinearMap.toSpanSingleton ℂ ℂ[X] P
    have hL : L 1 = P := by simp [L]
    obtain ⟨R,J,_,hR⟩ := hw L {1} isCompact_singleton (by simpa only [Set.mem_singleton_iff,
      forall_eq,hL] using hp)
    obtain ⟨B,hB⟩ := (entire_iff _).mp he R
    have ht : Thin (fun _ => 0) := ⟨monotone_const,fun L => ⟨0,fun k => by simp⟩⟩
    obtain ⟨M,hM⟩ := hR ⟨ht.1,ht.2 J⟩ B 0
    obtain ⟨k,_,_,hk⟩ := hM 1 rfl
    rw [hL] at hk
    exact (hB k).not_gt hk
  intro he E _ _ _ L K hK hL
  exact family_windows hpiv ha L hK fun v hv => he _ (hL v hv)

def GapWindows : Prop :=
  ∀ {n : ℕ → ℕ}, Gaps n → ∀ {a : ℕ → ℂ}, EntireSeq a →
    (∀ j, a j ≠ 0 ↔ j ∈ Set.range n) → Windows a (n 0)

theorem main_iff_windows : Main517 ↔ GapWindows := by
  rw [main_iff_noRelation]
  have pivot : ∀ {n : ℕ → ℕ}, Gaps n → ∀ {a : ℕ → ℂ},
      (∀ j, a j ≠ 0 ↔ j ∈ Set.range n) → Pivot a (n 0) := by
    intro n hn b hb
    refine ⟨(hb _).mpr ⟨0,rfl⟩,fun i hi => ?_⟩
    by_contra h
    obtain ⟨k,rfl⟩ := (hb _).mp h
    exact hi.not_ge (hn.1.monotone (Nat.zero_le k))
  constructor
  · intro H n hn b he hb
    rw [windows_iff (pivot hn hb) he]
    intro P hp hh
    exact H hn he hb hp hh ((relation_iff_quotient (pivot hn hb) P _).mpr rfl)
  intro H n hn b he hb P hp h hh hr
  rw [(relation_iff_quotient (pivot hn hb) P h).mp hr] at hh
  exact (windows_iff (pivot hn hb) he).mp (H hn he hb) P hp hh


/-- The rank of the Fabry support and all its fixed thickenings cost o(k). -/
theorem mask {n : ℕ → ℕ} (hn : Gaps n) (m D : ℕ) :
    ∃ t, Thin t ∧ ∀ k, D ≤ k → t k = t (k+1) →
      ∀ i, n i + D < m+k ∨ m+k+D < n i := by
  classical
  induction D with
  | zero =>
    have ex : ∀ k, ∃ i, m+k ≤ n i := fun k => ⟨m+k,hn.1.id_le _⟩
    let t := fun k => Nat.find (ex k)
    have spec : ∀ k, m+k ≤ n (t k) := fun k => Nat.find_spec (ex k)
    have hmin : ∀ k i, m+k ≤ n i → t k ≤ i :=
      fun k i hi => Nat.find_min' (ex k) hi
    refine ⟨t,⟨fun i j hij => hmin i _ (le_trans (by omega) (spec j)),?_⟩,?_⟩
    · intro L
      obtain ⟨N,hN⟩ := eventually_atTop.1 (hn.2.eventually_ge_atTop (L : ℝ))
      refine ⟨L*(N+1)+m,fun k => ?_⟩
      by_cases h : t (k+1) ≤ N+1
      · have := Nat.mul_le_mul_left L h
        omega
      let j := t (k+1)-1
      have hj : 0 < j := by unfold j; omega
      have hj' := (le_div_iff₀ (by exact_mod_cast hj : (0 : ℝ) < j)).mp (hN j (by unfold j; omega))
      have hle : L*j ≤ n j := by exact_mod_cast hj'
      have hlt : n j < m+(k+1) := by
        by_contra! hh
        have := hmin (k+1) j hh
        unfold j at this
        omega
      rw [show t (k+1) = j+1 by unfold j; omega,Nat.mul_add,Nat.mul_one]
      have := Nat.mul_le_mul_left L (show 1 ≤ N+1 by omega)
      rw [Nat.mul_one] at this
      omega
    intro k _ he i
    by_contra! hc
    have hi := hn.1.monotone (hmin k i (by omega))
    rw [he] at hi
    have := spec (k+1)
    omega
  | succ D ih =>
    obtain ⟨t,ht,hs⟩ := ih
    let u := fun k => t (k-1) + t k + t (k+1)
    refine ⟨u,⟨fun i j hij => Nat.add_le_add (Nat.add_le_add
      (ht.1 (Nat.sub_le_sub_right hij 1)) (ht.1 hij)) (ht.1 (by omega)),?_⟩,?_⟩
    · intro L
      obtain ⟨C,hC⟩ := ht.2 (3*L)
      refine ⟨C+1,fun k => ?_⟩
      have hu : u (k+1) ≤ 3*t (k+1+1) := by
        unfold u
        have := ht.1 (show k+1-1 ≤ k+1+1 by omega)
        have := ht.1 (show k+1 ≤ k+1+1 by omega)
        omega
      have hh := Nat.mul_le_mul_left L hu
      rw [← Nat.mul_assoc,Nat.mul_comm L 3] at hh
      have := hC (k+1)
      omega
    intro k hk he i
    unfold u at he
    rw [Nat.add_sub_cancel] at he
    have := ht.1 (show k-1 ≤ k by omega)
    have := ht.1 (show k ≤ k+1 by omega)
    have := ht.1 (show k+1 ≤ k+1+1 by omega)
    have h₁ := hs (k-1) (by omega) (by rw [Nat.sub_add_cancel (by omega : 1 ≤ k)]; omega) i
    have h₂ := hs k (by omega) (by omega) i
    have h₃ := hs (k+1) (by omega) (by omega) i
    omega

/-- The same radius works at every depth in the gaps. -/
theorem deep_windows {n : ℕ → ℕ} (hn : Gaps n) (hw : Windows a m)
    (L : V →ₗ[ℂ] ℂ[X]) {K : Set V} (hK : IsCompact K) (hl : ∀ v ∈ K, L v ≠ 0) :
    ∃ R : ℕ, ∀ (D N : ℕ) (B : ℝ), ∃ M : ℕ, ∀ v ∈ K,
      ∃ k ∈ Finset.Icc N M, (∀ i, n i + D < m+k ∨ m+k+D < n i) ∧
        B < ‖quotient a m (L v) k‖ * (R : ℝ)^k := by
  obtain ⟨R,J,_,hR⟩ := hw L K hK hl
  refine ⟨R,fun D N B => ?_⟩
  obtain ⟨t,ht,hgap⟩ := mask hn m D
  obtain ⟨M,hM⟩ := hR ⟨ht.1,ht.2 J⟩ B (max N D)
  refine ⟨M,fun v hv => ?_⟩
  obtain ⟨k,hk,he,hb⟩ := hM v hv
  obtain ⟨hk₁,hk₂⟩ := Finset.mem_Icc.mp hk
  exact ⟨k,Finset.mem_Icc.mpr ⟨by omega,hk₂⟩,hgap k (by omega) he,hb⟩



/-- Count only spikes outside the prescribed support neighbourhood. -/
noncomputable def hits (n : ℕ → ℕ) (m D R : ℕ) (B : ℝ) (h : ℕ → ℂ) (N : ℕ) : ℕ := by
  classical
  exact ∑ k ∈ range N, if (∀ i, n i + D < m+k ∨ m+k+D < n i) ∧
    B < ‖h k‖ * (R : ℝ)^k then 1 else 0

/-- A fixed positive upper density survives every fixed depth and threshold.
    The radius and density are uniform over the compact family. -/
theorem family_density {n : ℕ → ℕ} (hn : Gaps n) (hp : Pivot a m) (ha : EntireSeq a)
    (L : V →ₗ[ℂ] ℂ[X]) {K : Set V} (hK : IsCompact K) (hl : ∀ v ∈ K, ¬ EntireSeq (quotient a m (L v))) :
    ∃ R J : ℕ, 0 < J ∧ ∀ (D : ℕ) (B : ℝ) (v : V), v ∈ K → ∀ C : ℕ,
      ∃ k : ℕ, k+C < J * hits n m D R B (quotient a m (L v)) (k+1) := by
  classical
  obtain ⟨R,J,hj,hR⟩ := family_windows hp ha L hK hl
  refine ⟨R,2*J,by omega,?_⟩
  intro D B v hv C
  by_contra! h
  obtain ⟨t,ht,hgap⟩ := mask hn m D
  let u := hits n m D R B (quotient a m (L v))
  have hu : Monotone u := by
    apply monotone_nat_of_le_succ
    intro k
    unfold u hits
    rw [Finset.sum_range_succ]
    exact Nat.le_add_right _ _
  let w := fun k => t k + u k
  have hw' : Budget J w := by
    obtain ⟨A,hA⟩ := ht.2 (2*J)
    refine ⟨fun i j hij => Nat.add_le_add (ht.1 hij) (hu hij),A+C,fun k => ?_⟩
    have h₁ := hA k
    have h₂ : 2*J*u (k+1) ≤ k+C := h k
    rw [Nat.mul_assoc] at h₁ h₂
    unfold w
    rw [Nat.mul_add]
    omega
  obtain ⟨M,hM⟩ := hR hw' B D
  obtain ⟨k,hk,he,hb⟩ := hM v hv
  have h₁ : t k ≤ t (k+1) := ht.1 (Nat.le_succ k)
  have h₂ : u k ≤ u (k+1) := hu (Nat.le_succ k)
  unfold w at he
  have hg := hgap k (Finset.mem_Icc.mp hk).1 (by omega)
  have stepHit : u (k+1) = u k + 1 := by
    unfold u hits
    rw [Finset.sum_range_succ,ite_eq_left ⟨hg,hb⟩]
  omega

/-- A single nonzero zero suffices for all polynomials missing it.
    The omitted Fabry support n may be completely unrelated to the input. -/
theorem root_density {n : ℕ → ℕ} (hn : Gaps n) (hp : Pivot a m)
    {F : ℂ → ℂ} (hf : ∀ z, HasSum (fun i => a i * z ^ i) (F z))
    {x : ℂ} (hx : x ≠ 0) (hz : F x = 0)
    (L : V →ₗ[ℂ] ℂ[X]) {K : Set V} (hK : IsCompact K)
    (hl : ∀ v ∈ K, (L v).eval x ≠ 0) :
    ∃ R J : ℕ, 0 < J ∧ ∀ (D : ℕ) (B : ℝ) (v : V), v ∈ K → ∀ C : ℕ,
      ∃ k : ℕ, k+C < J * hits n m D R B (quotient a m (L v)) (k+1) := by
  refine family_density hn hp (fun z => (hf z).summable) L hK ?_
  intro v hv he
  let q := quotient a m (L v)
  let H := fun z : ℂ => ∑' i, q i * z^i
  have hs : ∀ z, HasSum (fun i => q i * z^i) (H z) := fun z => (he z).hasSum
  have hr : Relation517 a (L v) q := (relation_iff_quotient hp _ _).mpr rfl
  have hh := zeros_subset (differentiable_of_hasSum hf) (differentiable_of_hasSum hs)
    (nonzero_sum hf hp.1) ((relation_iff hf hs (L v)).mp hr) x hz
  exact hl v hv (hh.resolve_left hx)

/-- Just one unit-size spike per depth suffices. The radius cannot depend on depth. -/
def DeepSpike : Prop :=
  ∀ {n : ℕ → ℕ}, Gaps n → ∀ {a : ℕ → ℂ}, EntireSeq a →
    (∀ j, a j ≠ 0 ↔ j ∈ Set.range n) → ∀ P : ℂ[X], P ≠ 0 →
      ∃ R : ℕ, ∀ D : ℕ, ∃ k : ℕ, (∀ i, n i + D < n 0+k ∨ n 0+k+D < n i) ∧
        1 < ‖quotient a (n 0) P k‖ * (R : ℝ)^k

theorem main_iff_deepSpike : Main517 ↔ DeepSpike := by
  constructor
  · intro H n hn b he hb P hp
    let L : ℂ →ₗ[ℂ] ℂ[X] := LinearMap.toSpanSingleton ℂ ℂ[X] P
    have hL : L 1 = P := by simp [L]
    obtain ⟨R,hR⟩ := deep_windows hn (main_iff_windows.mp H hn he hb)
      L (K := {1}) isCompact_singleton (by simpa only [Set.mem_singleton_iff,forall_eq,hL] using hp)
    refine ⟨R,fun D => ?_⟩
    obtain ⟨M,hM⟩ := hR D 0 1
    obtain ⟨k,_,hg,hk⟩ := hM 1 rfl
    rw [hL] at hk
    exact ⟨k,hg,hk⟩
  intro H
  apply main_iff_noRelation.mpr
  intro n hn b he hb P hp h hh hr
  have pivot : Pivot b (n 0) := by
    refine ⟨(hb _).mpr ⟨0,rfl⟩,fun i hi => ?_⟩
    by_contra h'
    obtain ⟨j,rfl⟩ := (hb _).mp h'
    exact hi.not_ge (hn.1.monotone (Nat.zero_le j))
  rw [(relation_iff_quotient pivot P h).mp hr] at hh
  obtain ⟨R,hR⟩ := H hn he hb P hp
  have ht := (hh (R : ℂ)).tendsto_atTop_zero.norm
  obtain ⟨D,hD⟩ := eventually_atTop.1 (ht.eventually (gt_mem_nhds (by simp : ‖(0 : ℂ)‖ < 1)))
  obtain ⟨k,hg,hk⟩ := hR D
  have h₀ := hg 0
  have hlt : ‖quotient b (n 0) P k‖ * (R : ℝ)^k < 1 := by
    simpa [norm_mul,norm_pow] using hD k (by omega)
  exact hk.not_ge hlt.le
#print axioms FabryTransfer.Spine.positive_recovery
#print axioms FabryTransfer.Spine.family_density

#print axioms FabryTransfer.Spine.root_density
#print axioms FabryTransfer.Spine.family_windows
end Spine

#print axioms FabryTransfer.Spine.relation_iff_quotient
#print axioms FabryTransfer.Spine.finite_iff
#print axioms FabryTransfer.Spine.entire_iff
#print axioms FabryTransfer.Spine.common_radius
#print axioms FabryTransfer.Spine.windows_iff
#print axioms FabryTransfer.Spine.main_iff_windows
#print axioms FabryTransfer.Spine.sparse_recovery
#print axioms FabryTransfer.Spine.mask
#print axioms FabryTransfer.Spine.deep_windows
#print axioms FabryTransfer.Spine.main_iff_deepSpike

namespace Balance

/-- If a complex row cancels, some cut leaves at least a quarter of its
absolute mass on each side. The cut itself is occupied. -/
theorem quarter {N : ℕ} (v : ℕ → ℂ) (hz : ∑ i ∈ range N, v i = 0)
    (hp : 0 < ∑ i ∈ range N, ‖v i‖) :
    ∃ i < N, v i ≠ 0 ∧
      (∑ l ∈ range (i+1), ‖v l‖) ≤ 3 * ∑ r ∈ Ico (i+1) N, ‖v r‖ ∧
      (∑ r ∈ Ico (i+1) N, ‖v r‖) ≤ 3 * ∑ l ∈ range (i+1), ‖v l‖ := by
  classical
  let F := fun k => ∑ i ∈ range k, ‖v i‖
  have hpos : 0 < F N := hp
  have h : ∃ k, F N ≤ 4 * F k := ⟨N, by linarith⟩
  have he := Nat.find_spec h
  have hle : Nat.find h ≤ N := Nat.find_min' h (by linarith)
  generalize hh : Nat.find h = k at he hle
  cases k with
  | zero => rw [show F 0 = 0 by simp [F]] at he; linarith
  | succ i =>
    have hl : 4 * F i < F N := lt_of_not_ge (Nat.find_min h (by omega : i < Nat.find h))
    have hi := Finset.mem_range.mpr (by omega : i < N)
    have hs := sum_erase_add _ v hi
    rw [hz] at hs
    have hb := norm_sum_le ((range N).erase i) v
    rw [eq_neg_of_add_eq_zero_left hs,norm_neg] at hb
    have ht : (∑ l ∈ (range N).erase i, ‖v l‖) + ‖v i‖ = F N :=
      sum_erase_add _ _ hi
    have ha : F (i+1) = F i + ‖v i‖ := sum_range_succ _ _
    have hd : F (i+1) + (∑ r ∈ Ico (i+1) N, ‖v r‖) = F N :=
      sum_range_add_sum_Ico _ hle
    refine ⟨i,by omega,?_,?_,?_⟩
    · intro hv
      rw [hv,norm_zero] at ha
      linarith
    · change F (i+1) ≤ _
      linarith
    · change _ ≤ 3 * F (i+1)
      linarith

/-- Columns l < r separate as the row advances by at least W. -/
def Tilt (h : ℕ → ℂ) (T W : ℕ) : Prop :=
  (∀ d, T ≤ d → h d ≠ 0) ∧
  ∀ x y d : ℕ, T ≤ x → x < y → W ≤ d →
    10 * ‖h x‖ * ‖h (y+d)‖ ≤ ‖h y‖ * ‖h (x+d)‖

noncomputable def cell (a h : ℕ → ℂ) (j i : ℕ) : ℂ :=
  if i ≤ j then a i * h (j-i) else 0

def Clear (a : ℕ → ℂ) (T j : ℕ) : Prop :=
  ∀ i ≤ j, a i ≠ 0 → T ≤ j-i

def Split (a h : ℕ → ℂ) (N j i : ℕ) : Prop :=
  0 < ∑ l ∈ range (i+1), ‖cell a h j l‖ ∧
  (∑ l ∈ range (i+1), ‖cell a h j l‖) ≤ 3 * ∑ r ∈ Ico (i+1) N, ‖cell a h j r‖ ∧
  (∑ r ∈ Ico (i+1) N, ‖cell a h j r‖) ≤ 3 * ∑ l ∈ range (i+1), ‖cell a h j l‖

variable {a h : ℕ → ℂ} {P : ℂ[X]} {T W N j k i m : ℕ}

theorem split_exists (hr : Relation517 a P h) (hd : P.natDegree < T)
    (hn : h (j-m) ≠ 0) (hm : a m ≠ 0) (hj : m ≤ j) (hj' : j < N)
    (hc : Clear a T j) : ∃ i < N, a i ≠ 0 ∧ Split a h N j i := by
  have hz : ∑ i ∈ range N, cell a h j i = 0 := by
    have he : ∑ i ∈ range (j+1), cell a h j i = Conv a h j := by
      unfold Conv
      refine sum_congr rfl fun i hi => ?_
      exact ite_eq_left (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
    rw [← sum_subset (range_mono (show j+1 ≤ N by omega)) (f := cell a h j)
      (by intro i _ hi; simp only [Finset.mem_range] at hi; simp [cell,show ¬ i ≤ j by omega]),
      he,← hr]
    refine sum_eq_zero fun i hi => ?_
    by_cases hv : a i = 0
    · simp [hv]
    rw [coeff_eq_zero_of_natDegree_lt (hd.trans_le (hc i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) hv)),mul_zero]
  have pos : 0 < ∑ i ∈ range N, ‖cell a h j i‖ := by
    refine lt_of_lt_of_le ?_ (single_le_sum (f := fun i => ‖cell a h j i‖)
      (fun i _ => norm_nonneg _) (Finset.mem_range.mpr (by omega : m < N)))
    rw [cell,ite_eq_left hj]
    exact norm_pos_iff.mpr (mul_ne_zero hm hn)
  obtain ⟨i,hi,hv,hu⟩ := quarter (cell a h j) hz pos
  refine ⟨i,hi,?_,?_,hu⟩
  · intro hh
    simp [cell,hh] at hv
  exact lt_of_lt_of_le (norm_pos_iff.mpr hv) (single_le_sum
    (f := fun l => ‖cell a h j l‖) (fun l _ => norm_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_self i)))

theorem separate (ht : ∀ x y : ℕ, T ≤ x → x < y →
    10 * ‖h x‖ * ‖h (y+(k-j))‖ ≤ ‖h y‖ * ‖h (x+(k-j))‖)
    (hc : Clear a T j) (hjk : j ≤ k)
    (hs : Split a h N j i) (hs' : Split a h N k i) : False := by
  let L := fun b => ∑ l ∈ range (i+1), ‖cell a h b l‖
  let U := fun b => ∑ r ∈ Ico (i+1) N, ‖cell a h b r‖
  have cmp : 10 * (L k * U j) ≤ L j * U k := by
    unfold L U
    rw [Finset.sum_mul,Finset.sum_mul,Finset.mul_sum]
    refine sum_le_sum fun l hl => ?_
    simp only [Finset.mul_sum]
    refine sum_le_sum fun r hr => ?_
    have hlr : l < r := by
      have := Finset.mem_range.mp hl
      have := (mem_Ico.mp hr).1
      omega
    by_cases hrj : r ≤ j
    · have hlj := hlr.le.trans hrj
      simp only [cell,ite_eq_left hrj,ite_eq_left hlj,ite_eq_left (hrj.trans hjk),
        ite_eq_left (hlj.trans hjk),norm_mul]
      by_cases har : a r = 0
      · simp [har]
      have hh := ht (j-r) (j-l) (hc r hrj har) (by omega)
      rw [show j-l+(k-j) = k-l by omega,show j-r+(k-j) = k-r by omega] at hh
      nlinarith only [mul_le_mul_of_nonneg_left hh (mul_nonneg (norm_nonneg (a l)) (norm_nonneg (a r)))]
    rw [show cell a h j r = 0 from ite_eq_right hrj, norm_zero,mul_zero,mul_zero]
    positivity
  have h₁ : L j ≤ 3 * U j := hs.2.1
  have h₂ : U k ≤ 3 * L k := hs'.2.2
  have hp : 0 < L j := hs.1
  have hq : 0 < L k := hs'.1
  have hu : 0 < U j := by linarith
  nlinarith [mul_le_mul h₁ h₂ (by linarith [show 0 ≤ U k by unfold U; positivity]) (by positivity),
    mul_pos hq hu]


private theorem spaced {W x y : ℕ} (he : x % W = y % W) (hxy : x < y) : W ≤ y-x := by
  have hx := Nat.mod_add_div x W
  have hy := Nat.mod_add_div y W
  have hd : x / W < y / W := by
    by_contra! h
    have := Nat.mul_le_mul_left W h
    omega
  have := Nat.mul_le_mul_left W (show x / W + 1 ≤ y / W from hd)
  rw [Nat.mul_add,Nat.mul_one] at this
  omega

/-- Count any selected rows. Separation need only hold for differences
actually seen within a single residue class of the selection. -/
theorem selected_density (hr : Relation517 a P h) (hd : P.natDegree < T)
    (hw : 0 < W) (hm : a m ≠ 0) (A : Finset ℕ) (hA : A ⊆ range N)
    (hp : ∀ j ∈ A, m ≤ j → Clear a T j → h (j-m) ≠ 0)
    (ht : ∀ j ∈ A, ∀ k ∈ A, j < k → j % W = k % W →
      ∀ x y : ℕ, T ≤ x → x < y →
        10 * ‖h x‖ * ‖h (y+(k-j))‖ ≤ ‖h y‖ * ‖h (x+(k-j))‖) :
    A.card ≤ m + ((range N).filter fun i => a i ≠ 0).card * (T+W) := by
  classical
  let S := (range N).filter fun i => a i ≠ 0
  let F := A.filter fun j => m ≤ j ∧ Clear a T j
  have sub : A ⊆ range m ∪ ((S ×ˢ range T).image fun p => p.1+p.2) ∪ F := by
    intro j hj
    by_cases hjm : j < m
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_range.mpr hjm))
    by_cases hc : Clear a T j
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hj,le_of_not_gt hjm,hc⟩)
    unfold Clear at hc
    push Not at hc
    obtain ⟨i,hij,hai,hij'⟩ := hc
    have hi : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hij.trans_lt (Finset.mem_range.mp (hA hj))),hai⟩
    exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(i,j-i),
      Finset.mem_product.mpr ⟨hi,Finset.mem_range.mpr hij'⟩,Nat.add_sub_of_le hij⟩))
  have hex : ∀ j ∈ F, ∃ i, i ∈ S ∧ Split a h N j i := by
    intro j hj
    obtain ⟨hj,hjm,hc⟩ := Finset.mem_filter.mp hj
    obtain ⟨i,hi,hne,hs⟩ := split_exists hr hd (hp j hj hjm hc) hm hjm (Finset.mem_range.mp (hA hj)) hc
    exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi,hne⟩,hs⟩
  choose! f hf hs using hex
  have order : ∀ j ∈ F, ∀ k ∈ F, f j = f k → j % W = k % W → ¬ j < k := by
    intro j hj k hk he he' hjk
    have hsj := hs j hj
    rw [he] at hsj
    exact separate (ht j (Finset.mem_filter.mp hj).1 k (Finset.mem_filter.mp hk).1 hjk he') (Finset.mem_filter.mp hj).2.2 hjk.le hsj (hs k hk)
  have hcard : F.card ≤ S.card * W := by
    have hu : F.card ≤ (S ×ˢ range W).card := by
      refine card_le_card_of_injOn (fun j => (f j,j % W)) ?_ ?_
      · intro j hj
        exact Finset.mem_product.mpr ⟨hf j hj,Finset.mem_range.mpr (Nat.mod_lt j hw)⟩
      intro j hj k hk he
      obtain ⟨he₁,he₂⟩ := Prod.mk.inj he
      exact le_antisymm (le_of_not_gt (order k hk j hj he₁.symm he₂.symm))
        (le_of_not_gt (order j hj k hk he₁ he₂))
    simpa only [Finset.card_product,Finset.card_range] using hu
  have hbound := (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add ((Finset.card_union_le _ _).trans
      (Nat.add_le_add (le_refl _) Finset.card_image_le)) hcard))
  rw [Finset.card_range,Finset.card_product,Finset.card_range] at hbound
  change A.card ≤ m + S.card * (T+W)
  rw [Nat.mul_add]
  omega

/-- Every initial segment after a pivot has positive input density.
    Neither convergence nor a parametrisation of the support is needed. -/
theorem input_density (hr : Relation517 a P h) (hd : P.natDegree < T)
    (ht : Tilt h T W) (hw : 0 < W) (hm : a m ≠ 0) (N : ℕ) :
    N ≤ m + ((range N).filter fun i => a i ≠ 0).card * (T+W) := by
  have hh := selected_density hr hd hw hm (range N) (N := N) (by exact Finset.Subset.refl _)
    (by
      intro j _ hj hc
      exact ht.1 _ (hc m hj hm))
    (fun _ _ _ _ hjk he x y hx hy => ht.2 x y _ hx hy (spaced he hjk))
  rwa [Finset.card_range] at hh

theorem exclude_tilt {n : ℕ → ℕ} (hn : Gaps n)
    (ha : ∀ i, a i ≠ 0 ↔ i ∈ Set.range n)
    (hd : P.natDegree < T) (ht : Tilt h T W) (hw : 0 < W) :
    ¬ Relation517 a P h := by
  intro hr
  obtain ⟨K,hK⟩ := eventually_atTop.1
    (hn.2.eventually_ge_atTop (((n 0 + (T+W) + 1 : ℕ) : ℝ)))
  let k := K+1
  have hk : 0 < k := Nat.succ_pos _
  have hh := (le_div_iff₀ (by exact_mod_cast hk : (0 : ℝ) < k)).mp (hK k (by unfold k; omega))
  have hl : (n 0 + (T+W) + 1) * k ≤ n k := by exact_mod_cast hh
  have hs : ((range (n k)).filter fun i => a i ≠ 0) ⊆ (range k).image n := by
    intro i hi
    obtain ⟨hi,hne⟩ := Finset.mem_filter.mp hi
    obtain ⟨j,rfl⟩ := (ha i).mp hne
    exact Finset.mem_image.mpr ⟨j,Finset.mem_range.mpr (hn.1.lt_iff_lt.mp (Finset.mem_range.mp hi)),rfl⟩
  have hc := (Finset.card_le_card hs).trans Finset.card_image_le
  rw [Finset.card_range] at hc
  have hu := (input_density hr hd ht hw ((ha _).mpr ⟨0,rfl⟩) (n k)).trans
    (Nat.add_le_add (le_refl (n 0)) (Nat.mul_le_mul_right (T+W) hc))
  nlinarith [Nat.mul_le_mul_left (n 0) (show 1 ≤ k from hk)]


noncomputable def ratio (h : ℕ → ℂ) (s : ℕ) : ℝ := ‖h (s+1)‖ / ‖h s‖

/-- Only compare one-step ratios. Oscillations inside a window are allowed. -/
theorem tilt_of_ratios (hn : ∀ d, T ≤ d → h d ≠ 0)
    (hb : ∀ x d, T ≤ x → W ≤ d → 10 * ratio h (x+d) ≤ ratio h x) :
    Tilt h T W := by
  refine ⟨hn,?_⟩
  intro x y d hx hxy hd
  have pos : ∀ z, T ≤ z → 0 < ‖h z‖ := fun z hz => norm_pos_iff.mpr (hn z hz)
  have one : ∀ z, T ≤ z →
      10 * ‖h z‖ * ‖h (z+1+d)‖ ≤ ‖h (z+1)‖ * ‖h (z+d)‖ := by
    intro z hz
    have he := hb z d hz hd
    unfold ratio at he
    rw [← mul_div_assoc,div_le_div_iff₀ (pos _ (by omega)) (pos z hz)] at he
    rw [show z+1+d = z+d+1 by omega]
    linarith
  change x+1 ≤ y at hxy
  induction y, hxy using Nat.le_induction with
  | base => exact one x hx
  | succ y hy ih =>
    have hstep := one y (by omega)
    have hweak : ‖h y‖ * ‖h (y+1+d)‖ ≤ ‖h (y+1)‖ * ‖h (y+d)‖ := by
      nlinarith [mul_nonneg (norm_nonneg (h y)) (norm_nonneg (h (y+1+d)))]
    apply le_of_mul_le_mul_left _ (pos y (by omega))
    apply le_of_mul_le_mul_left _ (pos (y+d) (by omega))
    have he := mul_le_mul ih hweak (by positivity) (by positivity)
    linarith only [he]

/-- At arbitrarily late indices and arbitrarily large separations,
a putative Fabry multiplier must have a zero or a failure of ratio decay. -/
theorem escape_ratio {n : ℕ → ℕ} (hn : Gaps n)
    (ha : ∀ i, a i ≠ 0 ↔ i ∈ Set.range n) (hr : Relation517 a P h)
    (B : ℕ) :
    (∃ x ≥ B, h x = 0) ∨ ∃ x ≥ B, ∃ d ≥ B, ratio h x < 10 * ratio h (x+d) := by
  by_contra! hc
  apply exclude_tilt hn ha (T := P.natDegree+B+1) (W := B+1) (by omega)
    (tilt_of_ratios (fun x hx => hc.1 x (by omega))
      (fun x d hx hd => hc.2 x (by omega) d (by omega))) (by omega) hr


/-- Entire convergence alone cannot imply the separation used above. -/
theorem factorial_obstruction :
    EntireSeq Charge.facInv ∧ (∀ i, Charge.facInv i ≠ 0) ∧
      ∀ T W, ¬ Tilt Charge.facInv T W := by
  have hp : ∀ i : ℕ, 0 < (i.factorial : ℝ) :=
    fun i => by exact_mod_cast Nat.factorial_pos i
  refine ⟨Charge.facInv_entire,fun i => inv_ne_zero (by exact_mod_cast (Nat.factorial_pos i).ne'),?_⟩
  intro T W ht
  let x := T+W
  have he := ht.2 x (x+1) W (by unfold x; omega) (by omega) le_rfl
  rw [show x+1+W = x+W+1 by omega] at he
  simp only [Charge.facInv,norm_inv,Complex.norm_natCast] at he
  simp only [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one] at he
  have hx := hp x
  have hy := hp (x+W)
  field_simp at he
  have hw : (W : ℝ) ≤ x := by exact_mod_cast (show W ≤ x by unfold x; omega)
  linarith [Nat.cast_nonneg (α := ℝ) W]

end Balance

#print axioms FabryTransfer.Balance.quarter
#print axioms FabryTransfer.Balance.split_exists
#print axioms FabryTransfer.Balance.separate
#print axioms FabryTransfer.Balance.input_density
#print axioms FabryTransfer.Balance.exclude_tilt
#print axioms FabryTransfer.Balance.selected_density
#print axioms FabryTransfer.Balance.tilt_of_ratios
#print axioms FabryTransfer.Balance.escape_ratio
#print axioms FabryTransfer.Balance.factorial_obstruction

namespace Crossing

/-- After a positive starting value, zeros may be assigned either sign. -/
def Turns (N : ℕ) (f : ℕ → ℝ) (x : ℕ) : ℕ → Prop
  | 0 => True
  | k+1 => ∃ y, x < y ∧ y < N ∧ f y ≤ 0 ∧ Turns N (-f) y k

variable {f g b : ℕ → ℝ} {x y m k N : ℕ}

private theorem drop_strict (hb : ∀ j ≥ m, 0 < b j)
    (he : ∀ j, g (j+1) = b j * f (j+1) - f j)
    (hm : m ≤ x) (hx : 0 < f x) (hy : f y ≤ 0) (hxy : x < y) :
    ∃ z, x < z ∧ z ≤ y ∧ g z < 0 := by
  by_contra! h
  apply hy.not_gt
  suffices ∀ j, x ≤ j → j ≤ y → 0 < f j from this y hxy.le le_rfl
  intro j hj
  induction j, hj using Nat.le_induction with
  | base => exact fun _ => hx
  | succ j hj ih =>
    intro hle
    have hg := h (j+1) (by omega) hle
    rw [he] at hg
    exact pos_of_mul_pos_right (by linarith [ih (by omega)] : 0 < b j * f (j+1))
      (hb j (by omega)).le

private theorem drop_weak (hb : ∀ j ≥ m, 0 < b j)
    (he : ∀ j, g (j+1) = b j * f (j+1) - f j)
    (hm : m ≤ x) (hx : 0 ≤ f x) (hy : f y ≤ 0) (hxy : x < y) :
    ∃ z, x < z ∧ z ≤ y ∧ g z ≤ 0 := by
  by_contra! h
  apply hy.not_gt
  suffices ∀ j, x+1 ≤ j → j ≤ y → 0 < f j from this y hxy le_rfl
  intro j hj
  induction j, hj using Nat.le_induction with
  | base =>
    intro hle
    have hg := h (x+1) (by omega) hle
    rw [he] at hg
    exact pos_of_mul_pos_right (by linarith : 0 < b x * f (x+1)) (hb x hm).le
  | succ j hj ih =>
    intro hle
    have hg := h (j+1) (by omega) hle
    rw [he] at hg
    exact pos_of_mul_pos_right (by linarith [ih (by omega)] : 0 < b j * f (j+1))
      (hb j (by omega)).le

private theorem transfer_turns (hb : ∀ j ≥ m, 0 < b j)
    (he : ∀ j, g (j+1) = b j * f (j+1) - f j)
    (hm : m ≤ x) (hx : 0 ≤ f x) (ht : Turns N f x k) {p : ℕ} (hp : p ≤ x) :
    Turns N g p k := by
  induction k generalizing f g x p with
  | zero => simp [Turns]
  | succ k ih =>
    obtain ⟨y,hxy,hy,hfy,ht⟩ := (show ∃ y, x < y ∧ y < N ∧ f y ≤ 0 ∧ Turns N (-f) y k by
      rwa [Turns] at ht)
    obtain ⟨z,hz,hzy,hgz⟩ := drop_weak hb he hm hx hfy hxy
    rw [Turns]
    refine ⟨z,by omega,by omega,hgz,ih (f := -f) (g := -g) ?_ (by omega : m ≤ y)
      (by simpa using hfy) ht hzy⟩
    intro j
    simp only [Pi.neg_apply,he]
    ring

/-- A triangular family with ordered real nodes. Row elimination
annihilates the first column and rescales every other column. -/
def Ladder (u : ℕ → ℝ) (v : ℕ → ℕ → ℝ) : Prop :=
  StrictMono u ∧ (∀ i j, j < i → v i j = 0) ∧
    ∀ i j, v i j = (u (j+1) - u i) * v i (j+1)

theorem turn_bound {u : ℕ → ℝ} {v : ℕ → ℕ → ℝ} (hv : Ladder u v) (S : Finset ℕ)
    (hx : 0 < ∑ i ∈ S, v i x) (ht : Turns N (fun j => ∑ i ∈ S, v i j) x k) :
    k < S.card := by
  induction k generalizing S v x with
  | zero =>
    by_contra! h
    rw [Finset.card_eq_zero.mp (by omega : S.card = 0),Finset.sum_empty] at hx
    exact lt_irrefl _ hx
  | succ k ih =>
    obtain ⟨i,hi,hi'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx.ne'
    have hn : S.Nonempty := ⟨i,hi⟩
    let q := S.min' hn
    have hq : q ∈ S := S.min'_mem hn
    have hqx : q ≤ x := (S.min'_le _ hi).trans (le_of_not_gt fun h => hi' (hv.2.1 i x h))
    let w := fun i j => (u i - u q) * v i j
    have hw : Ladder u w := by
      refine ⟨hv.1,fun l j hj => by simp [w,hv.2.1 l j hj],?_⟩
      intro l j
      unfold w
      rw [hv.2.2 l j]
      ring
    let b := fun j => u (j+1) - u q
    have hb : ∀ j ≥ q, 0 < b j := fun j hj => sub_pos.mpr (hv.1 (by omega))
    let f := fun j => ∑ l ∈ S, v l j
    let g := fun j => ∑ l ∈ S.erase q, w l j
    have he : ∀ j, g (j+1) = b j * f (j+1) - f j := by
      intro j
      have hz := Finset.sum_erase_add S (fun l => w l (j+1)) hq
      rw [show w q (j+1) = 0 by simp [w],add_zero] at hz
      unfold g f
      rw [hz,Finset.mul_sum,← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun l _ => ?_
      unfold w b
      rw [hv.2.2 l j]
      ring
    rw [Turns] at ht
    obtain ⟨y,hxy,_,hfy,ht⟩ := ht
    obtain ⟨z,_,hzy,hgz⟩ := drop_strict hb he hqx hx hfy hxy
    have hh := transfer_turns (f := -f) (g := -g) hb (by
      intro j
      simp only [Pi.neg_apply,he]
      ring) (by omega : q ≤ y) (by simpa [f] using hfy) ht hzy
    have hw' : Ladder u (fun i j => -w i j) := by
      refine ⟨hw.1,fun i j hj => by simp [hw.2.1 i j hj],?_⟩
      intro l j
      simp only [hw.2.2 l j,mul_neg]
    have hk := ih hw' (S.erase q) (x := z) (by
      rw [Finset.sum_neg_distrib]
      exact neg_pos.mpr hgz) (by
      have heq : -g = (fun j => ∑ l ∈ S.erase q, -w l j) := by
        funext j
        simp only [Pi.neg_apply,g,Finset.sum_neg_distrib]
      rwa [← heq])
    rw [Finset.card_erase_of_mem hq] at hk
    omega


private theorem turns_of_zeros (Z : Finset ℕ)
    (hz : ∀ j ∈ Z, x < j ∧ j < N ∧ f j = 0) : Turns N f x Z.card := by
  induction Z using Finset.strongInductionOn generalizing x f with
  | _ Z ih =>
    by_cases hn : Z.Nonempty
    · let y := Z.min' hn
      have hy : y ∈ Z := Z.min'_mem hn
      obtain ⟨hxy,hyN,hfy⟩ := hz y hy
      have ht : Turns N (-f) y (Z.erase y).card := by
        apply ih _ (Finset.erase_ssubset hy)
        intro j hj
        obtain ⟨hne,hj⟩ := Finset.mem_erase.mp hj
        exact ⟨lt_of_le_of_ne (Z.min'_le j hj) (Ne.symm hne),(hz j hj).2.1,
          by simp [(hz j hj).2.2]⟩
      rw [← Finset.card_erase_add_one hy,Turns]
      exact ⟨y,hxy,hyN,hfy.le,ht⟩
    simp [Finset.not_nonempty_iff_eq_empty.mp hn,Turns]

theorem zero_bound {u : ℕ → ℝ} {v : ℕ → ℕ → ℝ} (hv : Ladder u v)
    (S Z : Finset ℕ) (hx : 0 < ∑ i ∈ S, v i x)
    (hz : ∀ j ∈ Z, x < j ∧ j < N ∧ ∑ i ∈ S, v i j = 0) : Z.card < S.card :=
  turn_bound hv S hx (turns_of_zeros Z hz)

noncomputable def col (w : ℕ → ℝ) (i j : ℕ) : ℝ :=
  if i ≤ j then w i / ((j-i).factorial : ℝ) else 0

theorem factorial_ladder (w : ℕ → ℝ) : Ladder (fun i => (i : ℝ)) (col w) := by
  refine ⟨fun i j hij => by change (i : ℝ) < j; exact_mod_cast hij,fun i j hj => by simp [col,hj.not_ge],?_⟩
  intro i j
  by_cases hij : i ≤ j
  · rw [col,col,ite_eq_left hij,ite_eq_left (by omega : i ≤ j+1),
      show j+1-i = j-i+1 by omega,Nat.factorial_succ,Nat.cast_mul,
      ← Nat.cast_sub (by omega : i ≤ j+1),show j+1-i = j-i+1 by omega]
    have hn : (0 : ℝ) < ↑(j-i+1 : ℕ) := by positivity
    field_simp
  by_cases he : i = j+1
  · subst i
    simp [col]
  simp [col,hij,show ¬ i ≤ j+1 by omega]

open Balance

variable {a h : ℕ → ℂ} {P : ℂ[X]} {T : ℕ} {c b₀ : ℂ}

def ExpTail (h : ℕ → ℂ) (T : ℕ) (c b₀ : ℂ) : Prop :=
  c ≠ 0 ∧ b₀ ≠ 0 ∧ ∀ d ≥ T, h d = c * b₀^d * Charge.facInv d

noncomputable def expCoeff (c b₀ : ℂ) (i : ℕ) := c * b₀^i * Charge.facInv i

private theorem project_zero (ht : ExpTail h 0 c b₀) {j : ℕ} (hj : j < N)
    (hv : Conv a h j = 0) (z : ℂ) :
    ∑ i ∈ (range N).filter (fun i => a i ≠ 0), col (fun i => (z*a i / b₀^i).re) i j = 0 := by
  have he : ∑ i ∈ range N, cell a h j i = 0 := by
    rw [← Finset.sum_subset (Finset.range_mono (show j+1 ≤ N by omega)) (f := cell a h j)
      (by intro i _ hi; simp only [Finset.mem_range] at hi; simp [cell,show ¬ i ≤ j by omega]),← hv]
    unfold Conv
    exact Finset.sum_congr rfl fun i hi => ite_eq_left (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
  have hz : ∑ i ∈ range N, (z / (c*b₀^j) * cell a h j i).re = 0 := by
    rw [← Complex.re_sum,← Finset.mul_sum,he,mul_zero,Complex.zero_re]
  rw [Finset.sum_filter]
  refine Eq.trans (Finset.sum_congr rfl ?_) hz
  intro i _
  by_cases hn : a i = 0
  · simp [hn,cell]
  by_cases hi : i ≤ j
  · simp only [ite_eq_left hn,cell,ite_eq_left hi,col,ht.2.2 _ (Nat.zero_le _)]
    have eq : z / (c*b₀^j) * (a i * (c*b₀^(j-i) * Charge.facInv (j-i))) =
        (z*a i / b₀^i) * (((j-i).factorial : ℂ)⁻¹) := by
      have h₁ := ht.1
      have h₂ := ht.2.1
      unfold Charge.facInv
      rw [show b₀^j = b₀^i * b₀^(j-i) by rw [← pow_add,Nat.add_sub_of_le hi]]
      field_simp
    rw [eq]
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.mul_re,
      Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,div_eq_mul_inv]
  simp [col,cell,hi]


/-- Sharp prefix uncertainty for multiplication by a scaled exponential.
No convergence, gap or recurrence assumptions. -/
theorem uncertainty (hc : c ≠ 0) (hb : b₀ ≠ 0)
    (hm : Spine.Pivot a m) (hmN : m < N) :
    N < m + ((range N).filter fun i => a i ≠ 0).card +
      ((range N).filter fun j => Conv a (expCoeff c b₀) j ≠ 0).card := by
  classical
  let S := (range N).filter fun i => a i ≠ 0
  let g := Conv a (expCoeff c b₀)
  let F := (range N).filter fun j => m ≤ j ∧ g j = 0
  let U := (range N).filter fun j => g j ≠ 0
  have ht : ExpTail (expCoeff c b₀) 0 c b₀ := ⟨hc,hb,fun _ _ => rfl⟩
  let z := b₀^m / a m
  let w := fun i => (z*a i / b₀^i).re
  have hp : 0 < ∑ i ∈ S, col w i m := by
    rw [Finset.sum_eq_single_of_mem m (show m ∈ S from Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr hmN,hm.1⟩)]
    · have hz : z*a m / b₀^m = 1 := by
        unfold z
        rw [div_mul_cancel₀ _ hm.1,div_self (pow_ne_zero _ ht.2.1)]
      simp [col,w,hz]
    intro i hi hne
    have hmi : ¬ i ≤ m := by
      intro hle
      exact (Finset.mem_filter.mp hi).2 (hm.2 i (lt_of_le_of_ne hle hne))
    simp [col,hmi]
  have hf : F.card < S.card := by
    apply zero_bound (N := N) (factorial_ladder w) S F hp
    intro j hj
    obtain ⟨hj,hmj,hc⟩ := Finset.mem_filter.mp hj
    have he := project_zero (a := a) ht (Finset.mem_range.mp hj) hc z
    have hne : m ≠ j := by
      intro e
      subst j
      exact hp.ne' he
    exact ⟨lt_of_le_of_ne hmj hne,Finset.mem_range.mp hj,he⟩
  have sub : range N ⊆ range m ∪ F ∪ U := by
    intro j hj
    by_cases h0 : g j = 0
    · apply Finset.mem_union_left
      rcases lt_or_ge j m with h'|h'
      · exact Finset.mem_union_left _ (Finset.mem_range.mpr h')
      exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hj,h',h0⟩)
    exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hj,h0⟩)
  have hh := (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add (Finset.card_union_le _ _) (le_refl U.card)))
  rw [Finset.card_range,Finset.card_range] at hh
  change N < m + S.card + U.card
  omega

/-- Every departure from an exponential template is charged at its own shift.
Overlapping translates are paid only once. -/
theorem defect_cover (hr : Relation517 a P h) (hc : c ≠ 0) (hb : b₀ ≠ 0)
    (hm : Spine.Pivot a m) (hmN : m < N) (E : Finset ℕ)
    (he : ∀ d < N, d ∉ E → P.coeff d = 0 ∧ h d = expCoeff c b₀ d) :
    let S := (range N).filter fun i => a i ≠ 0
    N < m + S.card + (((S ×ˢ E).image fun p => p.1+p.2) ∩ range N).card := by
  classical
  intro S
  apply lt_of_lt_of_le (uncertainty hc hb hm hmN)
  refine Nat.add_le_add (le_refl _) (Finset.card_le_card ?_)
  intro j hj
  obtain ⟨hj,hne⟩ := Finset.mem_filter.mp hj
  refine Finset.mem_inter.mpr ⟨?_,hj⟩
  by_contra hn
  have clean : ∀ i ≤ j, a i ≠ 0 → P.coeff (j-i) = 0 ∧ h (j-i) = expCoeff c b₀ (j-i) := by
    intro i hi hai
    have hjN := Finset.mem_range.mp hj
    apply he _ (by omega)
    intro hd
    have hs : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hai⟩
    exact hn (Finset.mem_image.mpr ⟨(i,j-i),Finset.mem_product.mpr ⟨hs,hd⟩,Nat.add_sub_of_le hi⟩)
  apply hne
  calc
    _ = Conv a h j := by
      refine Finset.sum_congr rfl fun i hi => ?_
      by_cases hai : a i = 0
      · simp [hai]
      rw [(clean i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) hai).2]
    _ = 0 := by
      rw [← hr]
      refine Finset.sum_eq_zero fun i hi => ?_
      by_cases hai : a i = 0
      · simp [hai]
      rw [(clean i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) hai).1,mul_zero]

theorem exp_density (hr : Relation517 a P h) (hd : P.natDegree < T)
    (ht : ExpTail h T c b₀) (hm : Spine.Pivot a m) (N : ℕ) :
    N ≤ m + ((range N).filter fun i => a i ≠ 0).card * (T+1) := by
  by_cases hmN : N ≤ m
  · omega
  let S := (range N).filter fun i => a i ≠ 0
  have hl := defect_cover hr ht.1 ht.2.1 hm (lt_of_not_ge hmN) (range T) (by
    intro d _ h
    have hd' : T ≤ d := le_of_not_gt (mt Finset.mem_range.mpr h)
    exact ⟨coeff_eq_zero_of_natDegree_lt (hd.trans_le hd'),ht.2.2 d hd'⟩)
  have hs : (((S ×ˢ range T).image fun p => p.1+p.2) ∩ range N) ⊆
      ((S ×ˢ range T).image fun p => p.1+p.2) := Finset.inter_subset_left
  have hu := (Finset.card_le_card hs).trans Finset.card_image_le
  rw [Finset.card_product,Finset.card_range] at hu
  change N < m + S.card + (((S ×ˢ range T).image fun p => p.1+p.2) ∩ range N).card at hl
  change N ≤ m + S.card * (T+1)
  rw [Nat.mul_add,Nat.mul_one]
  omega

theorem exclude_exp_tail {n : ℕ → ℕ} (hn : Gaps n)
    (ha : ∀ i, a i ≠ 0 ↔ i ∈ Set.range n)
    (hd : P.natDegree < T) (ht : ExpTail h T c b₀) :
    ¬ Relation517 a P h := by
  intro hr
  obtain ⟨K,hK⟩ := eventually_atTop.1
    (hn.2.eventually_ge_atTop (((n 0 + (T+1) + 1 : ℕ) : ℝ)))
  let k := K+1
  have hk : 0 < k := Nat.succ_pos _
  have hh := (le_div_iff₀ (by exact_mod_cast hk : (0 : ℝ) < k)).mp (hK k (by unfold k; omega))
  have hl : (n 0 + (T+1) + 1) * k ≤ n k := by exact_mod_cast hh
  have hs : ((range (n k)).filter fun i => a i ≠ 0) ⊆ (range k).image n := by
    intro i hi
    obtain ⟨hi,hne⟩ := Finset.mem_filter.mp hi
    obtain ⟨j,rfl⟩ := (ha i).mp hne
    exact Finset.mem_image.mpr ⟨j,Finset.mem_range.mpr (hn.1.lt_iff_lt.mp (Finset.mem_range.mp hi)),rfl⟩
  have hc := (Finset.card_le_card hs).trans Finset.card_image_le
  rw [Finset.card_range] at hc
  have hm : Spine.Pivot a (n 0) := by
    refine ⟨(ha _).mpr ⟨0,rfl⟩,?_⟩
    intro l hl
    by_contra hne
    obtain ⟨j,rfl⟩ := (ha l).mp hne
    exact hl.not_ge (hn.1.monotone (Nat.zero_le j))
  have hu := (exp_density hr hd ht hm (n k)).trans
    (Nat.add_le_add (le_refl (n 0)) (Nat.mul_le_mul_right (T+1) hc))
  nlinarith [Nat.mul_le_mul_left (n 0) (show 1 ≤ k from hk)]




/-- Prescribe which side is occupied at every positive index. -/
noncomputable def weave (c b₀ : ℂ) (p : ℕ → Prop) [DecidablePred p] (j : ℕ) : ℂ :=
  if j = 0 then 1 else if p j then
    -(∑ i ∈ (range j).attach, weave c b₀ p i.val * expCoeff c b₀ (j-i.val)) / c
  else 0
termination_by j
decreasing_by exact Finset.mem_range.mp i.property

theorem sharp (hc : c ≠ 0) (hb : b₀ ≠ 0) (p : ℕ → Prop) :
    ∃ a : ℕ → ℂ, a 0 = 1 ∧ ∀ j, 0 < j →
      (a j ≠ 0 ↔ p j) ∧ (Conv a (expCoeff c b₀) j ≠ 0 ↔ ¬ p j) := by
  classical
  let a := weave c b₀ p
  let g := Conv a (expCoeff c b₀)
  have h0 : a 0 = 1 := by unfold a; rw [weave,ite_eq_left rfl]
  have hm : Spine.Pivot a 0 := ⟨by simp [h0],fun i hi => by omega⟩
  have hz : ∀ j, 0 < j → (p j → g j = 0) ∧ (¬p j → a j = 0) := by
    intro j hj
    have ha : a j = if p j then -(∑ i ∈ range j, a i * expCoeff c b₀ (j-i)) / c else 0 := by
      conv_lhs => unfold a; rw [weave,ite_eq_right hj.ne']
      rw [← Finset.sum_attach (range j) (fun i => a i * expCoeff c b₀ (j-i))]
    constructor
    · intro h
      unfold g Conv
      rw [Finset.sum_range_succ,ha,ite_eq_left h,Nat.sub_self,
        show expCoeff c b₀ 0 = c by simp [expCoeff,Charge.facInv],div_mul_cancel₀ _ hc,add_neg_cancel]
    intro h
    rw [ha,ite_eq_right h]
  refine ⟨a,h0,?_⟩
  intro j hj
  have hne : a j ≠ 0 ∨ g j ≠ 0 := by
    by_contra! h
    let S := (range (j+1)).filter fun i => a i ≠ 0
    let U := (range (j+1)).filter fun i => g i ≠ 0
    have hu : j+1 < 0 + S.card + U.card := uncertainty hc hb hm (by omega : 0 < j+1)
    have hi : S ∩ U ⊆ ({0} : Finset ℕ) := by
      intro i hi
      obtain ⟨ha,hg⟩ := Finset.mem_inter.mp hi
      apply Finset.mem_singleton.mpr
      by_contra hn
      have hh := hz i (Nat.pos_of_ne_zero hn)
      by_cases hp : p i
      · exact (Finset.mem_filter.mp hg).2 (hh.1 hp)
      exact (Finset.mem_filter.mp ha).2 (hh.2 hp)
    have hv : S ∪ U ⊆ range j := by
      intro i hi
      apply Finset.mem_range.mpr
      rcases Finset.mem_union.mp hi with hs|hs
      · obtain ⟨hi,hne⟩ := Finset.mem_filter.mp hs
        exact lt_of_le_of_ne (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
          (fun e => hne (e.symm ▸ h.1))
      obtain ⟨hi,hne⟩ := Finset.mem_filter.mp hs
      exact lt_of_le_of_ne (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
        (fun e => hne (e.symm ▸ h.2))
    have h₁ := Finset.card_le_card hi
    have h₂ := Finset.card_le_card hv
    rw [Finset.card_singleton] at h₁
    rw [Finset.card_range] at h₂
    have := Finset.card_union_add_card_inter S U
    omega
  change (a j ≠ 0 ↔ p j) ∧ (g j ≠ 0 ↔ ¬p j)
  have := hz j hj
  tauto

end Crossing

#print axioms FabryTransfer.Crossing.turn_bound
#print axioms FabryTransfer.Crossing.zero_bound
#print axioms FabryTransfer.Crossing.factorial_ladder
#print axioms FabryTransfer.Crossing.uncertainty
#print axioms FabryTransfer.Crossing.defect_cover
#print axioms FabryTransfer.Crossing.exp_density
#print axioms FabryTransfer.Crossing.exclude_exp_tail
#print axioms FabryTransfer.Crossing.sharp
end FabryTransfer
#print axioms FabryTransfer.Charge.strip_identity
#print axioms FabryTransfer.Charge.unique_charge
#print axioms FabryTransfer.Charge.simultaneous
#print axioms FabryTransfer.explicit_escape
#print axioms FabryTransfer.unbounded_escape
#print axioms FabryTransfer.delay_one
#print axioms FabryTransfer.two_gap_identity
#print axioms FabryTransfer.response_tail
#print axioms FabryTransfer.one_sided_exact
#print axioms FabryTransfer.distant_opposition
#print axioms FabryTransfer.infinite_symbol
#print axioms FabryTransfer.gap_dual
#print axioms FabryTransfer.main_iff_noRelation
#print axioms FabryTransfer.finite_zeros_iff_relation
#print axioms FabryTransfer.no_polynomial_rhs
#print axioms FabryTransfer.operator_fabry
#print axioms FabryTransfer.operator_rational
#print axioms FabryTransfer.rational_target
#print axioms FabryTransfer.output_gaps
#print axioms FabryTransfer.transfer
#print axioms FabryTransfer.dilation
