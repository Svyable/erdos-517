module
public import Mathlib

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
  have hc := (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add (Nat.le_refl _) card_image_le))
  rw [card_image_of_injective _ hm.injective, card_product, card_range, card_range,
    card_range, card_range] at hc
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
  have hr : (n k : ℝ) ≤ m j := by exact_mod_cast rank_bound hn.1 hm hs j k (by omega)
  have hj' : (j : ℝ) ≤ (M + 2 * (C : ℝ)) * k := by
    have hh : j ≤ (M + 2*C)*k := by
      rw [Nat.add_mul, Nat.mul_comm M, Nat.mul_comm (2*C), ← Nat.mul_assoc]
      rw [Nat.add_mul, Nat.one_mul] at hlt
      nlinarith [Nat.mul_le_mul_right M (show 1 ≤ k by omega), Nat.mul_le_mul_right C (show 1 ≤ k by omega)]
    exact_mod_cast hh
  have hpos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hjpos : (0 : ℝ) < j := by
    exact_mod_cast (show 0 < j by have := Nat.mul_pos (Nat.succ_pos N) hC; omega)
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
    have hkn := hn.1.id_le k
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

end FabryTransfer
#print axioms FabryTransfer.output_gaps
#print axioms FabryTransfer.transfer
#print axioms FabryTransfer.dilation
