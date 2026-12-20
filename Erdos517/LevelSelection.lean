module
public import Mathlib.Data.Nat.Nth
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp

public section
noncomputable section
open Finset Filter Real
namespace Erdos517.Significant

/-- Positive radial increments have divergent total on good levels. -/
theorem good_levels (t : ℕ → ℝ) (ht : Tendsto t atTop atTop) (inc : StrictMono t)
    (K : ℕ) :
    let δ := fun i => t (i+1) - t i
    ∀ C : ℝ, ∃ I : Finset ℕ, C < ∑ i ∈ I, δ i ∧
      ∀ i ∈ I, K ≤ i ∧ ((i:ℝ)^2)⁻¹ ≤ δ i ∧ δ (i-1) ≤ 2*δ i := by
  classical
  intro δ C
  let g := fun i => K ≤ i ∧ ((i:ℝ)^2)⁻¹ ≤ δ i ∧ δ (i-1) ≤ 2*δ i
  have pos (i) : 0 ≤ δ i := sub_nonneg.mpr (inc.monotone (Nat.le_succ i))
  let f := fun i : ℕ => ((i:ℝ)^2)⁻¹
  have hs : Summable f := Real.summable_nat_pow_inv.mpr (by decide)
  obtain ⟨N,hN⟩ := (ht.eventually (eventually_gt_atTop
    (t 0 + 2*(C + (∑' i, f i) + (∑ i ∈ range K, δ i)) + δ 0))).exists
  refine ⟨(range N).filter g, ?_, fun _ h => (mem_filter.mp h).2⟩
  have b (i : ℕ) : δ i ≤ (if g i then δ i else 0) + f i +
      (if i < K then δ i else 0) + δ (i-1)/2 := by
    have fp : 0 ≤ f i := by unfold f; positivity
    by_cases a : g i
    · rw [ite_eq_left a]; split <;> linarith [pos i,pos (i-1)]
    rw [ite_eq_right a]
    split
    · linarith [pos (i-1)]
    next h =>
      by_contra! e
      exact a ⟨by omega,show f i ≤ δ i by linarith [pos (i-1)], by linarith⟩
  have bound := sum_le_sum (s := range N) fun i _ => b i
  simp only [sum_add_distrib, div_eq_mul_inv, ← sum_mul] at bound
  rw [← sum_filter, ← sum_filter] at bound
  have shift : ∑ i ∈ range N, δ (i-1) ≤ (∑ i ∈ range N, δ i) + δ 0 := by
    refine (sum_le_sum_of_subset_of_nonneg (range_mono (Nat.le_succ N))
      (fun _ _ _ => pos _)).trans ?_
    rw [sum_range_succ']
    simp
  have cut : (∑ i ∈ (range N).filter (· < K), δ i) ≤ ∑ i ∈ range K, δ i :=
    sum_le_sum_of_subset_of_nonneg (fun i hi => mem_range.mpr (mem_filter.mp hi).2)
      (fun i _ _ => pos i)
  have e : ∑ i ∈ range N, δ i = t N - t 0 := sum_range_sub t N
  linarith [hs.sum_le_tsum (range N) (fun i _ => by unfold f; positivity)]

/-- Keep one last level per unit logarithmic bin. -/
theorem thin (m : ℕ → ℕ) (y : ℕ → ℝ) (good : ℕ → Prop)
    (ym : Tendsto (fun i => log (m i)) atTop atTop)
    (mp : ∀ i, 0 < m i)
    (C : ℝ) (cp : 0 < C)
    (cap : ∀ i, good i → y i ≤ C * 2^i / m i)
    (mass : ∀ B : ℝ, ∃ I : Finset ℕ, B < ∑ i ∈ I, y i ∧ ∀ i ∈ I, good i) :
    ∃ r : ℕ → ℕ, (∀ i, good (r i)) ∧
      (∀ i k : ℕ, i ≤ k → (k:ℝ)-i < log (m (r k)) - log (m (r i)) + 1) ∧
      ∀ B : ℝ, ∃ I : Finset ℕ, B < ∑ i ∈ I, C * 2^(r i) / (m (r i):ℝ) := by
  classical
  let bin := fun i => ⌊log (m i)⌋₊
  let D := fun q => ∃ i, good i ∧ bin i = q
  have rise : Tendsto bin atTop atTop := tendsto_nat_floor_atTop.comp ym
  have inf : (Set.ofPred D).Infinite := by
    apply Set.infinite_of_forall_exists_gt
    intro q
    obtain ⟨k,hk⟩ := eventually_atTop.1 (rise.eventually (eventually_gt_atTop q))
    obtain ⟨I,b,h⟩ := mass (∑ i ∈ range k, |y i|)
    by_cases he : ∃ i ∈ I, k ≤ i
    · obtain ⟨i,hi,l⟩ := he
      exact ⟨bin i,show D (bin i) from ⟨i,h i hi,rfl⟩,hk i l⟩
    push Not at he
    exact False.elim (b.not_ge ((sum_le_sum fun i _ => le_abs_self (y i)).trans
      (sum_le_sum_of_subset_of_nonneg (fun i hi => mem_range.mpr (he i hi))
        (fun i _ _ => abs_nonneg _))))
  have ex (j : ℕ) : ∃ i, good i ∧ bin i = Nat.nth D j ∧
      ∀ k, good k → bin k = Nat.nth D j → k ≤ i := by
    obtain ⟨k,hk⟩ := eventually_atTop.1 (rise.eventually (eventually_gt_atTop (Nat.nth D j)))
    have sub (i) (hi : bin i = Nat.nth D j) : i < k := by
      by_contra! he
      exact (hk i he).ne' hi
    let s := (range k).filter fun i => good i ∧ bin i = Nat.nth D j
    obtain ⟨i,gi,bi⟩ := Nat.nth_mem_of_infinite inf j
    have ne : s.Nonempty := ⟨i,mem_filter.mpr ⟨mem_range.mpr (sub i bi),gi,bi⟩⟩
    exact ⟨s.max' ne,(mem_filter.mp (s.max'_mem ne)).2.1,(mem_filter.mp (s.max'_mem ne)).2.2,
      fun l gl bl => s.le_max' _ (mem_filter.mpr ⟨mem_range.mpr (sub l bl),gl,bl⟩)⟩
  choose r gr br last using ex
  have pos (i) : (0:ℝ) < m i := by exact_mod_cast mp i
  have fl (i) : (bin i:ℝ) ≤ log (m i) :=
    Nat.floor_le (log_nonneg (by exact_mod_cast mp i : (1:ℝ) ≤ m i))
  have fr (i) : log (m i) < (bin i:ℝ) + 1 := Nat.lt_floor_add_one _
  refine ⟨r,gr,?_,?_⟩
  · intro i k ik
    have u := (Nat.nth_strictMono inf).add_le_nat (k-i) i
    rw [Nat.sub_add_cancel ik, ← br i, ← br k] at u
    have a : (k:ℝ)+bin (r i) ≤ bin (r k)+(i:ℝ) := by
      exact_mod_cast (show k+bin (r i) ≤ bin (r k)+i by omega)
    linarith [fl (r k), fr (r i)]
  intro B
  obtain ⟨I,large,gi⟩ := mass ((2*exp 1)*B)
  let idx := fun i => Nat.count D (bin i)
  let J := I.image idx
  refine ⟨J, (mul_lt_mul_iff_right₀ (by positivity : 0 < 2*exp 1)).mp (large.trans_le ?_)⟩
  rw [← sum_fiberwise_of_maps_to (show ∀ i ∈ I, idx i ∈ J from
    fun i hi => mem_image_of_mem _ hi) y, mul_sum]
  refine sum_le_sum fun j _ => ?_
  let A := I.filter (fun i => idx i = j)
  have same (i) (hi : i ∈ A) : bin i = Nat.nth D j := by
    obtain ⟨h,e⟩ := mem_filter.mp hi
    rw [← e]
    exact (Nat.nth_count (show D (bin i) from ⟨i, gi i h,rfl⟩)).symm
  have sub : A ⊆ range (r j + 1) := fun i hi => mem_range.mpr (Nat.lt_succ_of_le
    (last j i (gi i (mem_filter.mp hi).1) (same i hi)))
  let b : ℝ := C * exp 1 / m (r j)
  calc
    _ ≤ ∑ i ∈ A, b * 2^i := by
      refine sum_le_sum fun i hi => (cap i (gi i (mem_filter.mp hi).1)).trans ?_
      have l := fr (r j)
      rw [br j, ← same i hi] at l
      have l' : log (m (r j)) ≤ log (m i) + 1 := by linarith [fl i]
      have a := exp_le_exp.mpr l'
      rw [exp_log (pos _), exp_add, exp_log (pos _)] at a
      unfold b
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (pos _) (pos _)]
      nlinarith [mul_le_mul_of_nonneg_left a (by positivity : 0 ≤ C * 2^i)]
    _ ≤ ∑ i ∈ range (r j+1), b * 2^i :=
      sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => by unfold b; positivity)
    _ ≤ _ := by
      rw [← mul_sum]
      have g := geom_sum_mul (2:ℝ) (r j+1)
      rw [show (2:ℝ)-1=1 by norm_num, mul_one, pow_succ] at g
      rw [g]
      unfold b
      have z := pos (r j)
      field_simp
      nlinarith [exp_pos 1]

#print axioms thin
end Erdos517.Significant
