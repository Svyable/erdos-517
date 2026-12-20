import Erdos517.LargeCoefficients
import Erdos517.Rectangles

open Real Filter Finset Erdos517.Rectangles
namespace Erdos517.Significant

lemma weighted_size {n : ℕ → ℕ} (hn : StrictMono n) (large : ∀ i, 3 ≤ n i)
    (L M : ℕ) (bound : ∀ k d, (pairs n L k d).card ≤ M) :
    Summable (fun k => weight (n k) / (n k:ℝ)) := by
  let C := (4:ℝ)*M+1
  have cp : 0 < C := by unfold C; positivity
  apply (summable_nat_add_iff (2*L+2)).mp
  apply (summable_nat_add_iff 1).mp
  have hs := (summable_nat_add_iff 1).mpr
    (Real.summable_one_div_nat_rpow.mpr (by norm_num : (1:ℝ) < 3/2))
  refine Summable.of_nonneg_of_le (fun i => div_nonneg
    (le_trans zero_le_one (le_max_left _ _)) (Nat.cast_nonneg _)) ?_
    (hs.mul_left (4*C^(3/4:ℝ)))
  intro i
  let k := i+1
  let x := (n (k+(2*L+2)):ℝ)
  have x3 : 3 ≤ x := by unfold x; exact_mod_cast large _
  have xp : 0 < x := by linarith
  have kp : (0:ℝ) < k := by unfold k; positivity
  have b : (k:ℝ)^2 ≤ C*x := by
    have s : (k:ℝ)^2 ≤ 4*M*x := by unfold x; exact_mod_cast size hn L k M (bound k)
    unfold C; linarith
  have v := Real.rpow_le_rpow (by positivity : (0:ℝ) ≤ (k:ℝ)^2) b
    (by norm_num : (0:ℝ) ≤ 3/4)
  rw [← Real.rpow_natCast_mul kp.le,Real.mul_rpow cp.le xp.le,
    show ((2:ℕ):ℝ)*(3/4) = 3/2 by norm_num] at v
  have w : weight (n (k+(2*L+2))) ≤ 4*x^(1/4:ℝ) := by
    have l := Real.log_pos (show 1 < x by linarith)
    have u := Real.log_le_rpow_div xp.le (by norm_num : (0:ℝ) < 1/4)
    change max 1 (log (log x)) ≤ _
    have v1 : 1 ≤ x^(1/4:ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
    exact max_le (by linarith) (by linarith [log_le_sub_one_of_pos l])
  change weight (n (k+(2*L+2))) / x ≤ 4*C^(3/4:ℝ)*(1/(k:ℝ)^(3/2:ℝ))
  rw [← mul_div_assoc, mul_one, div_le_div_iff₀ xp (by positivity)]
  refine (mul_le_mul w v (by positivity) (by positivity)).trans ?_
  rw [show 4*x^(1/4:ℝ)*(C^(3/4:ℝ)*x^(3/4:ℝ)) =
      4*C^(3/4:ℝ)*(x^(1/4:ℝ)*x^(3/4:ℝ)) by ring,
    ← Real.rpow_add xp, show (1:ℝ)/4+3/4 = 1 by norm_num, Real.rpow_one]

open scoped Classical in
theorem large_ratios {a : ℕ → ℂ} {ε : ℝ}
    (h : ¬ Summable (fun j => if Large a ε j then log (log j) / (j:ℝ) else 0))
    (L m : ℕ) :
    let n := Nat.nth (Large a ε)
    StrictMono n ∧ (∀ i, Large a ε (n i)) ∧
    ∃ k d, L < d ∧ m^2 < (pairs n L k d).card ∧
      (m < ((pairs n L k d).image (ratio (a ∘ n))).card ∨
       m < ((pairs n L k d).image (eulerRatio n (a ∘ n))).card) := by
  classical
  intro n
  have inf : (Set.ofPred (Large a ε)).Infinite := by
    intro fin
    apply h
    apply summable_of_ne_finset_zero (s := fin.toFinset)
    intro j hj
    exact ite_eq_right (fun u => hj (fin.mem_toFinset.mpr u))
  have hn : StrictMono n := Nat.nth_strictMono inf
  have hl : ∀ j, Large a ε (n j) := Nat.nth_mem_of_infinite inf
  have ha : ∀ i, (a ∘ n) i ≠ 0 := fun i =>
    norm_pos_iff.mp ((exp_pos _).trans_le (hl i).2)
  refine ⟨hn,hl,?_⟩
  obtain ⟨k,d,huge⟩ : ∃ k d, m^2 < (pairs n L k d).card := by
    by_contra! small
    have s := weighted_size hn (fun i => (hl i).1) L (m^2) small
    apply h
    refine (hn.injective.summable_iff ?_).mp ?_
    · intro j hj
      exact ite_eq_right (fun u => hj (Nat.subset_range_nth u))
    · refine (summable_congr_atTop ?_).mp s
      have lim : Tendsto (fun j : ℕ => log (log (n j))) atTop atTop :=
        Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp
          (tendsto_natCast_atTop_atTop.comp hn.tendsto_atTop))
      filter_upwards [lim.eventually (eventually_ge_atTop 1)] with j hj
      simp only [Function.comp_apply, ite_eq_left (hl j), weight, max_eq_right
        (show 1 ≤ log (log (n j)) from hj)]
  let S := pairs n L k d
  obtain ⟨p, hp⟩ := card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) huge)
  obtain ⟨bp, dp⟩ := mem_filter.mp hp
  have b := bounds bp
  have step : p.1 + L < p.2 := by omega
  have dist : n p.1 + L ≤ n (p.1 + L) := by
    simpa only [add_comm L] using hn.add_le_nat L p.1
  have h := hn step
  unfold diff at dp
  refine ⟨k, d, by omega, huge, ?_⟩
  have hcard : S.card ≤ (S.image (ratio (a ∘ n))).card * (S.image (eulerRatio n (a ∘ n))).card := by
    rw [← card_product]
    exact card_le_card_of_injOn _ (fun p hp => mem_product.mpr
      ⟨mem_image_of_mem _ hp, mem_image_of_mem _ hp⟩) (joint_injective hn ha L k d)
  by_contra! small
  exact huge.not_ge (hcard.trans (by rw [sq]; exact Nat.mul_le_mul small.1 small.2))
#print axioms large_ratios

/-- For every threshold and arbitrarily late in the filtered sequence,
one shift has many disjoint pairs with diverse ratios in at least one channel. -/
theorem finite_forces_large_ratios {s : ℕ → ℕ} {b : ℕ → ℂ} {f : ℂ → ℂ}
    (hs : HasFabryGaps s) (ha : ∀ i, b i ≠ 0)
    (hf : ∀ z, HasSum (fun i => b i * z^s i) (f z))
    {w : ℂ} (fin : {x | f x = w}.Finite) {ε : ℝ} (ep : 0 < ε) (L m : ℕ) :
    let a := fejerCoeff s b w
    let n := Nat.nth (Large a ε)
    StrictMono n ∧ (∀ i, Large a ε (n i)) ∧
    ∃ k d, L < d ∧ m^2 < (pairs n L k d).card ∧
      (m < ((pairs n L k d).image (ratio (a ∘ n))).card ∨
       m < ((pairs n L k d).image (eulerRatio n (a ∘ n))).card) :=
  large_ratios (finite_forces_large hs ha hf fin ep) L m

#print axioms finite_forces_large_ratios
end Erdos517.Significant
