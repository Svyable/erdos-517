import Erdos517.Biernacki
import Mathlib.Analysis.PSeries
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open Finset
namespace Erdos517.Rectangles

/-- The two index intervals are disjoint, with L unused indices between them. -/
def box (L k : ℕ) : Finset (ℕ × ℕ) :=
  let m := (k+2)/2
  Ico L (L+m) ×ˢ Ico (2*L+m) (2*L+m+m)

def diff (n : ℕ → ℕ) (p : ℕ × ℕ) := n p.2 - n p.1

def pairs (n : ℕ → ℕ) (L k d : ℕ) := (box L k).filter (fun p => diff n p = d)

lemma bounds {L k : ℕ} {p : ℕ × ℕ} (h : p ∈ box L k) :
    L ≤ p.1 ∧ p.1 < L+(k+2)/2 ∧ 2*L+(k+2)/2 ≤ p.2 ∧ p.2 < k+(2*L+2) := by
  simp only [box, mem_product, mem_Ico] at h
  omega

lemma size {n : ℕ → ℕ} (hn : StrictMono n) (L k M : ℕ)
    (hb : ∀ d, (pairs n L k d).card ≤ M) :
    k^2 ≤ 4*M*n (k+(2*L+2)) := by
  have map : ∀ p ∈ box L k, diff n p ∈ range (n (k+(2*L+2))) := by
    intro p hp
    exact mem_range.mpr (lt_of_le_of_lt (Nat.sub_le _ _) (hn (bounds hp).2.2.2))
  have h := card_le_mul_card_image_of_maps_to map M (fun d _ => hb d)
  simp only [box, card_product, Nat.card_Ico, Nat.add_sub_cancel_left, card_range] at h
  have a : k ≤ 2*((k+2)/2) := by omega
  nlinarith [Nat.pow_le_pow_left a 2]

/-- A variable allowance for repeated differences. -/
theorem fejer_of_budget {n : ℕ → ℕ} (hn : StrictMono n) (L : ℕ) (M : ℕ → ℕ)
    (hb : ∀ k d, (pairs n L k d).card ≤ M k)
    (hs : Summable (fun k => (M k : ℝ) * ((k : ℝ)^2)⁻¹)) :
    HasFejerGaps n := by
  refine ⟨hn, (summable_nat_add_iff (2*L+2)).mp ?_⟩
  apply (summable_nat_add_iff 1).mp
  refine Summable.of_nonneg_of_le (fun i => by positivity) ?_
    ((summable_nat_add_iff 1).mpr (hs.mul_left 4))
  intro i
  have h := size hn L (i+1) (M (i+1)) (hb (i+1))
  have hp : 0 < n (i+1+(2*L+2)) := lt_of_le_of_lt (Nat.zero_le _) (hn (show 0 < i+1+(2*L+2) by omega))
  have hp' : (0:ℝ) < n (i+1+(2*L+2)) := by exact_mod_cast hp
  change (n (i+1+(2*L+2)) : ℝ)⁻¹ ≤ 4 * ((M (i+1) : ℝ) * (((i+1 : ℕ) : ℝ)^2)⁻¹)
  rw [← mul_assoc, ← div_eq_mul_inv, ← one_div]
  apply (div_le_div_iff₀ hp' (by positivity)).mpr
  rw [one_mul]
  exact_mod_cast h

theorem infinite_of_bounded {n : ℕ → ℕ} (hn : StrictMono n) (L M : ℕ)
    (hb : ∀ k d, (pairs n L k d).card ≤ M)
    {f : ℂ → ℂ} {a : ℕ → ℂ} (ha : ∀ k, a k ≠ 0)
    (hf : ∀ z, HasSum (fun k => a k * z ^ n k) (f z)) (w : ℂ) :
    {x : ℂ | f x = w}.Infinite := by
  have hs := (Real.summable_nat_pow_inv.mpr (show 1 < 2 by decide)).mul_left (M : ℝ)
  exact infinite_preimage_of_fejer_gaps (fejer_of_budget hn L (fun _ => M) hb hs) ha hf w

lemma ordered {n : ℕ → ℕ} (hn : StrictMono n) {L k d : ℕ} {p q : ℕ × ℕ}
    (hp : p ∈ pairs n L k d) (hq : q ∈ pairs n L k d) (h : p.1 ≤ q.1) (ne : p ≠ q) :
    L ≤ p.1 ∧ p.1 < q.1 ∧ q.1 < p.2 ∧ p.2 < q.2 ∧ n p.2 - n p.1 = n q.2 - n q.1 := by
  obtain ⟨bp, dp⟩ := mem_filter.mp hp
  obtain ⟨bq, dq⟩ := mem_filter.mp hq
  have u := bounds bp
  have v := bounds bq
  have ep := hn (show p.1 < p.2 by omega)
  have eq := hn (show q.1 < q.2 by omega)
  unfold diff at dp dq
  have lt : p.1 < q.1 := by
    by_contra! e
    have a : p.1 = q.1 := by omega
    have b := congrArg n a
    exact ne (Prod.ext a (hn.injective (by omega)))
  have c := hn lt
  exact ⟨u.1, lt, by omega, hn.lt_iff_lt.mp (by omega), dp.trans dq.symm⟩

/-- Exclude only genuine four-distinct-index rectangles on a tail.
Three-term progressions are unrestricted. -/
theorem infinite_of_rectangle_free {n : ℕ → ℕ} (hn : StrictMono n) (L : ℕ)
    (free : ∀ i j r s, L ≤ i → i < j → j < r → r < s → n i + n s ≠ n j + n r)
    {f : ℂ → ℂ} {a : ℕ → ℂ} (ha : ∀ k, a k ≠ 0)
    (hf : ∀ z, HasSum (fun k => a k * z ^ n k) (f z)) (w : ℂ) :
    {x : ℂ | f x = w}.Infinite := by
  refine infinite_of_bounded hn L 1 ?_ ha hf w
  intro k d
  have aux (p q : ℕ × ℕ) (hp : p ∈ pairs n L k d) (hq : q ∈ pairs n L k d)
      (le : p.1 ≤ q.1) : p = q := by
    by_contra ne
    obtain ⟨l, h, b, c, e⟩ := ordered hn hp hq le ne
    have x := hn b
    have y := hn h
    have z := hn c
    exact free _ _ _ _ l h b c (by omega)
  refine card_le_one.mpr ?_
  intro p hp q hq
  exact (le_total p.1 q.1).elim (aux p q hp hq) (fun h => (aux q p hq hp h).symm)

noncomputable section

def ratio (a : ℕ → ℂ) (p : ℕ × ℕ) : ℝ := ‖a p.2‖ / ‖a p.1‖

def eulerRatio (n : ℕ → ℕ) (a : ℕ → ℂ) (p : ℕ × ℕ) : ℝ :=
  ((n p.2 : ℝ)+1) / ((n p.1 : ℝ)+1) * ratio a p

/-- Within one difference class, the two modulus ratios recover the pair. -/
theorem joint_injective {n : ℕ → ℕ} (hn : StrictMono n) {a : ℕ → ℂ}
    (ha : ∀ i, a i ≠ 0) (L k d : ℕ) :
    Set.InjOn (fun p => (ratio a p, eulerRatio n a p)) ↑(pairs n L k d) := by
  intro p hp q hq eq
  obtain ⟨bp, dp⟩ := mem_filter.mp hp
  obtain ⟨bq, dq⟩ := mem_filter.mp hq
  have u := bounds bp
  have v := bounds bq
  have ep := hn (show p.1 < p.2 by omega)
  have eq' := hn (show q.1 < q.2 by omega)
  unfold diff at dp dq
  have hp' : (n p.2 : ℝ) = n p.1 + (d : ℝ) := by exact_mod_cast (show n p.2 = n p.1 + d by omega)
  have hq' : (n q.2 : ℝ) = n q.1 + (d : ℝ) := by exact_mod_cast (show n q.2 = n q.1 + d by omega)
  have hd : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  obtain ⟨r, s⟩ := Prod.mk.inj eq
  unfold eulerRatio at s
  rw [← r] at s
  have nz : ratio a p ≠ 0 := div_ne_zero (norm_ne_zero_iff.mpr (ha _)) (norm_ne_zero_iff.mpr (ha _))
  have t := mul_right_cancel₀ nz s
  rw [div_eq_div_iff (by positivity) (by positivity), hp', hq'] at t
  have e : (n p.1 : ℝ) = n q.1 := by
    apply mul_left_cancel₀ hd
    linarith
  have f : n p.1 = n q.1 := by exact_mod_cast e
  exact Prod.ext (hn.injective f) (hn.injective (by omega))

/-- A finite fiber forces arbitrarily large separated families at one shift,
with more than m distinct ratios in at least one of the two channels.
The bound may grow, subject to a square-summability condition. -/
theorem finite_forces_ratios {n : ℕ → ℕ} (hn : StrictMono n)
    {f : ℂ → ℂ} {a : ℕ → ℂ} (ha : ∀ k, a k ≠ 0)
    (hf : ∀ z, HasSum (fun k => a k * z ^ n k) (f z))
    {w : ℂ} (fin : {x : ℂ | f x = w}.Finite)
    (L : ℕ) (m : ℕ → ℕ)
    (hs : Summable (fun k => ((m k ^ 2 : ℕ) : ℝ) * ((k : ℝ)^2)⁻¹)) :
    ∃ k d, L < d ∧ m k ^ 2 < (pairs n L k d).card ∧
      (m k < ((pairs n L k d).image (ratio a)).card ∨
       m k < ((pairs n L k d).image (eulerRatio n a)).card) := by
  classical
  obtain ⟨k, d, huge⟩ : ∃ k d, m k ^ 2 < (pairs n L k d).card := by
    by_contra! h
    exact (infinite_preimage_of_fejer_gaps (fejer_of_budget hn L (fun k => m k ^ 2) h hs)
      ha hf w) fin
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
  have hcard : S.card ≤ (S.image (ratio a)).card * (S.image (eulerRatio n a)).card := by
    rw [← card_product]
    exact card_le_card_of_injOn _ (fun p hp => mem_product.mpr
      ⟨mem_image_of_mem _ hp, mem_image_of_mem _ hp⟩) (joint_injective hn ha L k d)
  by_contra! small
  exact huge.not_ge (hcard.trans (by rw [sq]; exact Nat.mul_le_mul small.1 small.2))

/-- In particular neither a uniform bound on pairs per difference
nor uniform bounds on both ratio counts can hide a finite preimage. -/
theorem finite_forces_arbitrarily_many {n : ℕ → ℕ} (hn : StrictMono n)
    {f : ℂ → ℂ} {a : ℕ → ℂ} (ha : ∀ k, a k ≠ 0)
    (hf : ∀ z, HasSum (fun k => a k * z ^ n k) (f z))
    {w : ℂ} (fin : {x : ℂ | f x = w}.Finite) (L m : ℕ) :
    ∃ k d, L < d ∧ m ^ 2 < (pairs n L k d).card ∧
      (m < ((pairs n L k d).image (ratio a)).card ∨
       m < ((pairs n L k d).image (eulerRatio n a)).card) :=
  finite_forces_ratios hn ha hf fin L (fun _ => m)
    ((Real.summable_nat_pow_inv.mpr (show 1 < 2 by decide)).mul_left _)

#print axioms fejer_of_budget
#print axioms infinite_of_bounded
#print axioms infinite_of_rectangle_free
#print axioms joint_injective
#print axioms finite_forces_ratios
#print axioms finite_forces_arbitrarily_many
end
end Erdos517.Rectangles
