import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
Finite version of the maximal cross-cut estimate in erdos-517 #131.
Take w n = ‖a n‖² on the supported exponents. We use a two-radius
current instead of differentiating. Removing an endpoint with larger
tilted energy costs at most the change of high-side probability.

For a ≤ b the current J = pᵢ(a)pⱼ(b) - pᵢ(b)pⱼ(a) is nonnegative.
If D(a) ≥ D(b), convexity gives D(c) ≤ D(a) at the next sample c.
Hence pⱼ(c) ≥ pⱼ(a) for all high indices. The slack in the bound
X(a) ≤ X(c) + J(a,c) is (pᵢ(a)+pᵢ(c))(pⱼ(c)-pⱼ(a)).
The other endpoint uses the low index instead. Summation telescopes
to H(b)-H(a), leaving H(1-H) at the last sample.

SectionData.all_moduli uses all natural moduli, including the harmless
zero term (gap zero never occurs). Series.series_maximal extends the
pair bound assuming summable energy. No logarithmic pressure is assumed
or extracted here.
-/
open Finset
noncomputable section
namespace Erdos517.CutTransport

structure SectionData where
  S : Finset ℕ
  w : ℕ → ℝ
  pos : ∀ i ∈ S, 0 < w i
  ne : S.Nonempty
  C : ℕ

namespace SectionData
variable (s : SectionData)
abbrev Pair := ℕ × ℕ
def L := s.S.filter (· ≤ s.C)
def R := s.S.filter (fun i => ¬ i ≤ s.C)
def pairs := s.L ×ˢ s.R
def mass (u : ℝ) (i : ℕ) := s.w i * Real.exp (2 * i * u)
def E (u : ℝ) := ∑ i ∈ s.S, s.mass u i
def p (u : ℝ) (i : ℕ) := s.mass u i / s.E u
def H (u : ℝ) := ∑ j ∈ s.R, s.p u j
def X (q : Pair) (u : ℝ) := s.p u q.1 * s.p u q.2
def J (a b : ℝ) (q : Pair) := s.p a q.1 * s.p b q.2 - s.p b q.1 * s.p a q.2

lemma mass_pos (u : ℝ) {i : ℕ} (hi : i ∈ s.S) : 0 < s.mass u i :=
  mul_pos (s.pos i hi) (Real.exp_pos _)

lemma E_pos (u : ℝ) : 0 < s.E u :=
  sum_pos (fun _ hi => s.mass_pos u hi) s.ne

lemma p_pos (u : ℝ) {i : ℕ} (hi : i ∈ s.S) : 0 < s.p u i :=
  div_pos (s.mass_pos u hi) (s.E_pos u)

lemma split (u : ℝ) : (∑ i ∈ s.L, s.p u i) + s.H u = 1 := by
  unfold H L R p
  rw [sum_filter_add_sum_filter_not]
  simp only [div_eq_mul_inv, ← sum_mul]
  rw [← div_eq_mul_inv]
  exact div_self (s.E_pos u).ne'

lemma bounds (u : ℝ) : 0 ≤ s.H u ∧ s.H u ≤ 1 := by
  have h : 0 ≤ ∑ i ∈ s.L, s.p u i :=
    sum_nonneg fun _ hi => (s.p_pos u (mem_filter.mp hi).1).le
  exact ⟨sum_nonneg fun _ hj => (s.p_pos u (mem_filter.mp hj).1).le, by linarith [s.split u]⟩

lemma mixed (a b : ℝ) :
    ∑ q ∈ s.pairs, s.p a q.1 * s.p b q.2 = (1 - s.H a) * s.H b := by
  rw [show 1 - s.H a = ∑ i ∈ s.L, s.p a i by linarith [s.split a]]
  rw [pairs, sum_product, H, sum_mul_sum]

lemma total (a b : ℝ) : ∑ q ∈ s.pairs, s.J a b q = s.H b - s.H a := by
  unfold J
  rw [sum_sub_distrib, s.mixed, s.mixed]
  ring

def tilt (u : ℝ) (i : ℕ) := s.w i * Real.exp ((2 * ((i : ℝ) - s.C)) * u)
def D (u : ℝ) := ∑ i ∈ s.S, s.tilt u i

lemma convex : ConvexOn ℝ Set.univ s.D := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  simp only [D, smul_eq_mul, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  unfold tilt
  rw [mul_add (2 * _), mul_left_comm _ a, mul_left_comm (2 * _) b,
    mul_left_comm a (s.w i), mul_left_comm b (s.w i), ← mul_add]
  exact mul_le_mul_of_nonneg_left
    (convexOn_exp.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab) (s.pos i hi).le

lemma factor (u : ℝ) (i : ℕ) :
    s.tilt u i = s.mass u i * Real.exp (-(2 * s.C * u)) := by
  unfold tilt mass
  rw [mul_assoc (s.w i), ← Real.exp_add]
  ring_nf

lemma D_eq (u : ℝ) : s.D u = s.E u * Real.exp (-(2 * s.C * u)) := by
  simp only [D, E, s.factor, sum_mul]

lemma D_pos (u : ℝ) : 0 < s.D u := by
  rw [s.D_eq]
  exact mul_pos (s.E_pos u) (Real.exp_pos _)

lemma normalized (u : ℝ) (i : ℕ) : s.p u i = s.tilt u i / s.D u := by
  rw [s.factor, s.D_eq, mul_div_mul_right _ _ (Real.exp_pos _).ne']
  rfl

lemma low {a b : ℝ} (hab : a ≤ b) {i : ℕ} (hi : i ∈ s.L) :
    s.tilt b i ≤ s.tilt a i := by
  obtain ⟨h, h'⟩ := mem_filter.mp hi
  have hc : (i : ℝ) ≤ s.C := by exact_mod_cast h'
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonpos_left hab (by linarith))) (s.pos i h).le

lemma high {a b : ℝ} (hab : a ≤ b) {i : ℕ} (hi : i ∈ s.R) :
    s.tilt a i ≤ s.tilt b i := by
  obtain ⟨h, h'⟩ := mem_filter.mp hi
  have hc : (s.C : ℝ) < i := by exact_mod_cast lt_of_not_ge h'
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left hab (by linarith))) (s.pos i h).le

lemma tilt_pos (u : ℝ) {i : ℕ} (hi : i ∈ s.S) : 0 < s.tilt u i :=
  mul_pos (s.pos i hi) (Real.exp_pos _)

lemma current {a b : ℝ} (hab : a ≤ b) {q : Pair} (hq : q ∈ s.pairs) :
    0 ≤ s.J a b q := by
  obtain ⟨hi, hj⟩ := mem_product.mp hq
  unfold J
  simp only [s.normalized, div_mul_div_comm]
  rw [mul_comm (s.D b), sub_nonneg]
  exact div_le_div_of_nonneg_right (mul_le_mul (s.low hab hi) (s.high hab hj)
    (s.tilt_pos a (mem_filter.mp hj).1).le (s.tilt_pos a (mem_filter.mp hi).1).le)
    (mul_pos (s.D_pos a) (s.D_pos b)).le


/-- The cost of moving any subset of samples from x to y. -/
lemma move (v : Pair → ℝ) (x y a b : ℝ) (hab : a ≤ b)
    (h : ∀ q ∈ s.pairs, s.X q x ≤ s.X q y + s.J a b q) :
    ∑ q ∈ s.pairs, s.X q (v q) ≤
      (∑ q ∈ s.pairs, s.X q (if v q = x then y else v q)) + (s.H b - s.H a) := by
  rw [← s.total, ← sum_add_distrib]
  refine sum_le_sum fun q hq => ?_
  split
  · rename_i hv
    rw [hv]
    exact h q hq
  · exact le_add_of_nonneg_right (s.current hab hq)

/-- With sampled endpoints retained, only the net high-side mass change is spent. -/
theorem transport (T : Finset ℝ) (a b : ℝ) (ha : a ∈ T) (hb : b ∈ T)
    (ht : ∀ u ∈ T, u ∈ Set.Icc a b) (v : Pair → ℝ) (hv : ∀ q ∈ s.pairs, v q ∈ T) :
    ∑ q ∈ s.pairs, s.X q (v q) ≤ 1/4 + (s.H b - s.H a) := by
  induction T using Finset.strongInductionOn generalizing a b v with
  | _ T ih =>
    by_cases he : a = b
    · subst b
      have hv' : ∀ q ∈ s.pairs, v q = a := fun q hq =>
        le_antisymm (ht _ (hv q hq)).2 (ht _ (hv q hq)).1
      rw [sum_congr rfl (fun q hq => congrArg (s.X q) (hv' q hq))]
      unfold X
      rw [s.mixed]
      nlinarith [sq_nonneg (s.H a - 1/2)]
    rcases le_total (s.D b) (s.D a) with h | h
    · have hb' := mem_erase_of_ne_of_mem (Ne.symm he) hb
      let c := (T.erase a).min' ⟨b, hb'⟩
      have hc : c ∈ T.erase a := min'_mem _ _
      have hac := (ht c (mem_erase.mp hc).2).1
      have hd : s.D c ≤ s.D a :=
        (s.convex.le_max_of_mem_Icc (Set.mem_univ _) (Set.mem_univ _)
          (ht c (mem_erase.mp hc).2)).trans (max_le le_rfl h)
      have step := ih _ (erase_ssubset ha) c b hc hb'
        (fun u hu => ⟨min'_le _ _ hu, (ht u (mem_erase.mp hu).2).2⟩)
        (fun q => if v q = a then c else v q) (by
          intro q hq
          split
          · exact hc
          · exact mem_erase_of_ne_of_mem (by assumption) (hv q hq))
      have hm := s.move v a c a c hac (by
        intro q hq
        obtain ⟨hi, hj⟩ := mem_product.mp hq
        have hp : s.p a q.2 ≤ s.p c q.2 := by
          rw [s.normalized, s.normalized]
          exact div_le_div₀ (s.tilt_pos c (mem_filter.mp hj).1).le
            (s.high hac hj) (s.D_pos c) hd
        unfold X J
        linarith only [mul_le_mul_of_nonneg_left hp (add_nonneg
          (s.p_pos a (mem_filter.mp hi).1).le (s.p_pos c (mem_filter.mp hi).1).le)])
      linarith only [hm, step]
    · have ha' := mem_erase_of_ne_of_mem he ha
      let c := (T.erase b).max' ⟨a, ha'⟩
      have hc : c ∈ T.erase b := max'_mem _ _
      have hcb := (ht c (mem_erase.mp hc).2).2
      have hd : s.D c ≤ s.D b :=
        (s.convex.le_max_of_mem_Icc (Set.mem_univ _) (Set.mem_univ _)
          (ht c (mem_erase.mp hc).2)).trans (max_le h le_rfl)
      have step := ih _ (erase_ssubset hb) a c ha' hc
        (fun u hu => ⟨(ht u (mem_erase.mp hu).2).1, le_max' _ _ hu⟩)
        (fun q => if v q = b then c else v q) (by
          intro q hq
          split
          · exact hc
          · exact mem_erase_of_ne_of_mem (by assumption) (hv q hq))
      have hm := s.move v b c c b hcb (by
        intro q hq
        obtain ⟨hi, hj⟩ := mem_product.mp hq
        have hp : s.p b q.1 ≤ s.p c q.1 := by
          rw [s.normalized, s.normalized]
          exact div_le_div₀ (s.tilt_pos c (mem_filter.mp hi).1).le
            (s.low hcb hi) (s.D_pos c) hd
        unfold X J
        linarith only [mul_le_mul_of_nonneg_right hp (add_nonneg
          (s.p_pos b (mem_filter.mp hj).1).le (s.p_pos c (mem_filter.mp hj).1).le)])
      linarith only [hm, step]

theorem selected (v : Pair → ℝ) :
    ∑ q ∈ s.pairs, s.X q (v q) ≤ 5/4 := by
  let T := insert (0 : ℝ) (s.pairs.image v)
  have ht : T.Nonempty := ⟨0, mem_insert_self _ _⟩
  have h := s.transport T _ _ (min'_mem T ht) (max'_mem T ht)
    (fun u hu => ⟨min'_le _ _ hu, le_max' _ _ hu⟩) v
    (fun q hq => mem_insert_of_mem (mem_image_of_mem v hq))
  linarith only [h, (s.bounds (T.min' ht)).1, (s.bounds (T.max' ht)).2]


/-- Eliminate one independently selected radius at a time. -/
lemma sum_sup {I : Type} (t : Finset I) (f : I → ℝ → ℝ) (B : ℝ)
    (h : ∀ v : I → ℝ, ∑ i ∈ t, f i (v i) ≤ B) :
    ∑ i ∈ t, sSup (Set.range (f i)) ≤ B := by
  classical
  induction t using Finset.induction_on generalizing B with
  | empty => simpa using h (fun _ => 0)
  | @insert i t hi ih =>
    rw [sum_insert hi, ← le_sub_iff_add_le]
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨u, rfl⟩
    rw [le_sub_comm]
    apply ih
    intro v
    have hv := h (Function.update v i u)
    rw [sum_insert hi, Function.update_self] at hv
    rw [le_sub_iff_add_le', ← sum_congr (s₁ := t) (s₂ := t) (f := fun j => f j (Function.update v i u j))
      (g := fun j => f j (v j)) rfl (by
        intro j hj
        rw [Function.update_of_ne (show j ≠ i from fun e => hi (e ▸ hj))])]
    exact hv

def peak (q : Pair) := sSup (Set.range (s.X q))

theorem maximal : ∑ q ∈ s.pairs, s.peak q ≤ 5/4 :=
  sum_sup s.pairs s.X _ s.selected

lemma X_nonneg {q : Pair} (hq : q ∈ s.pairs) (u : ℝ) : 0 ≤ s.X q u := by
  obtain ⟨hi, hj⟩ := mem_product.mp hq
  exact (mul_pos (s.p_pos u (mem_filter.mp hi).1) (s.p_pos u (mem_filter.mp hj).1)).le

lemma X_le {q : Pair} (hq : q ∈ s.pairs) (u : ℝ) : s.X q u ≤ s.peak q := by
  refine le_csSup ⟨5/4, ?_⟩ (Set.mem_range_self u)
  rintro _ ⟨v, rfl⟩
  exact (single_le_sum (f := fun j => s.X j v) (fun _ hj => s.X_nonneg hj v) hq).trans
    (s.selected fun _ => v)

def gap (q : Pair) := q.2 - q.1
def fiber (d : ℕ) := s.pairs.filter (fun q => gap q = d)
def A (d : ℕ) (u : ℝ) := 2 * ∑ q ∈ s.fiber d, Real.sqrt (s.X q u)
def M (d : ℕ) := sSup (Set.range fun u => s.A d u ^ 2)
def k := min s.L.card s.R.card

lemma fiber_card (d : ℕ) : (s.fiber d).card ≤ s.k := by
  have eqn (q : Pair) (h : q ∈ s.fiber d) : q.2 = q.1 + d := by
    obtain ⟨hp, hd⟩ := mem_filter.mp h
    obtain ⟨hi, hj⟩ := mem_product.mp hp
    have := (mem_filter.mp hi).2
    have := (mem_filter.mp hj).2
    unfold gap at hd
    omega
  apply le_min
  · refine card_le_card_of_injOn Prod.fst (fun q h => (mem_product.mp (mem_filter.mp h).1).1) ?_
    intro x hx y hy e
    exact Prod.ext e (by rw [eqn x hx, eqn y hy, e])
  · refine card_le_card_of_injOn Prod.snd (fun q h => (mem_product.mp (mem_filter.mp h).1).2) ?_
    intro x hx y hy e
    exact Prod.ext (by have := eqn x hx; have := eqn y hy; omega) e

lemma cauchy (d : ℕ) (u : ℝ) :
    s.A d u ^ 2 ≤ 4 * (s.fiber d).card * ∑ q ∈ s.fiber d, s.peak q := by
  have h := sum_sq_le_sum_mul_sum_of_sq_le_mul (s.fiber d)
    (r := fun q => Real.sqrt (s.X q u)) (f := fun _ => (1 : ℝ)) (g := fun q => s.X q u)
    (fun _ _ => zero_le_one) (fun _ hq => s.X_nonneg (mem_filter.mp hq).1 u)
    (fun _ hq => by rw [Real.sq_sqrt (s.X_nonneg (mem_filter.mp hq).1 u), one_mul])
  simp only [sum_const, nsmul_eq_mul, mul_one] at h
  rw [A, mul_pow, mul_assoc, show (2:ℝ)^2 = 4 by norm_num]
  exact mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_left
    (sum_le_sum fun _ hq => s.X_le (mem_filter.mp hq).1 u) (by positivity))) (by norm_num)


lemma M_upper (d : ℕ) : s.M d ≤ 4 * (s.fiber d).card * ∑ q ∈ s.fiber d, s.peak q := by
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨u, rfl⟩
  exact s.cauchy d u

lemma A_le (d : ℕ) (u : ℝ) : s.A d u ^ 2 ≤ s.M d := by
  refine le_csSup ⟨4 * (s.fiber d).card * ∑ q ∈ s.fiber d, s.peak q, ?_⟩
    (Set.mem_range_self u)
  rintro _ ⟨v, rfl⟩
  exact s.cauchy d v

lemma M_nonneg (d : ℕ) : 0 ≤ s.M d := (sq_nonneg _).trans (s.A_le d 0)

lemma peak_nonneg {q : Pair} (hq : q ∈ s.pairs) : 0 ≤ s.peak q :=
  (s.X_nonneg hq 0).trans (s.X_le hq 0)

lemma grouped (t : Finset ℕ) :
    ∑ d ∈ t, ∑ q ∈ s.fiber d, s.peak q ≤ 5/4 := by
  have hd : (↑t : Set ℕ).PairwiseDisjoint s.fiber := by
    intro i _ j _ hij
    exact disjoint_left.mpr fun q hi hj =>
      hij ((mem_filter.mp hi).2.symm.trans (mem_filter.mp hj).2)
  rw [← sum_biUnion hd]
  exact (sum_le_sum_of_subset_of_nonneg (fun q h => by
    obtain ⟨_, _, hq⟩ := mem_biUnion.mp h
    exact (mem_filter.mp hq).1) (fun _ hq _ => s.peak_nonneg hq)).trans s.maximal

theorem weighted (t : Finset ℕ) :
    ∑ d ∈ t, s.M d / (s.fiber d).card ≤ 5 := by
  calc
    _ ≤ ∑ d ∈ t, 4 * ∑ q ∈ s.fiber d, s.peak q := by
      refine sum_le_sum fun d _ => ?_
      by_cases h : s.fiber d = ∅
      · simp [h]
      have hp : 0 < ((s.fiber d).card : ℝ) := by exact_mod_cast card_pos.mpr (nonempty_iff_ne_empty.mpr h)
      rw [div_le_iff₀ hp]
      exact (s.M_upper d).trans_eq (by ring)
    _ ≤ 5 := by rw [← mul_sum]; linarith [s.grouped t]

theorem shifts (t : Finset ℕ) : ∑ d ∈ t, s.M d ≤ 5 * s.k := by
  calc
    _ ≤ ∑ d ∈ t, 4 * s.k * ∑ q ∈ s.fiber d, s.peak q := by
      refine sum_le_sum fun d _ => (s.M_upper d).trans ?_
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by exact_mod_cast s.fiber_card d) (by norm_num))
        (sum_nonneg fun _ hq => s.peak_nonneg (mem_filter.mp hq).1)
    _ ≤ _ := by
      rw [← mul_sum]
      nlinarith [mul_le_mul_of_nonneg_left (s.grouped t) (Nat.cast_nonneg (α := ℝ) s.k)]

private lemma reciprocal (N : ℕ) :
    ∑ n ∈ range N, 1 / ((n : ℝ) + 1)^2 ≤ 2 := by
  have aux (m : ℕ) : ∑ n ∈ range (m+1), 1 / ((n : ℝ) + 1)^2 ≤ 2 - 1 / ((m : ℝ)+1) := by
    induction m with
    | zero => norm_num
    | succ m ih =>
      rw [sum_range_succ]
      push_cast
      have e : 1 / ((m : ℝ) + 1 + 1)^2 ≤ 1 / ((m : ℝ)+1) - 1 / ((m : ℝ)+1+1) := by
        field_simp
        linarith
      linarith
  cases N with
  | zero => simp
  | succ m => exact (aux m).trans (sub_le_self _ (by positivity))

/-- n indexes the positive harmonic n+1. -/
def term (q n : ℕ) := s.M ((n+1)*q) / ((n : ℝ)+1)^2
def Bsq (q : ℕ) := ∑' n, s.term q n

lemma term_nonneg (q n : ℕ) : 0 ≤ s.term q n :=
  div_nonneg (s.M_nonneg _) (sq_nonneg _)

lemma partial_budget (Q : Finset ℕ) (N : ℕ) :
    ∑ n ∈ range N, ∑ q ∈ Q, s.term q n ≤ 10 * s.k := by
  calc
    _ ≤ ∑ n ∈ range N, (5 * s.k) * (1 / ((n : ℝ)+1)^2) := by
      refine sum_le_sum fun n _ => ?_
      have h := s.shifts (Q.image (fun q => (n+1)*q))
      rw [sum_image (fun _ _ _ _ e => Nat.mul_left_cancel (Nat.succ_pos n) e)] at h
      simp only [term, div_eq_mul_inv, one_mul, ← sum_mul]
      exact mul_le_mul_of_nonneg_right h (by positivity)
    _ ≤ _ := by
      rw [← mul_sum]
      exact (mul_le_mul_of_nonneg_left (reciprocal N)
        (show (0:ℝ) ≤ 5 * s.k by positivity)).trans_eq (by ring)

theorem term_summable (q : ℕ) : Summable (s.term q) := by
  refine summable_of_sum_range_le (s.term_nonneg q) (c := 10 * s.k) fun n => ?_
  simpa using s.partial_budget {q} n

theorem harmonics (Q : Finset ℕ) : ∑ q ∈ Q, s.Bsq q ≤ 10 * s.k := by
  unfold Bsq
  rw [← Summable.tsum_finsetSum (fun q _ => s.term_summable q)]
  exact Real.tsum_le_of_sum_range_le (fun n => sum_nonneg fun q _ => s.term_nonneg q n)
    (s.partial_budget Q)


lemma B_nonneg (q : ℕ) : 0 ≤ s.Bsq q := tsum_nonneg (s.term_nonneg q)

theorem all_moduli :
    Summable s.Bsq ∧ ∑' q, s.Bsq q ≤ 10 * s.k :=
  ⟨summable_of_sum_le s.B_nonneg s.harmonics, Real.tsum_le_of_sum_le s.B_nonneg s.harmonics⟩

/-- Any finite collection of exceptional moduli satisfies the same count bound. -/
theorem exceptional (Q : Finset ℕ) {ε : ℝ} (hε : 0 < ε)
    (hQ : ∀ q ∈ Q, ε^2 < s.Bsq q) : (Q.card : ℝ) ≤ 10 * s.k / ε^2 := by
  rw [le_div_iff₀ (by positivity)]
  simpa using (sum_le_sum (s := Q) (f := fun _ => ε^2) fun q hq => (hQ q hq).le).trans
    (s.harmonics Q)

/-- A larger denominator, for instance the full series energy, only decreases
the selected sum on any collection of pairs from the section. -/
lemma dominated (t : Finset Pair) (ht : t ⊆ s.pairs)
    (F : ℝ → ℝ) (hF : ∀ u, s.E u ≤ F u) (v : Pair → ℝ) :
    ∑ q ∈ t, (s.mass (v q) q.1 / F (v q)) * (s.mass (v q) q.2 / F (v q)) ≤ 5/4 := by
  have h (u : ℝ) (i : ℕ) (hi : i ∈ s.S) :
      0 ≤ s.mass u i / F u ∧ s.mass u i / F u ≤ s.p u i :=
    ⟨div_nonneg (s.mass_pos u hi).le ((s.E_pos u).le.trans (hF u)),
     div_le_div₀ (s.mass_pos u hi).le le_rfl (s.E_pos u) (hF u)⟩
  refine le_trans ?_ (s.selected v)
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg ht (fun q hq _ => s.X_nonneg hq (v q)))
  refine sum_le_sum fun q hq => ?_
  obtain ⟨hi, hj⟩ := mem_product.mp (ht hq)
  have hi' := (mem_filter.mp hi).1
  have hj' := (mem_filter.mp hj).1
  exact mul_le_mul (h _ _ hi').2 (h _ _ hj').2 (h _ _ hj').1 (s.p_pos _ hi').le

end SectionData

namespace Series
open SectionData
variable (w : ℕ → ℝ) (C : ℕ)

def mass (u : ℝ) (i : ℕ) := w i * Real.exp (2 * i * u)
def E (u : ℝ) := ∑' i, mass w u i
def X (q : Pair) (u : ℝ) :=
  (mass w u q.1 / E w u) * (mass w u q.2 / E w u)

def crosses (q : Pair) : Prop :=
  q.1 ≤ C ∧ C < q.2 ∧ 0 < w q.1 ∧ 0 < w q.2

variable (hw : ∀ i, 0 ≤ w i) (hs : ∀ u, Summable (mass w u))
include hw hs

theorem finite_selection (t : Finset Pair) (ht : ∀ q ∈ t, crosses w C q) (v : Pair → ℝ) :
    ∑ q ∈ t, X w q (v q) ≤ 5/4 := by
  rcases t.eq_empty_or_nonempty with h | ⟨q, hq⟩
  · norm_num [h]
  let S := t.image Prod.fst ∪ t.image Prod.snd
  have pos : ∀ i ∈ S, 0 < w i := by
    intro i hi
    rcases mem_union.mp hi with h | h
    · obtain ⟨j, hj, rfl⟩ := mem_image.mp h
      exact (ht j hj).2.2.1
    · obtain ⟨j, hj, rfl⟩ := mem_image.mp h
      exact (ht j hj).2.2.2
  let s : SectionData := ⟨S, w, pos, ⟨q.1, mem_union_left _ (mem_image_of_mem _ hq)⟩, C⟩
  have sub : t ⊆ s.pairs := by
    intro j hj
    exact mem_product.mpr
      ⟨mem_filter.mpr ⟨mem_union_left _ (mem_image_of_mem _ hj), (ht j hj).1⟩,
       mem_filter.mpr ⟨mem_union_right _ (mem_image_of_mem _ hj), not_le.mpr (ht j hj).2.1⟩⟩
  exact s.dominated t sub (E w) (fun u =>
    (hs u).sum_le_tsum S (fun i _ => mul_nonneg (hw i) (Real.exp_pos _).le)) v

/-- Infinite support, assuming summability of the energy at every log-radius. -/
theorem series_maximal :
    Summable (fun q : {q // crosses w C q} => sSup (Set.range (X w q.val))) ∧
    ∑' q : {q // crosses w C q}, sSup (Set.range (X w q.val)) ≤ 5/4 := by
  have nonneg : ∀ q : {q // crosses w C q}, 0 ≤ sSup (Set.range (X w q.val)) := by
    intro q
    have hm : ∀ i, 0 ≤ mass w 0 i := fun i => mul_nonneg (hw i) (Real.exp_pos _).le
    have he : 0 ≤ E w 0 := tsum_nonneg hm
    have hx : 0 ≤ X w q.val 0 := mul_nonneg (div_nonneg (hm _) he) (div_nonneg (hm _) he)
    refine hx.trans (le_csSup ⟨5/4, ?_⟩ (Set.mem_range_self _))
    rintro _ ⟨u, rfl⟩
    simpa using finite_selection w C hw hs {q.val} (by simpa using q.property) (fun _ => u)
  have bound (t : Finset {q // crosses w C q}) :
      ∑ q ∈ t, sSup (Set.range (X w q.val)) ≤ 5/4 := by
    have ht : ∀ q ∈ t.image Subtype.val, crosses w C q := by
      intro q hq
      obtain ⟨j, _, rfl⟩ := mem_image.mp hq
      exact j.property
    have h := sum_sup (t.image Subtype.val) (X w) _ (finite_selection w C hw hs _ ht)
    rwa [sum_image Subtype.val_injective.injOn] at h
  exact ⟨summable_of_sum_le nonneg bound, Real.tsum_le_of_sum_le nonneg bound⟩

end Series
end Erdos517.CutTransport
