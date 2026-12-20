import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Erdős 517. Forward majorization of a two-sided infinite Laurent recurrence.
At a fixed radius ρ beyond all roots use A m = |a_m|ρ^m,
H j = |[z^j]zG'|ρ^j, B j = |sum of (j+1)-st powers of roots|/ρ^(j+1).
The analytic derivation of the row hypothesis is separate.
-/
open Finset
noncomputable section
namespace Erdos517

def envelope (a : ℕ → ℝ) (n : ℕ) := sSup (a '' Set.Ici n)

lemma le_envelope {a : ℕ → ℝ} (ha : Summable a) {n m : ℕ} (hm : n ≤ m) :
    a m ≤ envelope a n :=
  le_csSup (ha.tendsto_atTop_zero.bddAbove_range.mono (Set.image_subset_range _ _))
    ⟨m, hm, rfl⟩

theorem tail_absorption {A H B : ℕ → ℝ} {d : ℝ} {n : ℕ}
    (a0 : ∀ i, 0 ≤ A i) (h0 : ∀ i, 0 ≤ H i) (b0 : ∀ i, 0 ≤ B i)
    (sa : Summable A) (sh : Summable H) (sb : Summable B)
    (row : ∀ m ≥ n, (m - d : ℝ) * A m ≤
      (∑ v ∈ range m, H (m-v) * A v) + ∑' j, B j * A (m+j+1))
    (cut : d + (∑' j, H j) + (∑' j, B j) < n) :
    (n - d - (∑' j, H j) - (∑' j, B j)) * envelope A n ≤
      ∑ v ∈ range n, envelope H (n-v) * A v := by
  let M := envelope A n
  let P := ∑ v ∈ range n, envelope H (n-v) * A v
  have m0 : 0 ≤ M := (a0 n).trans (le_envelope sa le_rfl)
  have inner (m : ℕ) : (∑ v ∈ Ico n m, H (m-v) * A v) ≤ (∑' j, H j) * M := by
    rw [← sh.tsum_mul_right]
    calc
      _ ≤ ∑ v ∈ Ico n m, H (m-v) * M := sum_le_sum fun v hv =>
        mul_le_mul_of_nonneg_left (le_envelope sa (mem_Ico.mp hv).1) (h0 _)
      _ ≤ ∑ v ∈ range (m+1), H (m-v) * M :=
        sum_le_sum_of_subset_of_nonneg (fun v hv => mem_range.mpr
          (Nat.lt_succ_of_lt (mem_Ico.mp hv).2)) (fun _ _ _ => mul_nonneg (h0 _) m0)
      _ = ∑ j ∈ range (m+1), H j * M := sum_range_reflect (fun j => H j * M) (m+1)
      _ ≤ _ := (sh.mul_right M).sum_le_tsum _ fun _ _ => mul_nonneg (h0 _) m0
  have outer (m : ℕ) (hm : n ≤ m) :
      (∑' j, B j * A (m+j+1)) ≤ (∑' j, B j) * M := by
    rw [← sb.tsum_mul_right]
    have dom (j : ℕ) : B j * A (m+j+1) ≤ B j * M :=
      mul_le_mul_of_nonneg_left (le_envelope sa (by omega)) (b0 j)
    exact (Summable.of_nonneg_of_le (fun j => mul_nonneg (b0 j) (a0 _)) dom
      (sb.mul_right M)).tsum_le_tsum dom (sb.mul_right M)
  have hn : 0 < (n : ℝ) - d := by linarith [show 0 ≤ ∑' j, H j from tsum_nonneg h0, show 0 ≤ ∑' j, B j from tsum_nonneg b0]
  have bound : M ≤ (P + (∑' j, H j) * M + (∑' j, B j) * M) / (n - d) := by
    refine csSup_le ⟨A n, n, Set.mem_Ici.mpr le_rfl, rfl⟩ ?_
    rintro _ ⟨m, hm, rfl⟩
    change n ≤ m at hm
    apply (le_div_iff₀ hn).mpr
    rw [mul_comm]
    have pref : (∑ v ∈ range n, H (m-v) * A v) ≤ P :=
      sum_le_sum fun v _ => mul_le_mul_of_nonneg_right
        (le_envelope sh (Nat.sub_le_sub_right hm v)) (a0 v)
    have r := row m hm
    rw [← sum_range_add_sum_Ico (fun v => H (m-v) * A v) hm] at r
    exact le_trans (mul_le_mul_of_nonneg_right (sub_le_sub_right
      (Nat.cast_le.mpr hm) d) (a0 m)) (r.trans (add_le_add (add_le_add pref (inner m)) (outer m hm)))
  change (_ : ℝ) * M ≤ P
  linarith [(le_div_iff₀ hn).mp bound]

#print axioms tail_absorption

/-- Weighted square cost of replacing the forward symbol by its tail supremum.
Use W j = (r/ρ)^(2*j) times a nondecreasing gap or incidence weight. -/
theorem envelope_energy {H W : ℕ → ℝ} {q : ℝ}
    (h0 : ∀ j, 0 ≤ H j) (sh : Summable H)
    (w0 : ∀ j, 0 ≤ W j) (hq : 0 ≤ q) (hq1 : q < 1)
    (step : ∀ j, W j ≤ q * W (j+1))
    (sf : Summable (fun j => W j * H j ^ 2)) :
    Summable (fun j => W j * envelope H j ^ 2) ∧
    (1-q) * (∑' j, W j * envelope H j ^ 2) ≤ ∑' j, W j * H j ^ 2 := by
  let E := fun j => W j * envelope H j ^ 2
  let F := fun j => W j * H j ^ 2
  let T := ∑' j, F j
  have ep (j) : 0 ≤ E j := mul_nonneg (w0 j) (sq_nonneg _)
  have fp (j) : 0 ≤ F j := mul_nonneg (w0 j) (sq_nonneg _)
  have hp (j) : 0 ≤ envelope H j := (h0 j).trans (le_envelope sh le_rfl)
  have wm : Monotone W := monotone_nat_of_le_succ fun j =>
    (step j).trans (mul_le_of_le_one_left (w0 _) hq1.le)
  have et (j) : E j ≤ T := by
    by_contra! ht
    have wp : 0 < W j := by
      by_contra! h
      have z := le_antisymm h (w0 j)
      simp only [E, z, zero_mul] at ht
      exact ht.not_ge (tsum_nonneg fp)
    have tp : 0 ≤ T := tsum_nonneg fp
    have hl : envelope H j ≤ Real.sqrt (T / W j) := by
      refine Real.sSup_le ?_ (Real.sqrt_nonneg _)
      rintro _ ⟨m, hm, rfl⟩
      rw [Real.le_sqrt (h0 _) (div_nonneg tp wp.le), le_div_iff₀ wp, mul_comm]
      exact (mul_le_mul_of_nonneg_right (wm hm) (sq_nonneg _)).trans
        (sf.le_tsum m (fun i _ => fp i))
    rw [Real.le_sqrt (hp _) (div_nonneg tp wp.le), le_div_iff₀ wp, mul_comm] at hl
    exact ht.not_ge hl
  have recu (j) : E j ≤ F j + q * E (j+1) := by
    have h : envelope H j ≤ max (H j) (envelope H (j+1)) := by
      refine Real.sSup_le ?_ ((h0 j).trans (le_max_left _ _))
      rintro _ ⟨m, hm, rfl⟩
      change j ≤ m at hm
      rcases hm.eq_or_lt with rfl | l
      · exact le_max_left _ _
      · exact (le_envelope sh l).trans (le_max_right _ _)
    rcases le_max_iff.mp h with h | h
    · exact (mul_le_mul_of_nonneg_left ((sq_le_sq₀ (hp _) (h0 _)).mpr h) (w0 j)).trans
        (le_add_of_nonneg_right (mul_nonneg hq (ep _)))
    · apply le_add_of_nonneg_of_le (fp _)
      unfold E
      rw [← mul_assoc]
      exact mul_le_mul (step j) ((sq_le_sq₀ (hp _) (hp _)).mpr h)
        (sq_nonneg _) (mul_nonneg hq (w0 _))
  have se : Summable E := by
    apply summable_of_sum_range_le ep (c := (T + q*T)/(1-q))
    intro n
    rw [le_div_iff₀ (by linarith : 0 < 1-q)]
    have a := sum_le_sum (s := range n) (fun j _ => recu j)
    rw [sum_add_distrib, ← mul_sum] at a
    have b := sum_range_succ' E n
    rw [sum_range_succ] at b
    have f : ∑ j ∈ range n, F j ≤ T := sf.sum_le_tsum _ (fun j _ => fp j)
    nlinarith [ep 0, et n]
  refine ⟨se, ?_⟩
  have ss := (summable_nat_add_iff 1).mpr se
  have a := se.tsum_le_tsum recu (sf.add (ss.mul_left q))
  rw [sf.tsum_add (ss.mul_left q), ss.tsum_mul_left] at a
  change (1-q) * (∑' j, E j) ≤ ∑' j, F j
  change (∑' j, E j) ≤ (∑' j, F j) + q * ∑' j, E (j+1) at a
  nlinarith [se.tsum_eq_zero_add, ep 0]

#print axioms envelope_energy

/-- Telescoping the energy after scaling the prefix. For the application
e i is the squared ith tail amplitude and cost i is the squared row norm
after rescaling the prefix columns. -/
theorem row_budget (e cost : ℕ → ℝ) (b : ℝ) (hb : 0 < b)
    (he : ∀ i, 0 ≤ e i)
    (row : ∀ i, e i ≤ cost i * (b + ∑ j ∈ range i, e j)) (N : ℕ) :
    Real.log (b + ∑ i ∈ range N, e i) - Real.log b ≤ ∑ i ∈ range N, cost i := by
  induction N with
  | zero => simp
  | succ n ih =>
    let s := b + ∑ i ∈ range n, e i
    have hs : 0 < s := add_pos_of_pos_of_nonneg hb (sum_nonneg fun i _ => he i)
    have ht := add_pos_of_pos_of_nonneg hs (he n)
    have h := Real.log_le_sub_one_of_pos (div_pos ht hs)
    rw [Real.log_div ht.ne' hs.ne'] at h
    have k : (s + e n) / s ≤ cost n + 1 := by
      rw [div_le_iff₀ hs, add_mul, one_mul, add_comm s]
      exact add_le_add_left (row n) _
    rw [sum_range_succ, sum_range_succ, ← add_assoc]
    change Real.log s - _ ≤ _ at ih
    change Real.log (s + e n) - _ ≤ _
    linarith

#print axioms row_budget

/-- A violation for any increasing nonnegative gap cost already occurs at zero cost.
X contains the crossing weights (including the denominator), Y the internal
weights. Only X needs to vanish below the gap. -/
theorem violation_at_zero (X Y c : ℕ → ℝ) (g : ℕ)
    (xp : ∀ j, 0 ≤ X j) (yp : ∀ j, 0 ≤ Y j)
    (gap : ∀ j < g, X j = 0) (cp : ∀ j, 0 ≤ c j) (cm : Monotone c)
    (sx : Summable (fun j => X j * Real.exp (2 * c j)))
    (sy : Summable (fun j => Y j * Real.exp (2 * c j)))
    (bad : (∑' j, X j * Real.exp (2 * c j)) ≤
      Real.exp (2 * c g - (∑' j, Y j * Real.exp (2 * c j)) - 1)) :
    (∑' j, X j) ≤ Real.exp (0 - (∑' j, Y j) - 1) := by
  have grow (Z : ℕ → ℝ) (zp : ∀ j, 0 ≤ Z j) (j : ℕ) :
      Z j ≤ Z j * Real.exp (2 * c j) :=
    le_mul_of_one_le_right (zp j) (Real.one_le_exp_iff.mpr (by linarith [cp j]))
  have y := (Summable.of_nonneg_of_le yp (grow Y yp) sy).tsum_le_tsum (grow Y yp) sy
  have x := Summable.of_nonneg_of_le xp (grow X xp) sx
  apply le_of_mul_le_mul_right _ (Real.exp_pos (2 * c g))
  rw [← x.tsum_mul_right, ← Real.exp_add]
  refine le_trans ((x.mul_right _).tsum_le_tsum ?_ sx) (bad.trans ?_)
  · intro j
    rcases lt_or_ge j g with h | h
    · simp [gap j h]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [cm h])) (xp j)
  · exact Real.exp_le_exp.mpr (by linarith)

#print axioms violation_at_zero

/-- Apply to the real projection of a polynomial-cleared coefficient row
at m = s+j inside a gap after s. The terminal summand is rotated positive.
A strictly earlier summand must point into the opposite open half-plane. -/
theorem gap_counterterm (a : ℕ → ℝ) (s j d : ℕ) (hd : d < j)
    (blank : ∀ v, s < v → v ≤ s+j → a v = 0)
    (left : ℕ → ℝ) (short : ∀ v ≤ s+j, d < s+j-v → left v = 0)
    (support : ∀ v, s < v → v ≤ s+j → left v = 0)
    (row : ∑ v ∈ range (s+j+1), a v = ∑ v ∈ range (s+j+1), left v)
    (pos : 0 < a s) :
    ∃ v < s, a v < 0 ∧ ((range s).filter (fun i => a i ≠ 0)).card * (-a v) ≥ a s := by
  have z : (∑ v ∈ range (s+j+1), left v) = 0 := by
    apply sum_eq_zero
    intro v hv
    have h := mem_range.mp hv
    rcases le_or_gt v s with l | l
    · exact short v (by omega) (by omega)
    · exact support v l (by omega)
  rw [z, show s+j+1 = s+1+j by omega, sum_range_add, sum_range_succ] at row
  have b : (∑ x ∈ range j, a (s+1+x)) = 0 := by
    apply sum_eq_zero
    intro x hx
    have h := mem_range.mp hx
    exact blank _ (by omega) (by omega)
  rw [b, add_zero] at row
  let T := (range s).filter (fun i => a i ≠ 0)
  have et : ∑ v ∈ T, a v = ∑ v ∈ range s, a v := by
    exact sum_subset (filter_subset _ _) fun i hi h => by
      by_contra ne
      exact h (mem_filter.mpr ⟨hi, ne⟩)
  rw [← et] at row
  have nt : T.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h, sum_empty] at row
    linarith
  by_contra! hn
  have strict (v : ℕ) (hv : v ∈ T) : (T.card : ℝ) * (-a v) < a s := by
    by_cases h : a v < 0
    · exact hn v (mem_range.mp (mem_filter.mp hv).1) h
    exact lt_of_le_of_lt (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _)
      (neg_nonpos.mpr (le_of_not_gt h))) pos
  have t := sum_lt_sum_of_nonempty nt strict
  rw [← mul_sum, sum_neg_distrib, sum_const, nsmul_eq_mul] at t
  rw [show -(∑ v ∈ T, a v) = a s by linarith] at t
  exact lt_irrefl _ t

#print axioms gap_counterterm
end Erdos517
