module

public import Erdos517Fejer.Analytic

/-!
# The operator step on polynomial roots, and the root-product bound
-/

open Complex Metric Set Polynomial Real

@[expose] public noncomputable section

namespace E517

/-- `Q` has exactly `m` roots in `‖z‖ < ρ`, and every other root has `‖r‖ ≥ Rb`. -/
def Inv (Q : ℂ[X]) (ρ Rb : ℝ) (m : ℕ) : Prop :=
  Q ≠ 0 ∧ (Q.roots.filter (fun r => ‖r‖ < ρ)).card = m ∧ ∀ r ∈ Q.roots, ‖r‖ < ρ ∨ Rb ≤ ‖r‖

lemma re_div_sub_le_half {z r : ℂ} (h : ‖z‖ < ‖r‖) : (z / (z - r)).re ≤ 1 / 2 := by
  have hzr : z - r ≠ 0 := by
    intro h0; rw [sub_eq_zero.mp h0] at h; exact lt_irrefl _ h
  have hn : 0 < normSq (z - r) := normSq_pos.mpr hzr
  rw [div_re]
  have h2 : ‖z‖ ^ 2 < ‖r‖ ^ 2 := by
    have := norm_nonneg z; nlinarith
  rw [← normSq_eq_norm_sq, ← normSq_eq_norm_sq] at h2
  rw [← add_div, div_le_iff₀ hn]
  simp only [normSq_apply, sub_re, sub_im] at h2 hn ⊢
  nlinarith

lemma re_div_sub_le {z r : ℂ} {ρ : ℝ} (hr : ‖r‖ < ρ) (hz : ρ < ‖z‖) :
    (z / (z - r)).re ≤ ‖z‖ / (‖z‖ - ρ) := by
  have h1 : ‖z‖ - ρ ≤ ‖z - r‖ := by
    have := norm_sub_norm_le z r; linarith
  have hpos : 0 < ‖z‖ - ρ := by linarith
  calc (z / (z - r)).re ≤ ‖z / (z - r)‖ := re_le_norm _
    _ = ‖z‖ / ‖z - r‖ := norm_div _ _
    _ ≤ ‖z‖ / (‖z‖ - ρ) := div_le_div_of_nonneg_left (norm_nonneg _) hpos h1

lemma z_logDeriv_eq {Q : ℂ[X]} {z : ℂ} (hz : Q.eval z ≠ 0) :
    z * (derivative Q).eval z / Q.eval z = (Q.roots.map fun r => z / (z - r)).sum := by
  rw [mul_div_assoc, (IsAlgClosed.splits Q).eval_derivative_div_eval_of_ne_zero hz,
    ← Multiset.sum_map_mul_left]
  congr 1
  apply Multiset.map_congr rfl
  intro r _
  rw [mul_one_div]

lemma re_multiset_sum (s : Multiset ℂ) : s.sum.re = (s.map Complex.re).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp [ih]

lemma sum_map_le_of_le {s : Multiset ℂ} {f : ℂ → ℝ} {c : ℝ} (h : ∀ r ∈ s, f r ≤ c) :
    (s.map f).sum ≤ s.card * c := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons]
    have h1 := h a (Multiset.mem_cons_self a s)
    have h2 := ih (fun r hr => h r (Multiset.mem_cons_of_mem hr))
    push_cast; linarith

/-- The key real-part estimate for the operator step. -/
lemma re_logDeriv_lt {Q : ℂ[X]} {ρ ρ' Rb : ℝ} {m d : ℕ} (hinv : Inv Q ρ Rb m)
    (hdeg : Q.natDegree = d) (hmd : m < d) (hρ : 0 < ρ)
    (hρ' : ρ' = ρ * (1 + (3 * m + 1) / ((d : ℝ) - m))) {z : ℂ} (hz1 : ρ' ≤ ‖z‖)
    (hz2 : ‖z‖ < Rb) (hz : Q.eval z ≠ 0) :
    (z * (derivative Q).eval z / Q.eval z).re < d := by
  obtain ⟨_, hcard, hroots⟩ := hinv
  have hD : (0 : ℝ) < (d : ℝ) - m := by
    have : (m : ℝ) < d := by exact_mod_cast hmd
    linarith
  have hDne : (d : ℝ) - m ≠ 0 := hD.ne'
  have hgap : ρ' - ρ = ρ * (3 * m + 1) / ((d : ℝ) - m) := by
    rw [hρ']; field_simp; ring
  have hzρ : ρ < ‖z‖ := by
    have : 0 < ρ' - ρ := by rw [hgap]; positivity
    linarith
  set A : ℝ := ‖z‖ / (‖z‖ - ρ) with hA
  have hAle : A ≤ 1 + ((d : ℝ) - m) / (3 * m + 1) := by
    have h1 : 0 < ‖z‖ - ρ := by linarith
    have h3 : ρ * (3 * m + 1) ≤ (‖z‖ - ρ) * ((d : ℝ) - m) := by
      have e1 : ρ * (3 * m + 1) = (ρ' - ρ) * ((d:ℝ) - m) := by
        rw [hgap]; field_simp
      rw [e1]
      exact mul_le_mul_of_nonneg_right (by linarith) hD.le
    have h6 : ρ / (‖z‖ - ρ) ≤ ((d : ℝ) - m) / (3 * m + 1) := by
      rw [div_le_div_iff₀ h1 (by positivity)]
      linarith
    have h7 : A = 1 + ρ / (‖z‖ - ρ) := by
      rw [hA]; field_simp; ring
    linarith
  rw [z_logDeriv_eq hz, re_multiset_sum, Multiset.map_map]
  rw [← Multiset.filter_add_not (fun r => ‖r‖ < ρ) Q.roots, Multiset.map_add, Multiset.sum_add]
  have hsmall : ((Q.roots.filter (fun r => ‖r‖ < ρ)).map (Complex.re ∘ fun r => z / (z - r))).sum
      ≤ (m : ℝ) * A := by
    rw [← hcard]
    apply sum_map_le_of_le
    intro r hr
    exact re_div_sub_le (Multiset.mem_filter.mp hr).2 hzρ
  have hcard_tot : Q.roots.card = d := by rw [IsAlgClosed.card_roots_eq_natDegree, hdeg]
  have hcard_large : (Q.roots.filter (fun r => ¬ ‖r‖ < ρ)).card = d - m := by
    have := Multiset.card_add (Q.roots.filter (fun r => ‖r‖ < ρ))
      (Q.roots.filter (fun r => ¬ ‖r‖ < ρ))
    rw [Multiset.filter_add_not, hcard_tot, hcard] at this
    omega
  have hlarge : ((Q.roots.filter (fun r => ¬ ‖r‖ < ρ)).map
      (Complex.re ∘ fun r => z / (z - r))).sum ≤ ((d : ℝ) - m) * (1 / 2) := by
    have := sum_map_le_of_le (s := Q.roots.filter (fun r => ¬ ‖r‖ < ρ))
      (f := Complex.re ∘ fun r => z / (z - r)) (c := 1 / 2) (by
        intro r hr
        obtain ⟨hr1, hr2⟩ := Multiset.mem_filter.mp hr
        have : Rb ≤ ‖r‖ := (hroots r hr1).resolve_left hr2
        exact re_div_sub_le_half (by linarith))
    rw [hcard_large, Nat.cast_sub hmd.le] at this
    exact this
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hfin : (m : ℝ) * A + ((d : ℝ) - m) * (1 / 2) < d := by
    have h1 : (m : ℝ) * A ≤ m * (1 + ((d : ℝ) - m) / (3 * m + 1)) :=
      mul_le_mul_of_nonneg_left hAle hm0
    have h2 : (m : ℝ) * ((d : ℝ) - m) / (3 * m + 1) < ((d : ℝ) - m) / 2 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    have h3 : (m : ℝ) * (1 + ((d : ℝ) - m) / (3 * m + 1)) =
        m + (m : ℝ) * ((d : ℝ) - m) / (3 * m + 1) := by ring
    linarith
  linarith

/-- **Operator step.** -/
theorem inv_step {Q Q2 : ℂ[X]} {ρ ρ' Rb : ℝ} {m d : ℕ} (hinv : Inv Q ρ Rb m)
    (hdeg : Q.natDegree = d) (hmd : m < d) (hρ : 0 < ρ)
    (hρ' : ρ' = ρ * (1 + (3 * m + 1) / ((d : ℝ) - m))) (hRb : ρ' < Rb)
    (hQ2 : ∀ z, Q2.eval z = Q.eval z - z * (derivative Q).eval z / d) :
    Inv Q2 ρ' Rb m := by
  have hD : (0 : ℝ) < (d : ℝ) - m := by
    have : (m : ℝ) < d := by exact_mod_cast hmd
    linarith
  have hρρ' : ρ < ρ' := by
    rw [hρ']
    have : 0 < (3 * (m : ℝ) + 1) / ((d : ℝ) - m) := by positivity
    nlinarith
  have hd0 : (d : ℂ) ≠ 0 := by
    have : 0 < d := lt_of_le_of_lt (Nat.zero_le _) hmd
    exact_mod_cast this.ne'
  have hQz : ∀ z : ℂ, ρ' ≤ ‖z‖ → ‖z‖ < Rb → Q.eval z ≠ 0 := by
    intro z h1 h2 h0
    rcases hinv.2.2 z ((mem_roots hinv.1).mpr h0) with h | h <;> linarith
  have key : ∀ z : ℂ, ρ' ≤ ‖z‖ → ‖z‖ < Rb → 0 < (Q2.eval z / Q.eval z).re := by
    intro z h1 h2
    have hz := hQz z h1 h2
    have hlt := re_logDeriv_lt hinv hdeg hmd hρ hρ' h1 h2 hz
    have : Q2.eval z / Q.eval z = 1 - (z * (derivative Q).eval z / Q.eval z) / d := by
      rw [hQ2]; field_simp
    rw [this, sub_re, one_re, div_natCast_re]
    have hd : (0 : ℝ) < d := by linarith [Nat.cast_nonneg (α := ℝ) m]
    rw [sub_pos, div_lt_one hd]
    exact hlt
  have hρ'0 : 0 < ρ' := by linarith
  have hsph : ‖((ρ' : ℝ) : ℂ)‖ = ρ' := by
    rw [norm_real, Real.norm_of_nonneg hρ'0.le]
  have hQ2ne : Q2 ≠ 0 := by
    intro h0
    have := key (ρ' : ℂ) hsph.ge (by rw [hsph]; exact hRb)
    rw [h0, eval_zero, zero_div, zero_re] at this
    exact lt_irrefl 0 this
  refine ⟨hQ2ne, ?_, ?_⟩
  · have hcmp := card_roots_eq_of_re_pos hQ2ne hinv.1 hρ'0 (fun z hz => by
      have hz' : ‖z‖ = ρ' := by simpa [mem_sphere, dist_zero_right] using hz
      exact key z hz'.ge (by rw [hz']; exact hRb))
    rw [hcmp, ← hinv.2.1]
    congr 1
    apply Multiset.filter_congr
    intro r hr
    constructor
    · intro h
      rcases hinv.2.2 r hr with h' | h'
      · exact h'
      · linarith
    · intro h; linarith
  · intro r hr
    by_cases h1 : ‖r‖ < ρ'
    · exact Or.inl h1
    · right
      by_contra h2
      push Not at h1 h2
      have := key r h1 h2
      rw [(mem_roots hQ2ne).mp hr, zero_div, zero_re] at this
      exact lt_irrefl 0 this

lemma norm_multiset_prod (s : Multiset ℂ) : ‖s.prod‖ = (s.map fun r => ‖r‖).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp [ih]

/-- `‖Q(0)‖ = ‖lead Q‖ · ∏ ‖roots‖`. -/
lemma norm_eval_zero_eq (Q : ℂ[X]) :
    ‖Q.eval 0‖ = ‖Q.leadingCoeff‖ * (Q.roots.map fun r => ‖r‖).prod := by
  have h := C_leadingCoeff_mul_prod_multiset_X_sub_C (p := Q) IsAlgClosed.card_roots_eq_natDegree
  conv_lhs => rw [← h]
  rw [eval_mul, eval_C, eval_multiset_prod, Multiset.map_map, norm_mul, norm_multiset_prod,
    Multiset.map_map]
  congr 2
  apply Multiset.map_congr rfl
  intro r _
  simp

lemma pow_card_le_prod_real {s : Multiset ℝ} {a : ℝ} (ha : 0 ≤ a) (h : ∀ x ∈ s, a ≤ x) :
    a ^ s.card ≤ s.prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons b s ih =>
    rw [Multiset.card_cons, Multiset.prod_cons, pow_succ, mul_comm]
    have hb := h b (Multiset.mem_cons_self b s)
    have ih' := ih (fun x hx => h x (Multiset.mem_cons_of_mem hx))
    exact mul_le_mul hb ih' (pow_nonneg ha _) (le_trans ha hb)

/-- Lower bound on the product of root norms from an `Inv` and a lower bound for small roots. -/
lemma prod_norm_roots_ge {Q : ℂ[X]} {ρ Rb δ : ℝ} {m d : ℕ} (hinv : Inv Q ρ Rb m)
    (hdeg : Q.natDegree = d) (hδ : 0 ≤ δ) (hRb : 0 ≤ Rb)
    (hsmall : ∀ r ∈ Q.roots, δ ≤ ‖r‖) :
    δ ^ m * Rb ^ (d - m) ≤ (Q.roots.map fun r => ‖r‖).prod := by
  obtain ⟨_, hcard, hroots⟩ := hinv
  have hcard_tot : Q.roots.card = d := by rw [IsAlgClosed.card_roots_eq_natDegree, hdeg]
  rw [← Multiset.filter_add_not (fun r => ‖r‖ < ρ) Q.roots, Multiset.map_add, Multiset.prod_add]
  have hcard_large : (Q.roots.filter (fun r => ¬ ‖r‖ < ρ)).card = d - m := by
    have := Multiset.card_add (Q.roots.filter (fun r => ‖r‖ < ρ))
      (Q.roots.filter (fun r => ¬ ‖r‖ < ρ))
    rw [Multiset.filter_add_not, hcard_tot, hcard] at this
    omega
  apply mul_le_mul
  · have := pow_card_le_prod_real (s := (Q.roots.filter (fun r => ‖r‖ < ρ)).map fun r => ‖r‖)
      (a := δ) hδ (by
        intro x hx
        obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hx
        exact hsmall r (Multiset.mem_of_mem_filter hr))
    rwa [Multiset.card_map, hcard] at this
  · have := pow_card_le_prod_real
      (s := (Q.roots.filter (fun r => ¬ ‖r‖ < ρ)).map fun r => ‖r‖)
      (a := Rb) hRb (by
        intro x hx
        obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hx
        obtain ⟨hr1, hr2⟩ := Multiset.mem_filter.mp hr
        exact (hroots r hr1).resolve_left hr2)
    rwa [Multiset.card_map, hcard_large] at this
  · exact pow_nonneg hRb _
  · apply Multiset.prod_nonneg
    intro x hx
    obtain ⟨r, _, rfl⟩ := Multiset.mem_map.mp hx
    exact norm_nonneg _

end E517
