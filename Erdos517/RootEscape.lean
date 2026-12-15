module
/- Root-escape bound (3) for the Biernacki route to the finite-order Fejér variant of
Erdős 517: `R_{D+1}(N) ≤ C(F,D,m) * exp (m * S(N) / (m - D))`
(`research/mahler-fejer-root-escape/PROOF.md` §2).

The bound is proved here at the polynomial level: for a nonzero polynomial `P`
(playing the role of a Taylor truncation `P_N`), `D` with `natTrailingDegree P ≤ D`,
a supported index `m > D`, and a radius `δ ∈ (0, 1]` such that every nonzero root
of `P` has modulus at least `δ`, the `(D+1)`-st smallest root modulus `R_{D+1}` of
`P` satisfies the bound, with `S` any upper bound for the reciprocal support sum
`∑_{j ∈ supp P, j > m} 1/j` (in the application `S = S(N)`), and with the explicit
constant `rootEscapeConstant P D m δ`.

**Conditional on the contraction.** The proof uses estimate (1)
(`mahlerMeasure_ge_of_contraction`), which is conditional on the one-step
contraction `hcontr : ∀ Q n, Q ≠ 0 → n = Q.natDegree → M (elimStep Q n) ≤ M Q`.
The hypothesis is carried explicitly here — it is not a sorry and not an axiom.
Discharge path: via reversal the contraction reduces to the sharp Mahler
derivative inequality `M (Q') ≤ deg Q * M Q`, which burner M3b is proving in
parallel (M3 proved only the weak bound with a `2^n` factor, PR #19). Once M3b
lands, `hcontr` is discharged by their theorem and this bound becomes
unconditional with no rework: the statement of `root_escape_bound` takes
`hcontr` as its first explicit hypothesis.

**Corrections to M1's obstruction note** (recorded here, per the M4 brief):
- Gauss–Lucas **is** in Mathlib (`Mathlib/Analysis/Complex/Polynomial/GaussLucas.lean`,
  verified by M3); M1's claim that it is absent is wrong.
- Rouché **exists in-repo** (M2, draft PR #20, `Erdos517/Rouche.lean`,
  polynomial-only). The remaining missing machinery for the sharp derivative
  inequality is Schmeisser majorization / subharmonic theory — that is M3b's
  problem, not this file's.

**Interface for the §3 assembly burner (M5).**
- `rootModulus P D`: the `(D+1)`-st smallest root modulus of `P`, counting
  multiplicity (0-indexed position `D` in the sorted list of root moduli).
- `card_roots_lt_rootModulus_le`: at most `D` roots (counting multiplicity) have
  modulus `< rootModulus P D`.
- `card_roots_lt_of_gt_rootModulus`: for any `ρ > rootModulus P D`, at least
  `D + 1` roots have modulus `< ρ` — this is what puts the `(D+1)`-st root
  strictly inside the disk in §3.
- `rootEscapeConstant P D m δ` and `root_escape_bound`: the bound (3) itself.
-/
public import Erdos517.Mahler

@[expose] public section

open Polynomial

namespace Erdos517

/-! ### The `(D+1)`-st smallest root modulus -/

/-- The sorted list of root moduli of `P`. -/
noncomputable def rootModuli (P : ℂ[X]) : List ℝ :=
  (P.roots.map (fun α ↦ ‖α‖)).sort (· ≤ ·)

theorem rootModuli_sorted (P : ℂ[X]) : (rootModuli P).Pairwise (· ≤ ·) := by
  unfold rootModuli
  exact Multiset.pairwise_sort _ _

theorem rootModuli_length (P : ℂ[X]) : (rootModuli P).length = P.roots.card := by
  have h : ((rootModuli P : List ℝ) : Multiset ℝ) = P.roots.map (fun α ↦ ‖α‖) :=
    Multiset.sort_eq _ _
  have h2 := congrArg Multiset.card h
  rw [Multiset.coe_card, Multiset.card_map] at h2
  exact h2

/-- The `(D+1)`-st smallest root modulus of `P`, counting multiplicity (the element
at 0-indexed position `D` in the sorted list of root moduli), or `0` if `P` has
at most `D` roots. -/
noncomputable def rootModulus (P : ℂ[X]) (D : ℕ) : ℝ :=
  (rootModuli P)[D]?.getD 0

theorem rootModulus_eq_getElem (P : ℂ[X]) {D : ℕ} (hD : D < P.roots.card) :
    rootModulus P D = (rootModuli P)[D]'(by rw [rootModuli_length]; exact hD) := by
  have hlen : D < (rootModuli P).length := by rw [rootModuli_length]; exact hD
  unfold rootModulus
  rw [List.getElem?_eq_getElem hlen]
  rfl

/-- In a pairwise-sorted list, at most `D` elements are `< l[D]`. -/
theorem pairwise_filter_lt_length_le {l : List ℝ} (hl : l.Pairwise (· ≤ ·)) (D : ℕ)
    (hD : D < l.length) : (l.filter (· < l[D])).length ≤ D := by
  induction l generalizing D with
  | nil =>
    simp at hD
  | cons a l ih =>
    rw [List.pairwise_cons] at hl
    obtain ⟨hhead, htail⟩ := hl
    cases D with
    | zero =>
      have h : (a :: l).filter (· < (a :: l)[0]) = [] := by
        rw [List.filter_eq_nil_iff]
        intro x hx
        show ¬ decide (x < a)
        rcases List.mem_cons.mp hx with rfl | hx
        · simp
        · simp [not_lt_of_ge (hhead x hx)]
      rw [h]
      simp
    | succ D =>
      have hD' : D < l.length := by
        have hlen : (a :: l).length = l.length + 1 := rfl
        omega
      have hle : a ≤ l[D] := hhead l[D] (List.getElem_mem hD')
      have hgoal : ((a :: l).filter (· < l[D])).length ≤ D + 1 := by
        rw [List.filter_cons]
        by_cases ha : a < l[D]
        · rw [ite_eq_left (by simp [ha] : decide (a < l[D]) = true), List.length_cons]
          exact Nat.add_le_add_right (ih htail D hD') 1
        · rw [ite_eq_right (by simp [ha] : ¬ decide (a < l[D]) = true)]
          exact le_trans (ih htail D hD') (Nat.le_succ D)
      exact hgoal

/-- In a pairwise-sorted list, if `l[D] < ρ` then at least `D + 1` elements
are `< ρ` (the first `D + 1` elements are all `≤ l[D]`). -/
theorem pairwise_length_filter_lt_le_of_lt {l : List ℝ} (hl : l.Pairwise (· ≤ ·))
    (D : ℕ) (hD : D < l.length) {ρ : ℝ} (hρ : l[D] < ρ) :
    D + 1 ≤ (l.filter (· < ρ)).length := by
  induction l generalizing D with
  | nil =>
    simp at hD
  | cons a l ih =>
    rw [List.pairwise_cons] at hl
    obtain ⟨hhead, htail⟩ := hl
    cases D with
    | zero =>
      have haρ : a < ρ := hρ
      have h : (a :: l).filter (· < ρ) = a :: l.filter (· < ρ) := by
        rw [List.filter_cons, ite_eq_left (by simp [haρ] : decide (a < ρ) = true)]
      rw [h, List.length_cons]
      omega
    | succ D =>
      have hD' : D < l.length := by
        have hlen : (a :: l).length = l.length + 1 := rfl
        omega
      have hle : a ≤ l[D] := hhead l[D] (List.getElem_mem hD')
      have hρ' : l[D] < ρ := hρ
      have haρ : a < ρ := lt_of_le_of_lt hle hρ'
      rw [List.filter_cons, ite_eq_left (by simp [haρ] : decide (a < ρ) = true),
        List.length_cons]
      exact Nat.add_le_add_right (ih htail D hD' hρ') 1

/-- Counting roots with modulus below a threshold is the same on the multiset
of roots and on the sorted list of root moduli. -/
theorem card_filter_roots_eq_length_filter_rootModuli (P : ℂ[X]) (p : ℝ → Prop)
    [DecidablePred p] :
    (P.roots.filter (fun α ↦ p ‖α‖)).card = ((rootModuli P).filter p).length := by
  show (P.roots.filter (fun α ↦ p ‖α‖)).card
      = ((((P.roots.map (fun α ↦ ‖α‖)).sort (· ≤ ·)).filter p)).length
  rw [← Multiset.coe_card, ← Multiset.filter_coe, Multiset.sort_eq,
    Multiset.filter_map, Multiset.card_map]
  rfl

/-- At most `D` roots of `P` (counting multiplicity) have modulus
`< rootModulus P D`. -/
theorem card_roots_lt_rootModulus_le (P : ℂ[X]) (D : ℕ) (hD : D < P.roots.card) :
    (P.roots.filter (fun α ↦ ‖α‖ < rootModulus P D)).card ≤ D := by
  have hlen : D < (rootModuli P).length := by rw [rootModuli_length]; exact hD
  calc (P.roots.filter (fun α ↦ ‖α‖ < rootModulus P D)).card
      = ((rootModuli P).filter (· < rootModulus P D)).length :=
        card_filter_roots_eq_length_filter_rootModuli P (fun x ↦ x < rootModulus P D)
    _ ≤ D := by
        rw [rootModulus_eq_getElem P hD]
        exact pairwise_filter_lt_length_le (rootModuli_sorted P) D hlen

/-- For any `ρ > rootModulus P D`, at least `D + 1` roots of `P` (counting
multiplicity) have modulus `< ρ`. -/
theorem card_roots_lt_of_gt_rootModulus (P : ℂ[X]) (D : ℕ) (hD : D < P.roots.card)
    {ρ : ℝ} (hρ : rootModulus P D < ρ) :
    D + 1 ≤ (P.roots.filter (fun α ↦ ‖α‖ < ρ)).card := by
  have hlen : D < (rootModuli P).length := by rw [rootModuli_length]; exact hD
  rw [rootModulus_eq_getElem P hD] at hρ
  calc D + 1 ≤ ((rootModuli P).filter (· < ρ)).length :=
        pairwise_length_filter_lt_le_of_lt (rootModuli_sorted P) D hlen hρ
    _ = (P.roots.filter (fun α ↦ ‖α‖ < ρ)).card :=
        (card_filter_roots_eq_length_filter_rootModuli P (fun x ↦ x < ρ)).symm

/-! ### Zero roots and the `posLog` root sum -/

/-- The number of roots of `P` at `0`, counting multiplicity, is
`P.natTrailingDegree`. -/
theorem count_zero_roots_eq_natTrailingDegree (P : ℂ[X]) (hP : P ≠ 0) :
    P.roots.count 0 = P.natTrailingDegree := by
  set s := P.natTrailingDegree with hs_def
  obtain ⟨q, hq⟩ : ∃ q : ℂ[X], P = X ^ s * q := by
    have hdvd : X ^ s ∣ P := by
      rw [Polynomial.X_pow_dvd_iff]
      intro d hd
      exact Polynomial.coeff_eq_zero_of_lt_natTrailingDegree (by
        rw [← hs_def]; exact hd)
    obtain ⟨q, hq⟩ := hdvd
    exact ⟨q, hq⟩
  have hq0 : q ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hq
    exact hP hq
  have hqcoeff : q.coeff 0 ≠ 0 := by
    intro h
    have h1 : 1 ≤ q.rootMultiplicity 0 := by
      rw [Polynomial.le_rootMultiplicity_iff hq0, pow_one, map_zero, sub_zero,
        Polynomial.X_dvd_iff]
      exact h
    have h2 : 1 ≤ q.natTrailingDegree := by
      rw [← Polynomial.rootMultiplicity_eq_natTrailingDegree']
      exact h1
    have h3 : P.natTrailingDegree = s + q.natTrailingDegree := by
      rw [hq, Polynomial.natTrailingDegree_mul (pow_ne_zero _ Polynomial.X_ne_zero) hq0,
        Polynomial.natTrailingDegree_X_pow]
    omega
  have hroots : P.roots = Multiset.replicate s (0 : ℂ) + q.roots := by
    rw [hq, Polynomial.roots_mul
      (mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero) hq0),
      Polynomial.roots_X_pow, nsmul_singleton_multiset]
  have hqcount : q.roots.count 0 = 0 := by
    rw [Multiset.count_eq_zero]
    intro h
    rw [Polynomial.mem_roots hq0] at h
    exact hqcoeff ((Polynomial.coeff_zero_eq_eval_zero q).trans h)
  rw [hroots, Multiset.count_add, Multiset.count_replicate_self, hqcount, add_zero]

theorem sum_eq_zero_of_forall_eq_zero {s : Multiset ℝ} (h : ∀ x ∈ s, x = 0) :
    s.sum = 0 := by
  induction s using Multiset.induction with
  | empty => simp
  | cons a s ih =>
    have ha : a = 0 := h a (by simp)
    have hs : s.sum = 0 := ih (fun x hx ↦ h x (by simp [hx]))
    rw [Multiset.sum_cons, ha, hs]
    simp

theorem sum_map_filter_add_sum_map_filter_not (s : Multiset ℂ) (f : ℂ → ℝ)
    (p : ℂ → Prop) [DecidablePred p] :
    (s.map f).sum = ((s.filter p).map f).sum + ((s.filter (fun a ↦ ¬ p a)).map f).sum := by
  conv_lhs => rw [← Multiset.filter_add_not (p := p) s]
  rw [Multiset.map_add, Multiset.sum_add]

/-- The `posLog` root sum in the trailing-coefficient form of the scaled
log-Mahler measure is bounded by `(D - s) * log (r / δ)`: only the nonzero
roots with modulus `< r` contribute, there are at most `D - s` of them, and
each contributes at most `log (r / δ)`. -/
theorem sum_posLog_roots_le (P : ℂ[X]) (hP : P ≠ 0) (D : ℕ)
    (hsD : P.natTrailingDegree ≤ D) {r δ : ℝ} (hr : 1 < r)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hδ : ∀ α ∈ P.roots, α ≠ 0 → δ ≤ ‖α‖)
    (hcount : (P.roots.filter (fun α ↦ ‖α‖ < r)).card ≤ D) :
    (P.roots.map (fun α ↦ Real.posLog (r / ‖α‖))).sum
      ≤ ((D : ℝ) - P.natTrailingDegree) * Real.log (r / δ) := by
  have hr0 : 0 < r := by linarith
  have hlogδ : 0 ≤ Real.log (r / δ) := by
    apply Real.log_nonneg
    rw [one_le_div hδ0]
    linarith
  -- Each contributing term is at most `log (r / δ)`.
  have hterm : ∀ x ∈ ((P.roots.filter (fun α : ℂ ↦ α ≠ 0 ∧ ‖α‖ < r)).map
        (fun α ↦ Real.posLog (r / ‖α‖))),
      x ≤ Real.log (r / δ) := by
    intro x hx
    rw [Multiset.mem_map] at hx
    obtain ⟨α, hα, rfl⟩ := hx
    rw [Multiset.mem_filter] at hα
    obtain ⟨hαroots, hαne, hαlt⟩ := hα
    have hα0 : (0 : ℝ) < ‖α‖ := norm_pos_iff.mpr hαne
    have hδle : δ ≤ ‖α‖ := hδ α hαroots hαne
    have h1 : (1 : ℝ) ≤ |r / ‖α‖| := by
      rw [abs_of_nonneg (by positivity)]
      rw [one_le_div hα0]
      exact le_of_lt hαlt
    have hle : r / ‖α‖ ≤ r / δ := by
      apply div_le_div_of_nonneg_left (le_of_lt hr0) hδ0 hδle
    rw [Real.posLog_eq_log h1]
    exact Real.log_le_log (by positivity) hle
  -- The sum equals the sum over the contributing roots.
  have hsplit : (P.roots.map (fun α ↦ Real.posLog (r / ‖α‖))).sum
      = ((P.roots.filter (fun α : ℂ ↦ α ≠ 0 ∧ ‖α‖ < r)).map
          (fun α ↦ Real.posLog (r / ‖α‖))).sum := by
    have h := sum_map_filter_add_sum_map_filter_not P.roots
      (fun α ↦ Real.posLog (r / ‖α‖)) (fun α : ℂ ↦ α ≠ 0 ∧ ‖α‖ < r)
    have h0 : ((P.roots.filter (fun α : ℂ ↦ ¬ (α ≠ 0 ∧ ‖α‖ < r))).map
        (fun α ↦ Real.posLog (r / ‖α‖))).sum = 0 := by
      apply sum_eq_zero_of_forall_eq_zero
      intro x hx
      rw [Multiset.mem_map] at hx
      obtain ⟨α, hα, rfl⟩ := hx
      rw [Multiset.mem_filter] at hα
      obtain ⟨-, hαnot⟩ := hα
      by_cases hα0 : α = 0
      · rw [hα0]
        simp
      · have hαge : r ≤ ‖α‖ := by
          by_contra hlt
          push Not at hlt
          exact hαnot ⟨hα0, hlt⟩
        have hαpos : (0 : ℝ) < ‖α‖ := norm_pos_iff.mpr hα0
        rw [Real.posLog_eq_zero_iff, abs_of_nonneg (by positivity),
          div_le_one hαpos]
        exact hαge
    rw [h, h0, add_zero]
  -- There are at most `D - s` contributing roots.
  have hcard : (P.roots.filter (fun α : ℂ ↦ α ≠ 0 ∧ ‖α‖ < r)).card
      ≤ D - P.natTrailingDegree := by
    have hA0 : ((P.roots.filter (fun α : ℂ ↦ ‖α‖ < r)).filter
        (fun α : ℂ ↦ α = 0)).card = P.natTrailingDegree := by
      have heq : (P.roots.filter (fun α : ℂ ↦ ‖α‖ < r)).filter (fun α : ℂ ↦ α = 0)
          = P.roots.filter (fun α : ℂ ↦ α = 0) := by
        rw [Multiset.filter_filter]
        apply Multiset.filter_congr
        intro α _
        constructor
        · intro h
          exact h.1
        · intro h
          refine ⟨h, ?_⟩
          rw [h]
          simp [hr0]
      rw [heq]
      have hflip : P.roots.filter (fun α : ℂ ↦ α = 0)
          = P.roots.filter (fun α : ℂ ↦ 0 = α) := by
        apply Multiset.filter_congr
        intro α _
        exact eq_comm
      rw [hflip, ← Multiset.count_eq_card_filter_eq]
      exact count_zero_roots_eq_natTrailingDegree P hP
    have hcardA := congrArg Multiset.card (Multiset.filter_add_not
      (p := fun α : ℂ ↦ α = 0) (P.roots.filter (fun α : ℂ ↦ ‖α‖ < r)))
    rw [Multiset.card_add] at hcardA
    have hneg : (P.roots.filter (fun α : ℂ ↦ ‖α‖ < r)).filter (fun a : ℂ ↦ ¬ a = 0)
        = (P.roots.filter (fun α : ℂ ↦ ‖α‖ < r)).filter (fun α : ℂ ↦ α ≠ 0) := by
      apply Multiset.filter_congr
      intro α _
      exact Iff.rfl
    rw [hneg] at hcardA
    have hAne : (P.roots.filter (fun α : ℂ ↦ ‖α‖ < r)).filter (fun α : ℂ ↦ α ≠ 0)
        = P.roots.filter (fun α : ℂ ↦ α ≠ 0 ∧ ‖α‖ < r) := by
      rw [Multiset.filter_filter]
    rw [hA0, hAne] at hcardA
    omega
  calc (P.roots.map (fun α ↦ Real.posLog (r / ‖α‖))).sum
      = ((P.roots.filter (fun α : ℂ ↦ α ≠ 0 ∧ ‖α‖ < r)).map
          (fun α ↦ Real.posLog (r / ‖α‖))).sum := hsplit
    _ ≤ (((P.roots.filter (fun α : ℂ ↦ α ≠ 0 ∧ ‖α‖ < r)).map
          (fun α ↦ Real.posLog (r / ‖α‖))).card) • Real.log (r / δ) :=
        Multiset.sum_le_card_nsmul _ _ hterm
    _ = ((P.roots.filter (fun α : ℂ ↦ α ≠ 0 ∧ ‖α‖ < r)).card : ℝ)
          * Real.log (r / δ) := by rw [Multiset.card_map, nsmul_eq_mul]
    _ ≤ ((D : ℝ) - P.natTrailingDegree) * Real.log (r / δ) := by
        apply mul_le_mul_of_nonneg_right _ hlogδ
        rw [← Nat.cast_sub hsD]
        exact_mod_cast hcard

/-! ### Scaled polynomials `P (rX)` -/

/-- Coefficient of the scaled polynomial `P (rX)`. -/
theorem coeff_comp_C_mul_X (P : ℂ[X]) (r : ℝ) (n : ℕ) :
    (P.comp (C (r : ℂ) * X)).coeff n = (r : ℂ) ^ n * P.coeff n := by
  have hterm : ∀ e : ℕ, ∀ a : ℂ,
      (C a * (C (r : ℂ) * X) ^ e).coeff n = if n = e then a * (r : ℂ) ^ e else 0 := by
    intro e a
    rw [mul_pow, ← Polynomial.C_pow, ← mul_assoc, ← Polynomial.C_mul,
      Polynomial.coeff_C_mul_X_pow]
  rw [Polynomial.comp_eq_sum_left, Polynomial.coeff_sum]
  simp_rw [hterm]
  show ∑ e ∈ P.support, (if n = e then P.coeff e * (r : ℂ) ^ e else 0)
      = (r : ℂ) ^ n * P.coeff n
  rw [Finset.sum_ite_eq]
  by_cases hn : n ∈ P.support
  · rw [ite_eq_left hn, mul_comm]
  · rw [ite_eq_right hn, Polynomial.notMem_support_iff.mp hn, mul_zero]

theorem support_comp_C_mul_X (P : ℂ[X]) {r : ℝ} (hr : 0 < r) :
    (P.comp (C (r : ℂ) * X)).support = P.support := by
  ext j
  simp only [Polynomial.mem_support_iff]
  rw [coeff_comp_C_mul_X]
  have hrC : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  exact ⟨fun h h0 ↦ h (by rw [h0, mul_zero]),
    fun h ↦ mul_ne_zero (pow_ne_zero _ hrC) h⟩

theorem natDegree_comp_C_mul_X (P : ℂ[X]) {r : ℝ} (hr : 0 < r) :
    (P.comp (C (r : ℂ) * X)).natDegree = P.natDegree := by
  have hrC : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  rw [Polynomial.natDegree_comp, Polynomial.natDegree_C_mul_X _ hrC, mul_one]

theorem comp_C_mul_X_ne_zero (P : ℂ[X]) (hP : P ≠ 0) {r : ℝ} (hr : 0 < r) :
    P.comp (C (r : ℂ) * X) ≠ 0 := by
  have hrC : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hq : (C (r : ℂ) * X) ≠ 0 :=
    mul_ne_zero (fun hc ↦ hrC (Polynomial.C_eq_zero.mp hc)) Polynomial.X_ne_zero
  rw [Ne, Polynomial.comp_eq_zero_iff]
  push Not
  refine ⟨hP, fun _ h2 ↦ ?_⟩
  have h0 : (C (r : ℂ) * X).coeff 0 = 0 := by simp
  rw [h0] at h2
  exact hq (h2.trans (map_zero C))

/-! ### Lower bound on `log M (P (rX))` from estimate (1) -/

/-- Lower bound on the scaled log-Mahler measure from estimate (1):
`log M (P (rX)) ≥ log ‖b_m‖ + m * log r - m * S - C_m`.
The case `m = natDegree P` uses the leading-coefficient bound directly (the
product in (1) is then empty). -/
theorem logMahlerMeasure_comp_C_mul_X_ge
    (hcontr : ∀ (Q : ℂ[X]) (n : ℕ), Q ≠ 0 → n = Q.natDegree →
      (elimStep Q n).mahlerMeasure ≤ Q.mahlerMeasure)
    (P : ℂ[X]) (m : ℕ) (hm : m ≤ P.natDegree) (hbm : P.coeff m ≠ 0)
    {r : ℝ} (hr : 0 < r) (S : ℝ)
    (hS : ∑ j ∈ P.support.filter (fun j ↦ m < j), (j : ℝ)⁻¹ ≤ S) :
    Real.log ‖P.coeff m‖ + (m : ℝ) * Real.log r - (m : ℝ) * S - tailConstant m
      ≤ (P.comp (C (r : ℂ) * X)).logMahlerMeasure := by
  set Q := P.comp (C (r : ℂ) * X) with hQ
  have hP0 : P ≠ 0 := by
    intro h
    rw [h] at hbm
    simp at hbm
  have hQ0 : Q ≠ 0 := comp_C_mul_X_ne_zero P hP0 hr
  have hQdeg : Q.natDegree = P.natDegree := natDegree_comp_C_mul_X P hr
  have hQsupp : Q.support = P.support := support_comp_C_mul_X P hr
  have hQcoeff : Q.coeff m = (r : ℂ) ^ m * P.coeff m := coeff_comp_C_mul_X P r m
  have hQcoeff0 : Q.coeff m ≠ 0 := by
    rw [hQcoeff]
    exact mul_ne_zero (pow_ne_zero _ (by exact_mod_cast hr.ne')) hbm
  have hnorm : ‖Q.coeff m‖ = (r : ℝ) ^ m * ‖P.coeff m‖ := by
    rw [hQcoeff, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hr]
  have htail : ∑ j ∈ P.support.filter (fun j ↦ m < j), Real.log (1 - (m : ℝ) / (j : ℝ))
      ≥ -((m : ℝ) * S + tailConstant m) := by
    have h := sum_neg_log_one_sub_le m P.support
    rw [Finset.sum_neg_distrib] at h
    have hS' : (m : ℝ) * ∑ j ∈ P.support.filter (fun j ↦ m < j), (j : ℝ)⁻¹
        ≤ (m : ℝ) * S :=
      mul_le_mul_of_nonneg_left hS (Nat.cast_nonneg _)
    linarith [h, hS']
  rcases eq_or_lt_of_le hm with hmeq | hmlt
  · -- `m = natDegree P`: the leading-coefficient bound.
    have hle : ‖Q.coeff m‖ ≤ Q.mahlerMeasure := by
      have hlc : Q.coeff m = Q.leadingCoeff := by
        show Q.coeff m = Q.coeff Q.natDegree
        rw [hQdeg, ← hmeq]
      rw [hlc]
      exact Polynomial.leadingCoeff_le_mahlerMeasure Q
    have hlog : Real.log ‖Q.coeff m‖ ≤ Q.logMahlerMeasure := by
      rw [Polynomial.logMahlerMeasure_eq_log_MahlerMeasure]
      exact Real.log_le_log (norm_pos_iff.mpr hQcoeff0) hle
    have hSC : 0 ≤ (m : ℝ) * S + tailConstant m := by
      have hS0 : 0 ≤ S :=
        le_trans (Finset.sum_nonneg (fun j _ ↦ by positivity)) hS
      have hC : 0 ≤ tailConstant m := tailConstant_nonneg m
      positivity
    rw [hnorm, Real.log_mul (by positivity : (r : ℝ) ^ m ≠ 0)
      (by positivity : ‖P.coeff m‖ ≠ 0), Real.log_pow] at hlog
    linarith [hlog, hSC]
  · -- `m < natDegree P`: estimate (1).
    have hest := mahlerMeasure_ge_of_contraction hcontr Q m
      (by rw [hQdeg]; exact hmlt) hQcoeff0
    rw [hQsupp] at hest
    have hfac_pos : ∀ j ∈ P.support.filter (fun j ↦ m < j),
        0 < 1 - (m : ℝ) / (j : ℝ) := by
      intro j hj
      rw [Finset.mem_filter] at hj
      have hj0 : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 0 < j)
      have hlt : (m : ℝ) / (j : ℝ) < 1 := by
        rw [div_lt_one hj0]
        exact_mod_cast hj.2
      linarith
    have hprod_pos : 0 < ∏ j ∈ P.support.filter (fun j ↦ m < j),
        (1 - (m : ℝ) / (j : ℝ)) := Finset.prod_pos hfac_pos
    have hlog : Real.log (‖Q.coeff m‖ * ∏ j ∈ P.support.filter (fun j ↦ m < j),
          (1 - (m : ℝ) / (j : ℝ))) ≤ Q.logMahlerMeasure := by
      rw [Polynomial.logMahlerMeasure_eq_log_MahlerMeasure]
      exact Real.log_le_log (mul_pos (norm_pos_iff.mpr hQcoeff0) hprod_pos) hest
    rw [Real.log_mul (ne_of_gt (norm_pos_iff.mpr hQcoeff0)) (ne_of_gt hprod_pos),
      Real.log_prod (fun j hj ↦ ne_of_gt (hfac_pos j hj))] at hlog
    rw [hnorm, Real.log_mul (by positivity : (r : ℝ) ^ m ≠ 0)
      (by positivity : ‖P.coeff m‖ ≠ 0), Real.log_pow] at hlog
    linarith [hlog, htail]

/-! ### The root-escape bound (3) -/

/-- The constant in the root-escape bound (3), as a function of the polynomial
`P`, the number `D` of forced roots, the supported index `m` and the root-free
radius `δ`. It is `≥ 1`, so the case `R_{D+1} ≤ 1` is automatic. -/
noncomputable def rootEscapeConstant (P : ℂ[X]) (D m : ℕ) (δ : ℝ) : ℝ :=
  Real.exp ((tailConstant m
    + |Real.log ‖P.trailingCoeff‖ - Real.log ‖P.coeff m‖|
    + ((D : ℝ) - P.natTrailingDegree) * Real.log (1 / δ)) / ((m : ℝ) - D))

/-- The root-escape bound (3) of `PROOF.md` §2, conditional on the one-step
contraction `hcontr` (estimate (1)). `P` plays the role of a Taylor truncation
`P_N`; `D` is the number of forced roots (`D ≥ natTrailingDegree P`); `m > D`
is a supported coefficient index; `δ ∈ (0, 1]` is a radius free of nonzero
roots of `P`; `S` is any upper bound for the reciprocal support sum
`∑_{j ∈ supp P, j > m} 1/j` (in the application, `S = S(N)`). -/
theorem root_escape_bound
    (hcontr : ∀ (Q : ℂ[X]) (n : ℕ), Q ≠ 0 → n = Q.natDegree →
      (elimStep Q n).mahlerMeasure ≤ Q.mahlerMeasure)
    (P : ℂ[X]) (hP : P ≠ 0) (D m : ℕ) (hDm : D < m)
    (hsD : P.natTrailingDegree ≤ D) (hbm : P.coeff m ≠ 0)
    (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hδ : ∀ α ∈ P.roots, α ≠ 0 → δ ≤ ‖α‖)
    (S : ℝ) (hS : ∑ j ∈ P.support.filter (fun j ↦ m < j), (j : ℝ)⁻¹ ≤ S) :
    rootModulus P D ≤ rootEscapeConstant P D m δ
      * Real.exp ((m : ℝ) * S / ((m : ℝ) - D)) := by
  have hm_le : m ≤ P.natDegree := Polynomial.le_natDegree_of_ne_zero hbm
  have hmD : (0 : ℝ) < (m : ℝ) - D := by
    have h : (D : ℝ) < (m : ℝ) := by exact_mod_cast hDm
    linarith
  have hS0 : 0 ≤ S :=
    le_trans (Finset.sum_nonneg (fun j _ ↦ by positivity)) hS
  have hC0 : 0 < rootEscapeConstant P D m δ := by
    unfold rootEscapeConstant
    exact Real.exp_pos _
  have hC1 : 1 ≤ rootEscapeConstant P D m δ := by
    unfold rootEscapeConstant
    rw [Real.one_le_exp_iff]
    apply div_nonneg _ (le_of_lt hmD)
    have h1 : 0 ≤ tailConstant m := tailConstant_nonneg m
    have h2 : 0 ≤ |Real.log ‖P.trailingCoeff‖ - Real.log ‖P.coeff m‖| := abs_nonneg _
    have h3 : 0 ≤ ((D : ℝ) - P.natTrailingDegree) * Real.log (1 / δ) := by
      apply mul_nonneg
      · have hs : (P.natTrailingDegree : ℝ) ≤ D := by exact_mod_cast hsD
        linarith
      · apply Real.log_nonneg
        rw [one_le_div hδ0]
        exact hδ1
    linarith
  have hexp1 : 1 ≤ Real.exp ((m : ℝ) * S / ((m : ℝ) - D)) := by
    rw [Real.one_le_exp_iff]
    exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) hS0) (le_of_lt hmD)
  set r := rootModulus P D with hr_def
  by_cases hr1 : r ≤ 1
  · calc r ≤ 1 := hr1
      _ ≤ rootEscapeConstant P D m δ := hC1
      _ ≤ rootEscapeConstant P D m δ * Real.exp ((m : ℝ) * S / ((m : ℝ) - D)) :=
        le_mul_of_one_le_right hC0.le hexp1
  · push Not at hr1
    have hr0 : 0 < r := by linarith
    have hDcard : D < P.roots.card := by
      rw [Polynomial.splits_iff_card_roots.mp (IsAlgClosed.splits P)]
      omega
    have hcount : (P.roots.filter (fun α ↦ ‖α‖ < r)).card ≤ D :=
      card_roots_lt_rootModulus_le P D hDcard
    have hsum := sum_posLog_roots_le P hP D hsD hr1 hδ0 hδ1 hδ hcount
    have hub := logMahlerMeasure_comp_C_mul_X_of_trailing P hP hr0
    have hlb := logMahlerMeasure_comp_C_mul_X_ge hcontr P m hm_le hbm hr0 S hS
    have hlogδ : Real.log (r / δ) = Real.log r - Real.log δ :=
      Real.log_div (ne_of_gt hr0) (ne_of_gt hδ0)
    have hlog1δ : Real.log (1 / δ) = -Real.log δ := by
      rw [Real.log_div one_ne_zero (ne_of_gt hδ0), Real.log_one, zero_sub]
    have hupper : (P.comp (C (r : ℂ) * X)).logMahlerMeasure
        ≤ Real.log ‖P.trailingCoeff‖ + (P.natTrailingDegree : ℝ) * Real.log r
          + ((D : ℝ) - P.natTrailingDegree) * (Real.log r - Real.log δ) := by
      rw [hub]
      have hsum' := hsum
      rw [hlogδ] at hsum'
      linarith [hsum']
    have hkey : ((m : ℝ) - D) * Real.log r ≤ (m : ℝ) * S + (tailConstant m
        + |Real.log ‖P.trailingCoeff‖ - Real.log ‖P.coeff m‖|
        + ((D : ℝ) - P.natTrailingDegree) * Real.log (1 / δ)) := by
      have hdiff : Real.log ‖P.trailingCoeff‖ - Real.log ‖P.coeff m‖
          ≤ |Real.log ‖P.trailingCoeff‖ - Real.log ‖P.coeff m‖| := le_abs_self _
      rw [hlog1δ]
      linarith [hlb, hupper, hdiff]
    have hlogr : Real.log r ≤ ((m : ℝ) * S + (tailConstant m
        + |Real.log ‖P.trailingCoeff‖ - Real.log ‖P.coeff m‖|
        + ((D : ℝ) - P.natTrailingDegree) * Real.log (1 / δ))) / ((m : ℝ) - D) := by
      rw [le_div_iff₀ hmD, mul_comm (Real.log r) ((m : ℝ) - D)]
      exact hkey
    calc r = Real.exp (Real.log r) := (Real.exp_log hr0).symm
      _ ≤ Real.exp (((m : ℝ) * S + (tailConstant m
              + |Real.log ‖P.trailingCoeff‖ - Real.log ‖P.coeff m‖|
              + ((D : ℝ) - P.natTrailingDegree) * Real.log (1 / δ)))
            / ((m : ℝ) - D)) := Real.exp_le_exp.mpr hlogr
      _ = rootEscapeConstant P D m δ * Real.exp ((m : ℝ) * S / ((m : ℝ) - D)) := by
          unfold rootEscapeConstant
          rw [← Real.exp_add]
          congr 1
          ring

#print axioms pairwise_filter_lt_length_le
#print axioms pairwise_length_filter_lt_le_of_lt
#print axioms card_roots_lt_rootModulus_le
#print axioms card_roots_lt_of_gt_rootModulus
#print axioms count_zero_roots_eq_natTrailingDegree
#print axioms sum_posLog_roots_le
#print axioms coeff_comp_C_mul_X
#print axioms logMahlerMeasure_comp_C_mul_X_ge
#print axioms root_escape_bound

end Erdos517
