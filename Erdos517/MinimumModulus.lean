import Erdos517.LowerOrder

/-!
A converse minimum-modulus criterion for a prescribed fiber.
The input is a lower bound only, on a cofinal sequence of circles.
Apply the disk lemma of LowerOrder to the negative logarithm of the
zero-free factor. The finite divisor costs one extra polynomial degree.
-/
open Polynomial Metric Filter Set
namespace Erdos517.Polya

private theorem factor_bound (P : ℂ[X]) {d : ℕ} (hd : P.natDegree ≤ d)
    {s : ℝ} (hs : 1 ≤ s) {v : ℂ} (hv : ‖v‖ = s) :
    ‖P.eval v‖ ≤ (1 + ∑ i ∈ Finset.range (P.natDegree+1), ‖P.coeff i‖) * s^d := by
  rw [eval_eq_sum_range, add_mul, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (le_add_of_nonneg_of_le (by positivity) ?_)
  refine Finset.sum_le_sum fun i hi => ?_
  rw [norm_mul, norm_pow, hv]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hs
    ((Nat.le_of_lt_succ (Finset.mem_range.mp hi)).trans hd)) (norm_nonneg _)

private theorem negative_log_polynomial {P : ℂ[X]} {q : ℂ → ℂ} (hq : Differentiable ℂ q)
    {m : ℕ} (h : ∀ R : ℝ, ∃ s ≥ R, ∀ v : ℂ, ‖v‖ = s →
      Real.exp (-(s^m)) ≤ ‖P.eval v * Complex.exp (q v)‖) :
    ∃ Q : ℂ[X], ∀ v, q v = Q.eval v := by
  let d := max m P.natDegree
  let B := 1 + ∑ i ∈ Finset.range (P.natDegree+1), ‖P.coeff i‖
  have hB : 0 < B := by unfold B; positivity
  have aux : ∀ T : ℝ, ∃ r : ℝ, 1 ≤ r ∧ T ≤ r ∧
      ∀ z ∈ ball (0 : ℂ) (2*r), (-q z).re ≤ Real.log B + (2*r)^(d+1) := by
    intro T
    obtain ⟨s,hs,hm⟩ := h (max 2 (2*T))
    obtain ⟨hs2,hsT⟩ := max_le_iff.mp hs
    have hs0 : 0 < s := by linarith
    have hs1 : 1 ≤ s := by linarith
    refine ⟨s/2,by linarith,by linarith,?_⟩
    rw [show 2*(s/2) = s by ring]
    intro z hz
    apply Real.exp_le_exp.mp
    rw [← Complex.norm_exp]
    refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
      hq.neg.cexp.diffContOnCl (fun v hv => ?_) (subset_closure hz)
    rw [frontier_ball (0 : ℂ) hs0.ne', mem_sphere_zero_iff_norm] at hv
    have hx := hm v hv
    rw [norm_mul,Complex.norm_exp] at hx
    have he : Real.exp (-(q v).re) ≤ ‖P.eval v‖ * Real.exp (s^m) := by
      rw [Real.exp_neg, inv_eq_one_div, div_le_iff₀ (Real.exp_pos _)]
      rw [Real.exp_neg, inv_eq_one_div, div_le_iff₀ (Real.exp_pos _)] at hx
      linarith
    have hp : s^d + s^m ≤ s^(d+1) := by
      rw [pow_succ]
      nlinarith [pow_le_pow_right₀ hs1 (le_max_left m P.natDegree),
        mul_le_mul_of_nonneg_left hs2 (show 0 ≤ s^d by positivity),
        show s^m ≤ s^d from pow_le_pow_right₀ hs1 (le_max_left _ _)]
    change ‖Complex.exp (-q v)‖ ≤ _
    rw [Complex.norm_exp, Complex.neg_re, Real.exp_add, Real.exp_log hB]
    refine he.trans ?_
    calc
      _ ≤ (B * Real.exp (s^d)) * Real.exp (s^m) :=
        mul_le_mul_of_nonneg_right
          ((factor_bound P (show P.natDegree ≤ d from le_max_right _ _) hs1 hv).trans
            (mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (s^d)]) hB.le))
          (Real.exp_pos _).le
      _ ≤ _ := by
        rw [mul_assoc, ← Real.exp_add]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hp) hB.le
  obtain ⟨Q,hQ⟩ := exists_poly_of_cofinal_disks hq.neg aux
  exact ⟨-Q,fun v => by simpa using congrArg Neg.neg (hQ v)⟩

/-- No upper growth condition. A single polynomial scale in a lower
bound on arbitrarily large circles suffices, even for merely unbounded gaps. -/
theorem infinite_of_minimum_modulus {f : ℂ → ℂ} {n : ℕ → ℕ} (hn : StrictMono n)
    (hgap : ∀ D : ℕ, ∃ᶠ k in atTop, D < n (k+1) - n k)
    {a : ℕ → ℂ} (ha : ∀ k, a k ≠ 0) (hf : ∀ z, HasSum (fun k => a k * z ^ n k) (f z))
    (w : ℂ) {m : ℕ} (hm : ∀ R : ℝ, ∃ s ≥ R, ∀ v : ℂ, ‖v‖ = s →
      Real.exp (-(s^m)) ≤ ‖f v - w‖) : {x | f x = w}.Infinite := by
  intro hfin
  have hdiff := differentiable_of_hasSum (hasSum_extend hn.injective hf)
  obtain ⟨x,hx⟩ := hfin.exists_notMem
  have hx' : f x - w ≠ 0 := sub_ne_zero.mpr hx
  obtain ⟨P,q,hq,_,he⟩ := exists_poly_mul_exp (hdiff.sub_const w)
    ⟨x,hx'⟩ (by simpa [sub_eq_zero] using hfin)
  have hp : P ≠ 0 := by
    rintro rfl
    exact hx' (by simpa using he x)
  obtain ⟨Q,hQ⟩ := negative_log_polynomial (P := P) (m := m) hq (by
    intro R
    obtain ⟨s,hs,h⟩ := hm R
    exact ⟨s,hs,fun v hv => by rw [← he v]; exact h v hv⟩)
  have eq (v : ℂ) : f v = w + P.eval v * Complex.exp (Q.eval v) := by
    rw [← hQ v, ← he v]
    simp
  obtain ⟨coef,blank⟩ := taylorCoeff_of_lacunary hn.injective hf
  obtain ⟨D,T,h⟩ := eq_zero_of_window P Q hp w _ (coeffIdentity_of_eq P Q w eq)
  obtain ⟨k,hk,hT⟩ := ((hgap D).and_eventually (eventually_ge_atTop T)).exists
  have hzero := h (n (k+1)) (hT.trans ((hn.id_le k).trans (hn.monotone (Nat.le_succ k))))
    (by
      intro j hj hj'
      apply blank
      rintro ⟨i,rfl⟩
      have hki : n k < n i := by omega
      have := hn.lt_iff_lt.mp hki
      have := hn.lt_iff_lt.mp hj'
      omega)
  rw [coef] at hzero
  exact ha _ hzero

theorem deep_troughs {f : ℂ → ℂ} {n : ℕ → ℕ} (hn : HasFabryGaps n)
    {a : ℕ → ℂ} (ha : ∀ k, a k ≠ 0) (hf : ∀ z, HasSum (fun k => a k * z ^ n k) (f z))
    (w : ℂ) (hfin : {x | f x = w}.Finite) (m : ℕ) :
    ∀ᶠ r : ℝ in atTop, ∃ v : ℂ, ‖v‖ = r ∧ ‖f v - w‖ < Real.exp (-(r^m)) := by
  by_contra h
  apply infinite_of_minimum_modulus hn.1 (gaps_unbounded_of_hasFabryGaps hn.1 hn.2)
    ha hf w (m := m) _ hfin
  intro R
  obtain ⟨r,hr,hR⟩ := ((not_eventually.mp h).and_eventually (eventually_ge_atTop R)).exists
  exact ⟨r,hR,fun v hv => le_of_not_gt fun hlt => hr ⟨v,hv,hlt⟩⟩

end Erdos517.Polya
