module

public import Erdos517Fejer.Bounds

/-!
# Core theorem

If `G z = b0 + ∑ β k z^(e k)` with `b0 ≠ 0`, all `β k ≠ 0`, `1 ≤ e 0`, `e` strictly increasing
and `∑ 1/e k < ∞`, then `G` has infinitely many zeros.
-/

open Complex Metric Set Polynomial Real Finset Filter

@[expose] public noncomputable section

namespace E517

theorem core {b0 : ℂ} {β : ℕ → ℂ} {e : ℕ → ℕ} {G : ℂ → ℂ}
    (hb0 : b0 ≠ 0) (hβ : ∀ k, β k ≠ 0) (he : StrictMono e) (he0 : 1 ≤ e 0)
    (hsum : Summable (fun k => (e k : ℝ)⁻¹))
    (hG : ∀ z, HasSum (fun k => β k * z ^ (e k)) (G z - b0)) :
    {z | G z = 0}.Infinite := by
  intro hfin
  have hSne : ∀ K J, S b0 β e K J ≠ 0 := fun K J h => by
    have := eval_zero_S (b0 := b0) (β := β) he he0 K J
    rw [h, eval_zero] at this; exact hb0 this.symm
  -- Step 1: all zeros lie in a disk
  obtain ⟨C0, hC0⟩ := isBounded_iff_forall_norm_le.mp hfin.isBounded
  set ρ0 : ℝ := max C0 0 + 1 with hρ0_def
  have hρ0 : 0 < ρ0 := by positivity
  have hzero : ∀ z : ℂ, ρ0 ≤ ‖z‖ → G z ≠ 0 := fun z hz h0 => by
    have := hC0 z h0
    have := le_max_left C0 0
    linarith
  -- Step 2: the root count of partial sums in `‖z‖ < ρ0` stabilises
  obtain ⟨μ0, hμ0, hμ0b⟩ := annulus_min hρ0 le_rfl (limit_continuousOn (b0 := b0) he hG ρ0 hρ0.le)
    (fun z h1 _ => hzero z h1)
  obtain ⟨K0, hK0⟩ := partial_sums_unif (b0 := b0) he hG ρ0 hρ0.le
    (show 0 < μ0 / 4 by positivity)
  set m := ((S b0 β e K0 K0).roots.filter (fun r => ‖r‖ < ρ0)).card with hm
  have hcount : ∀ K ≥ K0, ((S b0 β e K K).roots.filter (fun r => ‖r‖ < ρ0)).card = m := by
    intro K hK
    apply card_roots_eq_of_re_pos (hSne K K) (hSne K0 K0) hρ0
    intro z hz
    have hz' : ‖z‖ = ρ0 := by simpa [mem_sphere, dist_zero_right] using hz
    apply re_div_pos_of_norm_sub_lt
    have h1 := hK0 K hK z hz'.le
    have h2 := hK0 K0 le_rfl z hz'.le
    have h3 := hμ0b z hz'.ge hz'.le
    have h4 : ‖(S b0 β e K K).eval z - (S b0 β e K0 K0).eval z‖ ≤
        ‖(S b0 β e K K).eval z - G z‖ + ‖(S b0 β e K0 K0).eval z - G z‖ := by
      calc _ = ‖((S b0 β e K K).eval z - G z) - ((S b0 β e K0 K0).eval z - G z)‖ := by
            congr 1; ring
        _ ≤ _ := norm_sub_le _ _
    have h5 : ‖G z‖ ≤ ‖(S b0 β e K0 K0).eval z‖ + ‖(S b0 β e K0 K0).eval z - G z‖ := by
      calc ‖G z‖ = ‖(S b0 β e K0 K0).eval z - ((S b0 β e K0 K0).eval z - G z)‖ := by
            congr 1; ring
        _ ≤ _ := norm_sub_le _ _
    linarith
  -- Step 3: choose `j` and the constants
  set j := 2 * m + 1 with hj_def
  have hj : 2 * m < e j := lt_of_lt_of_le (show 2 * m < j by omega) (he.id_le j)
  set T : ℝ := ∑' k, (e k : ℝ)⁻¹ with hT_def
  have hT : 0 ≤ T := tsum_nonneg (fun k => by positivity)
  set ρs : ℝ := ρ0 * Real.exp ((6 * m + 2) * T) with hρs_def
  have hρs : 0 < ρs := by positivity
  set c : ℝ := Real.exp (-(((e j : ℝ) + 1) * e j * T)) with hc_def
  have hc : 0 < c := Real.exp_pos _
  set σ : ℝ := ∑ k ∈ range (j + 1), ‖β k‖ with hσ_def
  have hσ : 0 ≤ σ := sum_nonneg (fun k _ => norm_nonneg _)
  have hb0n : 0 < ‖b0‖ := norm_pos_iff.mpr hb0
  set δ : ℝ := min 1 (‖b0‖ / (1 + σ)) with hδ_def
  have hδ : 0 < δ := lt_min one_pos (by positivity)
  have hβj : 0 < ‖β j‖ := norm_pos_iff.mpr (hβ j)
  set X : ℝ := ‖β j‖ * c * δ ^ m with hX_def
  have hX : 0 < X := by positivity
  set B : ℝ := ‖b0‖ / X with hB_def
  set Rb : ℝ := max (ρs + 1) (B + 1) with hRb_def
  have hRb1 : ρs + 1 ≤ Rb := le_max_left _ _
  have hRb2 : B + 1 ≤ Rb := le_max_right _ _
  have hRb_one : 1 ≤ Rb := by linarith
  have hρ0Rb : ρ0 ≤ Rb := by
    have : ρ0 ≤ ρs := by
      rw [hρs_def]
      exact le_mul_of_one_le_right hρ0.le (Real.one_le_exp (by positivity))
    linarith
  -- Step 4: partial sums have no roots in the annulus `ρ0 ≤ ‖z‖ ≤ Rb`
  obtain ⟨μ1, hμ1, hμ1b⟩ := annulus_min hρ0 hρ0Rb
    (limit_continuousOn (b0 := b0) he hG Rb (by linarith)) (fun z h1 _ => hzero z h1)
  obtain ⟨K1, hK1⟩ := partial_sums_unif (b0 := b0) he hG Rb (by linarith) hμ1
  set K := K0 + K1 + j + 1 with hK_def
  have hInv0 : Inv (S b0 β e K K) ρ0 Rb m := by
    refine ⟨hSne K K, hcount K (by omega), ?_⟩
    intro r hr
    by_cases h1 : ‖r‖ < ρ0
    · exact Or.inl h1
    · right
      by_contra h2
      push Not at h1 h2
      have h3 := hK1 K (by omega) r h2.le
      rw [(mem_roots (hSne K K)).mp hr, zero_sub, norm_neg] at h3
      have := hμ1b r h1 h2.le
      linarith
  -- Step 5: descend with the operators
  set rad : ℕ → ℝ := fun J => ρ0 * ∏ l ∈ Ico J K, (1 + (3 * (m : ℝ) + 1) / ((e l : ℝ) - m))
    with hrad_def
  have hel : ∀ l, j + 1 ≤ l → 2 * m < e l := fun l hl =>
    lt_of_lt_of_le hj (he.monotone (by omega))
  have hrad_le : ∀ J, j + 1 ≤ J → rad J ≤ ρs := by
    intro J hJ
    simp only [hrad_def, hρs_def]
    apply mul_le_mul_of_nonneg_left _ hρ0.le
    exact growth_bound hsum m _ (fun l hl => hel l (le_trans hJ (mem_Ico.mp hl).1))
  have hrad_pos : ∀ J, j + 1 ≤ J → 0 < rad J := by
    intro J hJ
    simp only [hrad_def]
    apply mul_pos hρ0
    apply prod_pos
    intro l hl
    have h1 : (2 * m : ℝ) < e l := by exact_mod_cast hel l (le_trans hJ (mem_Ico.mp hl).1)
    have : (0 : ℝ) < (e l : ℝ) - m := by linarith [Nat.cast_nonneg (α := ℝ) m]
    positivity
  have hdesc : ∀ n J, J + n = K → j + 1 ≤ J → Inv (S b0 β e K J) (rad J) Rb m := by
    intro n
    induction n with
    | zero =>
      intro J hJ _
      simp only [add_zero] at hJ
      subst hJ
      have : rad K = ρ0 := by simp [hrad_def]
      rw [this]; exact hInv0
    | succ n ih =>
      intro J hJ hjJ
      have hJK : J < K := by omega
      have hIH := ih (J + 1) (by omega) (by omega)
      have hdeg := (natDegree_S (b0 := b0) he hβ he0 K J).1
      have hmd : m < e J := by have := hel J hjJ; omega
      apply inv_step hIH hdeg hmd (hrad_pos (J + 1) (by omega))
      · simp only [hrad_def]
        rw [prod_eq_prod_Ico_succ_bot hJK]
        ring
      · have := hrad_le J hjJ; linarith
      · exact S_step he he0 hJK
  have hInvQ := hdesc (K - (j + 1)) (j + 1) (by omega) le_rfl
  -- Step 6: the contradiction from the product of the roots
  set Q := S b0 β e K (j + 1) with hQ_def
  obtain ⟨hdegQ, hleadQ⟩ := natDegree_S (b0 := b0) he hβ he0 K j
  have hδroot : ∀ r ∈ Q.roots, δ ≤ ‖r‖ := by
    intro r hr
    by_contra hlt
    push Not at hlt
    have hr1 : ‖r‖ < 1 := lt_of_lt_of_le hlt (min_le_left _ _)
    have h0 := (mem_roots (hSne K (j + 1))).mp hr
    rw [IsRoot, eval_S] at h0
    have hb : b0 = -∑ k ∈ range (j + 1), β k * (mult e K (j + 1) k : ℂ) * r ^ (e k) := by
      linear_combination h0
    have hbound : ‖b0‖ ≤ σ * ‖r‖ := by
      rw [hb, norm_neg, hσ_def, sum_mul]
      refine le_trans (norm_sum_le _ _) (sum_le_sum fun k hk => ?_)
      have hk' : k < j + 1 := mem_range.mp hk
      rw [norm_mul, norm_mul, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg (mult_nonneg he hk')]
      have hm1 := mult_le_one he (K := K) hk'
      have hm0 := mult_nonneg he (K := K) hk'
      have hp : ‖r‖ ^ (e k) ≤ ‖r‖ :=
        pow_le_of_le_one (norm_nonneg _) hr1.le (by have := e_pos he he0 k; omega)
      calc ‖β k‖ * mult e K (j + 1) k * ‖r‖ ^ (e k) ≤ ‖β k‖ * 1 * ‖r‖ := by
            apply mul_le_mul (mul_le_mul_of_nonneg_left hm1 (norm_nonneg _)) hp
              (by positivity) (by positivity)
        _ = ‖β k‖ * ‖r‖ := by ring
    have h1 : σ * ‖r‖ ≤ σ * δ := mul_le_mul_of_nonneg_left hlt.le hσ
    have h2 : δ ≤ ‖b0‖ / (1 + σ) := min_le_right _ _
    have h3 : σ * (‖b0‖ / (1 + σ)) < ‖b0‖ := by
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
      nlinarith
    have h4 : σ * δ ≤ σ * (‖b0‖ / (1 + σ)) := mul_le_mul_of_nonneg_left h2 hσ
    linarith
  have hprod := prod_norm_roots_ge hInvQ hdegQ hδ.le (by linarith) hδroot
  have hvieta := norm_eval_zero_eq Q
  rw [hQ_def, eval_zero_S he he0, hleadQ, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (mult_nonneg he (Nat.lt_succ_self j))] at hvieta
  have hmult := mult_lower he hsum K j
  have hpowRb : Rb ≤ Rb ^ (e j - m) := le_self_pow₀ hRb_one (by omega)
  have hP0 : 0 ≤ ((Q.roots.map fun r => ‖r‖).prod) := by
    apply Multiset.prod_nonneg
    intro x hx
    obtain ⟨r, _, rfl⟩ := Multiset.mem_map.mp hx
    exact norm_nonneg _
  have hfinal : X * Rb ≤ ‖b0‖ := by
    rw [hvieta, hX_def]
    calc ‖β j‖ * c * δ ^ m * Rb ≤ ‖β j‖ * c * (δ ^ m * Rb ^ (e j - m)) := by
          rw [mul_assoc (‖β j‖ * c)]
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul_of_nonneg_left hpowRb (by positivity)
      _ ≤ ‖β j‖ * mult e K (j + 1) j * (Q.roots.map fun r => ‖r‖).prod := by
          apply mul_le_mul _ hprod (by positivity)
            (mul_nonneg (norm_nonneg _) (mult_nonneg he (Nat.lt_succ_self j)))
          exact mul_le_mul_of_nonneg_left hmult (norm_nonneg _)
  have hXB : X * B = ‖b0‖ := by rw [hB_def]; field_simp
  have : X * B < X * Rb := mul_lt_mul_of_pos_left (by linarith) hX
  linarith

end E517
