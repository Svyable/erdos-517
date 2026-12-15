module

public import Erdos517Fejer.Step

/-!
# Partial sums and the operator iterates `S K J`
-/

open Complex Metric Set Polynomial Real Finset Filter

@[expose] public noncomputable section

namespace E517

/-- Product of the multipliers `1 - e k / e l` over `l ∈ [J, K)`. -/
def mult (e : ℕ → ℕ) (K J k : ℕ) : ℝ := ∏ l ∈ Ico J K, (1 - (e k : ℝ) / (e l : ℝ))

/-- `S K J = b0 + ∑_{k<J} β k · mult · X^(e k)`; `S K K` is the `K`-th partial sum. -/
def S (b0 : ℂ) (β : ℕ → ℂ) (e : ℕ → ℕ) (K J : ℕ) : ℂ[X] :=
  C b0 + ∑ k ∈ range J, C (β k * (mult e K J k : ℂ)) * X ^ (e k)

variable {b0 : ℂ} {β : ℕ → ℂ} {e : ℕ → ℕ}

lemma mult_self (K k : ℕ) : mult e K K k = 1 := by simp [mult]

lemma eval_S (K J : ℕ) (z : ℂ) :
    (S b0 β e K J).eval z = b0 + ∑ k ∈ range J, β k * (mult e K J k : ℂ) * z ^ (e k) := by
  simp [S, eval_finsetSum]

lemma eval_S_self (K : ℕ) (z : ℂ) :
    (S b0 β e K K).eval z = b0 + ∑ k ∈ range K, β k * z ^ (e k) := by
  simp [eval_S, mult_self]

lemma e_pos (he : StrictMono e) (he0 : 1 ≤ e 0) (k : ℕ) : 1 ≤ e k :=
  le_trans he0 (he.monotone (Nat.zero_le k))

lemma z_mul_eval_derivative_S (he : StrictMono e) (he0 : 1 ≤ e 0) (K J : ℕ) (z : ℂ) :
    z * (derivative (S b0 β e K J)).eval z =
      ∑ k ∈ range J, β k * (mult e K J k : ℂ) * (e k : ℂ) * z ^ (e k) := by
  simp only [S, derivative_add, derivative_C, zero_add, derivative_sum, derivative_C_mul_X_pow]
  rw [eval_finsetSum, mul_sum]
  apply sum_congr rfl
  intro k _
  have h1 : e k ≠ 0 := by have := e_pos he he0 k; omega
  have : z * z ^ (e k - 1) = z ^ (e k) := mul_pow_sub_one h1 z
  rw [← this]; simp; ring

lemma mult_succ {J K : ℕ} (hJK : J < K) (k : ℕ) :
    mult e K J k = (1 - (e k : ℝ) / (e J : ℝ)) * mult e K (J + 1) k := by
  unfold mult; rw [prod_eq_prod_Ico_succ_bot hJK]

/-- One application of `Q ↦ Q - z Q' / e J` sends `S K (J+1)` to `S K J`. -/
lemma S_step (he : StrictMono e) (he0 : 1 ≤ e 0) {J K : ℕ} (hJK : J < K) (z : ℂ) :
    (S b0 β e K J).eval z =
      (S b0 β e K (J + 1)).eval z - z * (derivative (S b0 β e K (J + 1))).eval z / (e J : ℂ) := by
  have heJ : (e J : ℂ) ≠ 0 := by
    have := e_pos he he0 J; exact_mod_cast (show e J ≠ 0 by omega)
  have hA : ∑ k ∈ range J, β k * (mult e K J k : ℂ) * z ^ (e k) =
      ∑ k ∈ range J, (β k * (mult e K (J + 1) k : ℂ) * z ^ (e k) -
        β k * (mult e K (J + 1) k : ℂ) * (e k : ℂ) * z ^ (e k) / (e J : ℂ)) := by
    apply sum_congr rfl
    intro k _
    rw [mult_succ hJK k]
    push_cast
    field_simp
  have hlast : β J * (mult e K (J + 1) J : ℂ) * z ^ e J -
      β J * (mult e K (J + 1) J : ℂ) * (e J : ℂ) * z ^ e J / (e J : ℂ) = 0 := by
    field_simp; simp
  rw [z_mul_eval_derivative_S he he0, eval_S, eval_S, sum_range_succ, sum_range_succ,
    add_div, sum_div, hA, sum_sub_distrib]
  linear_combination (-1 : ℂ) * hlast

lemma coeff_S (K J n : ℕ) :
    (S b0 β e K J).coeff n = (if n = 0 then b0 else 0) +
      ∑ k ∈ range J, if n = e k then β k * (mult e K J k : ℂ) else 0 := by
  simp only [S, coeff_add, coeff_C, finsetSum_coeff, coeff_C_mul_X_pow]

lemma mult_ne_zero (he : StrictMono e) {K J k : ℕ} (hk : k < J) : mult e K J k ≠ 0 := by
  unfold mult
  rw [prod_ne_zero_iff]
  intro l hl
  have hkl : k < l := lt_of_lt_of_le hk (mem_Ico.mp hl).1
  have h1 : (e k : ℝ) < e l := by exact_mod_cast he hkl
  have h2 : (0 : ℝ) < e l := lt_of_le_of_lt (Nat.cast_nonneg _) h1
  rw [sub_ne_zero, ne_comm, ne_eq, div_eq_one_iff_eq h2.ne']
  exact h1.ne

lemma mult_nonneg (he : StrictMono e) {K J k : ℕ} (hk : k < J) : 0 ≤ mult e K J k := by
  unfold mult
  apply prod_nonneg
  intro l hl
  have hkl : k < l := lt_of_lt_of_le hk (mem_Ico.mp hl).1
  have h1 : (e k : ℝ) < e l := by exact_mod_cast he hkl
  have h2 : (0 : ℝ) < e l := lt_of_le_of_lt (Nat.cast_nonneg _) h1
  rw [sub_nonneg, div_le_one h2]; exact h1.le

lemma mult_le_one (he : StrictMono e) {K J k : ℕ} (hk : k < J) : mult e K J k ≤ 1 := by
  unfold mult
  apply prod_le_one₀
  · intro l hl
    have hkl : k < l := lt_of_lt_of_le hk (mem_Ico.mp hl).1
    have h1 : (e k : ℝ) < e l := by exact_mod_cast he hkl
    have h2 : (0 : ℝ) < e l := lt_of_le_of_lt (Nat.cast_nonneg _) h1
    rw [sub_nonneg, div_le_one h2]; exact h1.le
  · intro l _
    have : 0 ≤ (e k : ℝ) / e l := by positivity
    linarith

lemma natDegree_S (he : StrictMono e) (hβ : ∀ k, β k ≠ 0) (he0 : 1 ≤ e 0)
    (K J : ℕ) :
    (S b0 β e K (J + 1)).natDegree = e J ∧
      (S b0 β e K (J + 1)).leadingCoeff = β J * (mult e K (J + 1) J : ℂ) := by
  have hcoeff : (S b0 β e K (J + 1)).coeff (e J) = β J * (mult e K (J + 1) J : ℂ) := by
    rw [coeff_S]
    have h0 : e J ≠ 0 := by have := e_pos he he0 J; omega
    simp only [h0, ↓reduceIte, zero_add]
    rw [sum_eq_single J]
    · simp
    · intro k _ hkJ
      rw [ite_eq_right_iff]
      intro h; exact absurd (he.injective h.symm) hkJ
    · intro h; exact absurd (mem_range.mpr (Nat.lt_succ_self J)) h
  have hne : β J * (mult e K (J + 1) J : ℂ) ≠ 0 :=
    mul_ne_zero (hβ J) (by exact_mod_cast mult_ne_zero he (Nat.lt_succ_self J))
  have hdeg : (S b0 β e K (J + 1)).natDegree = e J := by
    apply natDegree_eq_of_le_of_coeff_ne_zero _ (hcoeff ▸ hne)
    rw [natDegree_le_iff_coeff_eq_zero]
    intro n hn
    have hn' : e J < n := by exact_mod_cast hn
    rw [coeff_S]
    have h0 : n ≠ 0 := by omega
    simp only [h0, ↓reduceIte, zero_add]
    apply sum_eq_zero
    intro k hk
    rw [ite_eq_right_iff]
    intro h
    exfalso
    have : e k ≤ e J := he.monotone (Nat.lt_succ_iff.mp (mem_range.mp hk))
    omega
  refine ⟨hdeg, ?_⟩
  rw [leadingCoeff, hdeg, hcoeff]

lemma eval_zero_S (he : StrictMono e) (he0 : 1 ≤ e 0) (K J : ℕ) :
    (S b0 β e K J).eval 0 = b0 := by
  rw [eval_S]
  have : ∀ k ∈ range J, β k * (mult e K J k : ℂ) * (0 : ℂ) ^ (e k) = 0 := by
    intro k _
    have h0 : e k ≠ 0 := by have := e_pos he he0 k; omega
    simp [zero_pow h0]
  rw [sum_eq_zero this, add_zero]

/-- Uniform convergence of partial sums on closed balls. -/
theorem partial_sums_unif (he : StrictMono e) {G : ℂ → ℂ}
    (hG : ∀ z, HasSum (fun k => β k * z ^ (e k)) (G z - b0)) (R : ℝ) (hR : 0 ≤ R)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ K0, ∀ K ≥ K0, ∀ z : ℂ, ‖z‖ ≤ R → ‖(S b0 β e K K).eval z - G z‖ < ε := by
  set w : ℂ := ((2 * (R + 1) : ℝ) : ℂ)
  have hw : ‖w‖ = 2 * (R + 1) := by
    rw [norm_real, Real.norm_of_nonneg (by linarith)]
  have ht := (hG w).summable.tendsto_atTop_zero
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp ht 1 one_pos
  set M : ℝ := 1 + ∑ k ∈ range N, ‖β k * w ^ (e k)‖ with hM
  have hM0 : 0 ≤ M := by positivity
  have hbound : ∀ k, ‖β k‖ * (2 * (R + 1)) ^ (e k) ≤ M := by
    intro k
    have hk : ‖β k * w ^ (e k)‖ = ‖β k‖ * (2 * (R + 1)) ^ (e k) := by
      rw [norm_mul, norm_pow, hw]
    rw [← hk]
    by_cases hkN : k < N
    · have := single_le_sum (f := fun k => ‖β k * w ^ (e k)‖)
        (fun i _ => norm_nonneg _) (mem_range.mpr hkN)
      linarith
    · have := hN k (not_lt.mp hkN)
      rw [dist_zero_right] at this
      have : 0 ≤ ∑ k ∈ range N, ‖β k * w ^ (e k)‖ := sum_nonneg (fun i _ => norm_nonneg _)
      linarith
  have hterm : ∀ z : ℂ, ‖z‖ ≤ R → ∀ k, ‖β k * z ^ (e k)‖ ≤ M * (1 / 2) ^ k := by
    intro z hz k
    rw [norm_mul, norm_pow]
    have h1 : ‖z‖ ^ (e k) ≤ (R + 1) ^ (e k) :=
      pow_le_pow_left₀ (norm_nonneg _) (by linarith) _
    have h2 : ‖β k‖ * (R + 1) ^ (e k) = ‖β k‖ * (2 * (R + 1)) ^ (e k) * (1 / 2) ^ (e k) := by
      rw [mul_assoc, ← mul_pow]; congr 2; ring
    have h3 : (1 / 2 : ℝ) ^ (e k) ≤ (1 / 2) ^ k :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (he.id_le k)
    calc ‖β k‖ * ‖z‖ ^ (e k) ≤ ‖β k‖ * (R + 1) ^ (e k) :=
          mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
      _ = ‖β k‖ * (2 * (R + 1)) ^ (e k) * (1 / 2) ^ (e k) := h2
      _ ≤ M * (1 / 2) ^ k :=
          mul_le_mul (hbound k) h3 (by positivity) hM0
  obtain ⟨K0, hK0⟩ := exists_pow_lt_of_lt_one (show 0 < ε / (2 * M + 1) by positivity)
    (show (1 / 2 : ℝ) < 1 by norm_num)
  refine ⟨K0, fun K hK z hz => ?_⟩
  have hshift := (hasSum_nat_add_iff' K).mpr (hG z)
  have hgeo : HasSum (fun n => M * (1 / 2) ^ K * (1 / 2) ^ n) (M * (1 / 2) ^ K * 2) := by
    have := (hasSum_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).mul_left
      (M * (1 / 2) ^ K)
    convert this using 1; norm_num
  have hle := hshift.norm_le_of_bounded hgeo (fun n => by
    have := hterm z hz (n + K)
    rw [pow_add] at this; linarith [this])
  rw [eval_S_self]
  have heq : b0 + ∑ k ∈ range K, β k * z ^ (e k) - G z =
      -(G z - b0 - ∑ i ∈ range K, β i * z ^ (e i)) := by ring
  rw [heq, norm_neg]
  have hK' : (1 / 2 : ℝ) ^ K ≤ (1 / 2) ^ K0 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hK
  calc _ ≤ M * (1 / 2) ^ K * 2 := hle
    _ ≤ M * (1 / 2) ^ K0 * 2 := by gcongr
    _ ≤ (2 * M + 1) * (1 / 2) ^ K0 := by nlinarith [pow_nonneg (show (0:ℝ) ≤ 1/2 by norm_num) K0]
    _ < (2 * M + 1) * (ε / (2 * M + 1)) := by gcongr
    _ = ε := by field_simp

end E517
