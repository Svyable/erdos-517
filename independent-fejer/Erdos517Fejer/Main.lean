module

public import Erdos517Fejer.Core
public import Erdos517Fejer.Defs

/-!
# Erdős Problem 517, Fejér-gap variant: reduction to the core theorem
-/

open Set Filter Topology

public section

namespace E517

open Complex

/-- Shift lemma: a gap series whose first coefficient is nonzero has infinitely many zeros. -/
theorem shift_zeros {a : ℕ → ℂ} {n : ℕ → ℕ} {F : ℂ → ℂ} (ha : ∀ k, a k ≠ 0)
    (hn : StrictMono n) (hsum : Summable (fun k => (n k : ℝ)⁻¹))
    (hF : ∀ x, HasSum (fun k => a k * x ^ n k) (F x)) :
    {x : ℂ | F x = 0}.Infinite := by
  set p := n 0 with hp
  set β : ℕ → ℂ := fun k => a (k + 1) with hβ
  set e : ℕ → ℕ := fun k => n (k + 1) - p with he_def
  have hnp : ∀ k, p < n (k + 1) := fun k => hn (Nat.succ_pos k)
  have he : StrictMono e := by
    intro i j hij
    have h1 : n (i + 1) < n (j + 1) := hn (by omega)
    have h2 := hnp i
    simp only [he_def]; omega
  have he0 : 1 ≤ e 0 := by have := hnp 0; simp only [he_def]; omega
  have hepos : ∀ k, 1 ≤ e k := fun k => by have := hnp k; simp only [he_def]; omega
  have hadd : ∀ k, p + e k = n (k + 1) := fun k => by have := hnp k; simp only [he_def]; omega
  have hsum' : Summable (fun k => (e k : ℝ)⁻¹) := by
    have h1 : Summable (fun k => ((p : ℝ) + 1) * (n (k + 1) : ℝ)⁻¹) :=
      ((summable_nat_add_iff 1).mpr hsum).mul_left _
    refine h1.of_nonneg_of_le (fun k => by positivity) (fun k => ?_)
    have hek : (1 : ℝ) ≤ e k := by exact_mod_cast hepos k
    have hn' : (n (k + 1) : ℝ) = p + e k := by exact_mod_cast (hadd k).symm
    rw [hn', ← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by linarith) (by positivity)]
    nlinarith [Nat.cast_nonneg (α := ℝ) p]
  have hsummable : ∀ x : ℂ, Summable (fun k => β k * x ^ e k) := by
    intro x
    by_cases hx : x = 0
    · have : (fun k => β k * x ^ e k) = fun _ => 0 := by
        funext k; rw [hx, zero_pow (by have := hepos k; omega), mul_zero]
      rw [this]; exact summable_zero
    · have h1 := ((hasSum_nat_add_iff' 1).mpr (hF x)).summable.mul_left (x ^ p)⁻¹
      convert h1 using 1
      funext k
      simp only [hβ]
      rw [← hadd k, pow_add]
      field_simp
  set b0 := a 0
  set G : ℂ → ℂ := fun x => b0 + ∑' k, β k * x ^ e k with hG_def
  have hG : ∀ x, HasSum (fun k => β k * x ^ e k) (G x - b0) := by
    intro x; simp only [hG_def, add_sub_cancel_left]; exact (hsummable x).hasSum
  have hcore := core (ha 0) (fun k => ha (k + 1)) he he0 hsum' hG
  apply hcore.mono
  intro x hx
  simp only [Set.mem_ofPred_eq] at hx ⊢
  have hx0 : x ≠ 0 := by
    intro h; rw [h] at hx
    have := (hG 0).tsum_eq
    have hz : (fun k => β k * (0 : ℂ) ^ e k) = fun _ => 0 := by
      funext k; rw [zero_pow (by have := hepos k; omega), mul_zero]
    rw [hz, tsum_zero, hx, zero_sub] at this
    exact ha 0 (neg_eq_zero.mp this.symm)
  have h1 := (hasSum_nat_add_iff' 1).mpr (hF x)
  have h2 := (hG x).mul_left (x ^ p)
  have h3 : (fun k => x ^ p * (β k * x ^ e k)) = fun k => a (k + 1) * x ^ n (k + 1) := by
    funext k; simp only [hβ]; rw [← hadd k, pow_add]; ring
  rw [h3] at h2
  have h4 := h2.unique h1
  rw [hx, Finset.sum_range_one] at h4
  have : F x = x ^ p * (0 - b0) + a 0 * x ^ n 0 := by rw [h4]; ring
  rw [this, ← hp]; ring

end E517

namespace E517

/-- If `f(z) = ∑ aₖzⁿₖ` is an entire function (with `aₖ ≠ 0` for all `k`) such that `∑ 1 / nₖ < ∞`,
then `f` assumes every value infinitely often. This theorem is proved in [Bi28]. -/
theorem fejer {f : ℂ → ℂ} {n : ℕ → ℕ} (hn : HasFejerGaps n) {a : ℕ → ℂ}
    (ha : ∀ k, a k ≠ 0) (hf : ∀ z, HasSum (fun k => a k * z ^ n k) (f z)) (z : ℂ) :
    {x : ℂ | f x = z}.Infinite := by
  obtain ⟨hmono, hsum⟩ := hn
  have hset : {x : ℂ | f x = z} = {x : ℂ | f x - z = 0} := by
    ext x; simp [sub_eq_zero]
  rw [hset]
  have hsum1 : Summable (fun k => (n (k + 1) : ℝ)⁻¹) := (summable_nat_add_iff 1).mpr hsum
  have hmono1 : StrictMono (fun k => n (k + 1)) := hmono.comp (fun _ _ h => Nat.succ_lt_succ h)
  have hshift : ∀ x, HasSum (fun k => a (k + 1) * x ^ n (k + 1)) (f x - a 0 * x ^ n 0) := by
    intro x
    have := (hasSum_nat_add_iff' 1).mpr (hf x)
    rwa [Finset.sum_range_one] at this
  by_cases hn0 : n 0 = 0
  · have hn1 : 1 ≤ n 1 := by have := hmono (Nat.zero_lt_one); omega
    by_cases ha0 : a 0 = z
    · -- `f - z = ∑_{k ≥ 1} a k x^(n k)`
      apply shift_zeros (fun k => ha (k + 1)) hmono1 hsum1
      intro x
      have := hshift x
      rwa [hn0, pow_zero, mul_one, ha0] at this
    · -- core directly with `b0 = a 0 - z`
      apply core (b0 := a 0 - z) (sub_ne_zero.mpr ha0) (fun k => ha (k + 1)) hmono1 hn1 hsum1
      intro x
      have := hshift x
      rw [hn0, pow_zero, mul_one] at this
      convert this using 1; ring
  · have hn0' : 1 ≤ n 0 := by omega
    by_cases hz : z = 0
    · subst hz
      apply shift_zeros ha hmono hsum
      intro x; simpa using hf x
    · apply core (b0 := -z) (neg_ne_zero.mpr hz) ha hmono hn0' hsum
      intro x
      convert hf x using 1; ring

end E517

end
