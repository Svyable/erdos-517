/-
Erdős #517 — the `j log j` barrier test (research, reduction/obstruction).

Status: this file does NOT prove the unrestricted (Fabry) statement.
It proves, in Lean:
  1. The shifted barrier sequence `b j = ⌈j * log (j+2)⌉₊` (the
     `n_j = ⌈j log j⌉` test sequence, shifted so it is defined and
     strictly monotone from `j = 0`) has Fabry gaps.
  2. Its reciprocal series diverges: `¬ Summable (fun j => (b j : ℝ)⁻¹)`.
     Hence `b` is Fabry but NOT Fejér: it lies exactly in the remaining
     open case (Fabry + divergent reciprocals), and any proposed
     criterion for the unrestricted theorem that requires a uniform
     bound on the reciprocal support sum `S(N) = ∑_{j ≤ N} 1 / b j`
     (the uniformity the Biernacki root-escape assembly consumes)
     is falsified already on this sequence: `S(N) → ∞`.
  3. Reduction (labelled): the unrestricted statement is equivalent,
     modulo the proved Fejér variant in this repo
     (`Erdos517.erdos_517.variants.fejer`), to its restriction to
     Fabry sequences with divergent reciprocal sum.  The barrier
     sequence shows that restriction is non-vacuous.

The missing criterion for ALL Fabry supports is therefore not a
uniform `S`-bound; see `BARRIER-517.md` in this directory.
-/
import Erdos517.Biernacki
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real

open Filter Topology

namespace Barrier517

/-- The barrier sequence `b j = ⌈j * log (j+2)⌉₊`, the shifted form of
`⌈j log j⌉`. -/
noncomputable def barrier (j : ℕ) : ℕ := ⌈(j : ℝ) * Real.log (j + 2)⌉₊

private lemma log_ge_one {j : ℕ} (hj : 1 ≤ j) : 1 ≤ Real.log (j + 2 : ℝ) := by
  have h1 : Real.exp 1 ≤ (j + 2 : ℝ) := by
    have he : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
    have h3 : (3 : ℝ) ≤ j + 2 := by
      have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
      linarith
    linarith
  calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ ≤ Real.log (j + 2 : ℝ) :=
        Real.log_le_log (Real.exp_pos 1) h1

private lemma barrier_ge (j : ℕ) : (j : ℝ) * Real.log (j + 2) ≤ barrier j :=
  Nat.le_ceil _

private lemma barrier_lt (j : ℕ) :
    (barrier j : ℝ) < (j : ℝ) * Real.log (j + 2) + 1 := by
  apply Nat.ceil_lt_add_one
  apply mul_nonneg (by positivity)
  apply Real.log_nonneg
  have hj : (0 : ℝ) ≤ j := by positivity
  linarith

private lemma barrier_pos {j : ℕ} (hj : 1 ≤ j) : 0 < barrier j := by
  have h := barrier_ge j
  have hpos : (0 : ℝ) < j * Real.log (j + 2) := by
    have hj' : (0 : ℝ) < j := by exact_mod_cast hj
    exact mul_pos hj' (lt_of_lt_of_le one_pos (log_ge_one hj))
  exact_mod_cast lt_of_lt_of_le hpos h

/-- The barrier sequence is strictly monotone: successive terms of
`j * log (j+2)` differ by more than `1`. -/
theorem barrier_strictMono : StrictMono barrier := by
  apply strictMono_nat_of_lt_succ
  intro j
  have hdiff : (j : ℝ) * Real.log (j + 2) + 1
      ≤ (j + 1 : ℝ) * Real.log (j + 1 + 2) := by
    have hlog : Real.log (j + 2 : ℝ) ≤ Real.log (j + 1 + 2 : ℝ) := by
      apply Real.log_le_log (by positivity)
      have hj : (0 : ℝ) ≤ j := by positivity
      linarith
    have h1 : (1 : ℝ) ≤ Real.log (j + 1 + 2 : ℝ) := by
      have h := log_ge_one (j := j + 1) (by omega)
      push_cast at h
      exact h
    have hj : (0 : ℝ) ≤ j := by positivity
    calc (j : ℝ) * Real.log (j + 2) + 1
        ≤ j * Real.log (j + 1 + 2) + Real.log (j + 1 + 2) := by
          have := mul_le_mul_of_nonneg_left hlog hj
          linarith
      _ = (j + 1 : ℝ) * Real.log (j + 1 + 2) := by ring
  have hge := barrier_ge (j + 1)
  push_cast at hge
  have hlt : (barrier j : ℝ) < barrier (j + 1) :=
    lt_of_lt_of_le (barrier_lt j) (le_trans hdiff hge)
  exact_mod_cast hlt

/-- The barrier sequence has Fabry gaps: `b j / j ≥ log (j+2) → ∞`. -/
theorem barrier_hasFabryGaps : HasFabryGaps barrier := by
  refine ⟨barrier_strictMono, ?_⟩
  refine tendsto_atTop_mono' atTop (f₁ := fun j : ℕ => Real.log (j + 2 : ℝ)) ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with j hj
    have hj' : (0 : ℝ) < j := by exact_mod_cast hj
    rw [le_div_iff₀ hj']
    calc Real.log (j + 2) * j = j * Real.log (j + 2) := by ring
      _ ≤ barrier j := barrier_ge j
  · apply Real.tendsto_log_atTop.comp
    exact tendsto_atTop_mono (fun j => by
      have hj : (0 : ℝ) ≤ j := by positivity
      linarith : ∀ j : ℕ, (j : ℝ) ≤ j + 2) tendsto_natCast_atTop_atTop

private lemma barrier_le_mul {j : ℕ} (hj : 1 ≤ j) :
    (barrier j : ℝ) ≤ j * (Real.log (j + 2) + 1) := by
  have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
  calc (barrier j : ℝ) ≤ j * Real.log (j + 2) + 1 := (barrier_lt j).le
    _ ≤ j * Real.log (j + 2) + j := by linarith
    _ = j * (Real.log (j + 2) + 1) := by ring

/-- The reciprocal series of the barrier sequence diverges, by Cauchy
condensation: the condensed term `2^k / b (2^k)` dominates `1 / (k+3)`. -/
theorem barrier_not_summable_inv :
    ¬ Summable (fun j => (barrier j : ℝ)⁻¹) := by
  intro hsum
  -- Condensed series is summable.
  have hcond : Summable (fun k : ℕ => (2 : ℝ) ^ k * (barrier (2 ^ k) : ℝ)⁻¹) := by
    have h := (summable_condensed_iff_of_eventually_nonneg
      (f := fun j => (barrier j : ℝ)⁻¹)
      (by filter_upwards with j; positivity)
      (by
        filter_upwards [eventually_ge_atTop 1] with j hj
        apply inv_anti₀
        · exact_mod_cast barrier_pos hj
        · exact_mod_cast (barrier_strictMono (Nat.lt_succ_self j)).le)).mpr hsum
    exact h
  -- But it dominates a shifted harmonic series.
  have hdom : ∀ k : ℕ, 1 / (k + 3 : ℝ)
      ≤ (2 : ℝ) ^ k * (barrier (2 ^ k) : ℝ)⁻¹ := by
    intro k
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · have hlog3 : Real.log 3 < 2 := by
        rw [Real.log_lt_iff_lt_exp (by norm_num : (0 : ℝ) < 3)]
        have he : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
        calc (3 : ℝ) < 2.7182818283 ^ 2 := by norm_num
          _ < Real.exp 1 ^ 2 :=
              pow_lt_pow_left₀ he (by norm_num) (by norm_num)
          _ = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num
      have h1 : barrier 1 ≤ 2 := by
        unfold barrier
        rw [Nat.ceil_le]
        push_cast
        norm_num only [Nat.cast_one, one_mul]
        exact hlog3.le
      have hpos : (0 : ℝ) < barrier 1 := by
        exact_mod_cast barrier_pos le_rfl
      have hle : (barrier 1 : ℝ) ≤ 3 := by
        have : (barrier 1 : ℝ) ≤ 2 := by exact_mod_cast h1
        linarith
      norm_num only [pow_zero, Nat.cast_zero, zero_add]
      show 1 / (3 : ℝ) ≤ 1 * (barrier 1 : ℝ)⁻¹
      rw [one_mul, ← one_div]
      exact one_div_le_one_div_of_le hpos hle
    · set m := 2 ^ k with hm
      have hm1 : 1 ≤ m := Nat.one_le_pow k 2 (by norm_num)
      have hlog : Real.log (m + 2 : ℝ) + 1 ≤ k + 3 := by
        have hle : (m + 2 : ℝ) ≤ 2 ^ (k + 2) := by
          rw [hm]
          push_cast
          have h2k : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
          have : (2 : ℝ) ^ (k + 2) = 4 * 2 ^ k := by
            rw [pow_add]; norm_num; ring
          rw [this]
          linarith
        have hlogle : Real.log (m + 2 : ℝ) ≤ (k + 2) * Real.log 2 := by
          calc Real.log (m + 2 : ℝ) ≤ Real.log (2 ^ (k + 2) : ℝ) :=
                Real.log_le_log (by positivity) hle
            _ = (k + 2) * Real.log 2 := by
                rw [Real.log_pow]; push_cast; ring
        have hlog2 : Real.log 2 ≤ 1 := by
          rw [Real.log_le_iff_le_exp (by norm_num : (0 : ℝ) < 2)]
          have he : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
          linarith [Real.exp_pos 1]
        have hk' : (0 : ℝ) ≤ k + 2 := by positivity
        nlinarith [mul_le_mul_of_nonneg_left hlog2 hk']
      have hb : (barrier m : ℝ) ≤ m * (k + 3) := by
        calc (barrier m : ℝ) ≤ m * (Real.log (m + 2) + 1) := barrier_le_mul hm1
          _ ≤ m * (k + 3) := by
              apply mul_le_mul_of_nonneg_left hlog (by positivity)
      have hbpos : (0 : ℝ) < barrier m := by exact_mod_cast barrier_pos hm1
      have hmpos : (0 : ℝ) < m := by positivity
      rw [hm] at hb
      push_cast at hb
      have hk3 : (0 : ℝ) < k + 3 := by positivity
      have h2k : (0 : ℝ) < 2 ^ k := by positivity
      have hinv : (2 ^ k * (k + 3) : ℝ)⁻¹ ≤ (barrier (2 ^ k) : ℝ)⁻¹ :=
        inv_anti₀ hbpos hb
      rw [div_le_iff₀ hk3]
      calc (1 : ℝ) = (2 : ℝ) ^ k * ((2 : ℝ) ^ k * (k + 3))⁻¹ * (k + 3) := by
            field_simp
        _ ≤ 2 ^ k * (barrier (2 ^ k) : ℝ)⁻¹ * (k + 3) := by
            apply mul_le_mul_of_nonneg_right _ hk3.le
            exact mul_le_mul_of_nonneg_left hinv h2k.le
  have hharm : Summable (fun k : ℕ => 1 / (k + 3 : ℝ)) :=
    Summable.of_nonneg_of_le (fun k => by positivity) hdom hcond
  have hharm' : Summable (fun n : ℕ => 1 / ((n + 3 : ℕ) : ℝ)) := by
    convert hharm using 2 with n
    push_cast
    ring_nf
  have : Summable (fun k : ℕ => 1 / (k : ℝ)) :=
    (summable_nat_add_iff (f := fun k : ℕ => 1 / (k : ℝ)) 3).mp hharm'
  exact Real.not_summable_one_div_natCast this

/-- The barrier sequence is Fabry but not Fejér: it lies in the
remaining open case of Erdős #517. -/
theorem barrier_fabry_not_fejer :
    HasFabryGaps barrier ∧ ¬ HasFejerGaps barrier :=
  ⟨barrier_hasFabryGaps, fun h => barrier_not_summable_inv h.2⟩

/-- The reciprocal support sum along the barrier sequence is
unbounded: no uniform `S`-bound of Biernacki type can cover it. -/
theorem barrier_reciprocal_sum_tendsto :
    Tendsto (fun N : ℕ => ∑ j ∈ Finset.range N, (barrier j : ℝ)⁻¹)
      atTop atTop := by
  rw [← not_summable_iff_tendsto_nat_atTop_of_nonneg
    (fun j => by positivity)]
  exact barrier_not_summable_inv

/-- **Reduction (labelled, not a proof of #517).**  Modulo the proved
Fejér variant (`Erdos517.erdos_517.variants.fejer`), the unrestricted
Fabry statement is equivalent to its restriction to Fabry sequences
with divergent reciprocal sum.  The barrier sequence above shows the
restriction is non-vacuous; proving it is exactly the open content. -/
theorem main_iff_divergent_case :
    (∀ {f : ℂ → ℂ} {n : ℕ → ℕ}, HasFabryGaps n →
      ∀ {a : ℕ → ℂ}, (∀ k, a k ≠ 0) →
      (∀ z, HasSum (fun k => a k * z ^ n k) (f z)) →
      ∀ z : ℂ, {x : ℂ | f x = z}.Infinite)
    ↔
    (∀ {f : ℂ → ℂ} {n : ℕ → ℕ}, HasFabryGaps n →
      ¬ Summable (fun k => (n k : ℝ)⁻¹) →
      ∀ {a : ℕ → ℂ}, (∀ k, a k ≠ 0) →
      (∀ z, HasSum (fun k => a k * z ^ n k) (f z)) →
      ∀ z : ℂ, {x : ℂ | f x = z}.Infinite) := by
  constructor
  · intro hmain f n hn _hdiv a ha hf z
    exact hmain hn ha hf z
  · intro hdiv f n hn a ha hf z
    by_cases hsum : Summable (fun k => (n k : ℝ)⁻¹)
    · exact Erdos517.erdos_517.variants.fejer ⟨hn.1, hsum⟩ ha hf z
    · exact hdiv hn hsum ha hf z

#print axioms barrier_hasFabryGaps
#print axioms barrier_not_summable_inv
#print axioms barrier_fabry_not_fejer
#print axioms barrier_reciprocal_sum_tendsto
#print axioms main_iff_divergent_case

end Barrier517
