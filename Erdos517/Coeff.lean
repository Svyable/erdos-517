module

public import Mathlib.Analysis.Complex.TaylorSeries
public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Analysis.Analytic.Uniqueness

/-!
# Taylor coefficients of a lacunary entire series

If `f z = ∑ₖ aₖ z^{nₖ}` for every `z`, with `n` injective, then the `m`-th Taylor
coefficient of `f` at `0` is `aₖ` when `m = nₖ` and `0` when `m` is not of the form `nₖ`.
-/

@[expose] public section

open Filter Nat

namespace Erdos517.Polya

/-- The `m`-th Taylor coefficient of `f` at the origin. -/
noncomputable def taylorCoeff (f : ℂ → ℂ) (m : ℕ) : ℂ := (m ! : ℂ)⁻¹ * iteratedDeriv m f 0

/-- A power series that converges everywhere is a power series expansion on the whole plane. -/
theorem hasFPowerSeriesOnBall_of_hasSum {d : ℕ → ℂ} {f : ℂ → ℂ}
    (h : ∀ z : ℂ, HasSum (fun m => d m * z ^ m) (f z)) :
    HasFPowerSeriesOnBall f (FormalMultilinearSeries.ofScalars ℂ d) 0 ⊤ := by
  set p := FormalMultilinearSeries.ofScalars ℂ d
  have hrad : p.radius = ⊤ := by
    refine ENNReal.eq_top_of_forall_nnreal_le fun r => ?_
    have ht : Tendsto (fun m => d m * ((r : ℝ) : ℂ) ^ m) atTop (nhds 0) :=
      (h (r : ℝ)).summable.tendsto_atTop_zero
    obtain ⟨C, hC⟩ := ht.norm.bddAbove_range
    refine p.le_radius_of_bound C fun m => ?_
    have := hC ⟨m, rfl⟩
    simpa [p, FormalMultilinearSeries.ofScalars_norm, norm_pow, Complex.norm_real] using this
  exact
    { r_le := hrad.ge
      r_pos := ENNReal.zero_lt_top
      hasSum := fun {y} _ => by
        simpa [p, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, mul_comm] using h y }

/-- A power series that converges everywhere defines an entire function. -/
theorem differentiable_of_hasSum {d : ℕ → ℂ} {f : ℂ → ℂ}
    (h : ∀ z : ℂ, HasSum (fun m => d m * z ^ m) (f z)) : Differentiable ℂ f := fun z =>
  ((hasFPowerSeriesOnBall_of_hasSum h).analyticAt_of_mem (by simp)).differentiableAt

/-- A power series that sums to zero everywhere has zero coefficients. -/
theorem eq_zero_of_hasSum_zero {d : ℕ → ℂ} (h : ∀ z : ℂ, HasSum (fun m => d m * z ^ m) 0) :
    d = 0 := by
  have hp := (hasFPowerSeriesOnBall_of_hasSum (f := fun _ => (0 : ℂ)) h).hasFPowerSeriesAt.eq_zero
  exact (FormalMultilinearSeries.ofScalars_series_eq_zero (E := ℂ)).mp hp

/-- Re-index a lacunary series as an ordinary power series. -/
theorem hasSum_extend {n : ℕ → ℕ} (hn : Function.Injective n) {a : ℕ → ℂ} {f : ℂ → ℂ}
    (hsum : ∀ z, HasSum (fun k => a k * z ^ n k) (f z)) (z : ℂ) :
    HasSum (fun m => Function.extend n a 0 m * z ^ m) (f z) := by
  have hx : (fun m => Function.extend n a 0 m * z ^ m) =
      Function.extend n (fun k => a k * z ^ n k) 0 := by
    funext m
    by_cases hm : ∃ k, n k = m
    · obtain ⟨k, rfl⟩ := hm
      simp [hn.extend_apply]
    · simp [Function.extend_apply' _ _ _ hm]
  rw [hx, hasSum_extend_zero hn]
  exact hsum z

/-- Two power series expansions of the same function on `ℂ` have equal coefficients. -/
theorem taylorCoeff_eq_of_hasSum {f : ℂ → ℂ} (hf : Differentiable ℂ f) {e : ℕ → ℂ}
    (he : ∀ z, HasSum (fun m => e m * z ^ m) (f z)) (m : ℕ) : e m = taylorCoeff f m := by
  have ht : ∀ z, HasSum (fun m => taylorCoeff f m * z ^ m) (f z) := fun z => by
    have := Complex.hasSum_taylorSeries_of_entire hf 0 z
    simpa [taylorCoeff, smul_eq_mul, mul_comm, mul_left_comm, mul_assoc] using this
  have h0 := eq_zero_of_hasSum_zero (d := fun m => e m - taylorCoeff f m) fun z => by
    simpa [sub_mul] using (he z).sub (ht z)
  exact sub_eq_zero.mp (congrFun h0 m)

/-- Taylor coefficients of a lacunary series. -/
theorem taylorCoeff_of_lacunary {f : ℂ → ℂ} {n : ℕ → ℕ}
    (hn : Function.Injective n) {a : ℕ → ℂ} (hsum : ∀ z, HasSum (fun k => a k * z ^ n k) (f z)) :
    (∀ k, taylorCoeff f (n k) = a k) ∧ (∀ m, m ∉ Set.range n → taylorCoeff f m = 0) := by
  have he := hasSum_extend hn hsum
  have hf := differentiable_of_hasSum he
  refine ⟨fun k => ?_, fun m hm => ?_⟩
  · rw [← taylorCoeff_eq_of_hasSum hf he]; simp [hn.extend_apply]
  · rw [← taylorCoeff_eq_of_hasSum hf he]
    simp [Function.extend_apply' _ _ _ (by simpa [Set.mem_range] using hm)]

end Erdos517.Polya
