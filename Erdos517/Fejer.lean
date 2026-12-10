module

public import Erdos517.Defs
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.PSeries

/-!
# Fejér gaps have unbounded differences

If `n` has Fejér gaps (`∑ 1 / nₖ < ∞`), then the gaps `n_{k+1} - n_k` are
unbounded: bounded gaps would make `nₖ` grow at most linearly, against which
`∑ 1 / nₖ` diverges (harmonic comparison). Combined with Pólya's finite-order
theorem (`Erdos517.Polya.infinite_preimage`), this gives the Fejér +
finite-order case of Erdős 517 as a reduction; the full Fejér variant (no
growth hypothesis) is Biernacki 1928, now proved unconditionally as
`erdos_517.variants.fejer` (`Erdos517/Biernacki.lean`).
-/

@[expose] public section

open Set Filter Topology

namespace Erdos517.Polya

/-- Fejér gaps (`∑ 1 / nₖ < ∞`) have unbounded differences. Elementary: bounded gaps
would make `nₖ` grow at most linearly, against which `∑ 1 / nₖ` diverges. -/
theorem gaps_unbounded_of_hasFejerGaps {n : ℕ → ℕ} (hn : StrictMono n)
    (hsum : Summable (fun k => (n k : ℝ)⁻¹)) (D : ℕ) :
    ∃ᶠ k in atTop, D < n (k + 1) - n k := by
  rw [Filter.frequently_atTop]
  intro K
  by_contra! hsmall
  -- `hsmall : ∀ k ≥ K, n (k + 1) - n k ≤ D`
  rcases Nat.eq_zero_or_pos D with hD0 | hDpos
  · -- `D = 0` contradicts strict monotonicity at `K` itself.
    have h0 := hsmall K (le_refl K)
    have hlt : n K < n (K + 1) := hn (Nat.lt_succ_self K)
    omega
  · -- Linear bound past `K`.
    have hlin : ∀ j, n (K + j) ≤ n K + D * j := by
      intro j
      induction j with
      | zero => simp
      | succ j ih =>
        have h1 := hsmall (K + j) (Nat.le_add_right K j)
        have hm : n (K + j) ≤ n (K + j + 1) := hn.monotone (Nat.le_succ _)
        rw [← add_assoc]
        rw [Nat.mul_succ]
        omega
    -- Tail of the Fejér series, shifted to start at `K + 1` (so every term is positive).
    have htail : Summable (fun j => (n (K + (j + 1)) : ℝ)⁻¹) := by
      have h0 := (summable_nat_add_iff (f := fun k => (n k : ℝ)⁻¹) (K + 1)).mpr hsum
      refine h0.congr (fun j => by rw [show j + (K + 1) = K + (j + 1) by omega])
    -- Comparison series: `∑ 1 / (n K + D * (j+1))` is summable too.
    have hcomp : Summable (fun j => ((n K + D * (j + 1) : ℕ) : ℝ)⁻¹) := by
      apply Summable.of_nonneg_of_le (fun j => by positivity) _ htail
      intro j
      have hpos : (0 : ℝ) < n (K + (j + 1)) := by
        have h1 : 1 ≤ n (K + (j + 1)) :=
          le_trans (by omega : 1 ≤ K + (j + 1)) (hn.id_le _)
        exact_mod_cast h1
      exact inv_anti₀ hpos (by exact_mod_cast hlin (j + 1))
    -- But it dominates a scaled harmonic series, contradiction.
    have hle : ∀ j, n K + D * (j + 1) ≤ (n K + D) * (j + 1) := by
      intro j
      rw [Nat.mul_succ, Nat.mul_succ]
      have h2 : D * j ≤ (n K + D) * j := Nat.mul_le_mul_right j (Nat.le_add_left D (n K))
      omega
    have hscaled : Summable (fun j => ((n K + D : ℕ) : ℝ)⁻¹ * ((j + 1 : ℕ) : ℝ)⁻¹) := by
      apply Summable.of_nonneg_of_le (fun j => by positivity) _ hcomp
      intro j
      have hpos : (0 : ℝ) < (n K + D * (j + 1) : ℕ) := by
        have h1 : 0 < D * (j + 1) := Nat.mul_pos hDpos (Nat.succ_pos j)
        exact_mod_cast Nat.lt_of_lt_of_le h1 (Nat.le_add_left _ _)
      calc ((n K + D : ℕ) : ℝ)⁻¹ * ((j + 1 : ℕ) : ℝ)⁻¹
          = (((n K + D : ℕ) : ℝ) * ((j + 1 : ℕ) : ℝ))⁻¹ := by rw [mul_inv]
        _ = (((n K + D) * (j + 1) : ℕ) : ℝ)⁻¹ := by push_cast; ring
        _ ≤ ((n K + D * (j + 1) : ℕ) : ℝ)⁻¹ :=
            inv_anti₀ hpos (by exact_mod_cast hle j)
    have hne : ((n K + D : ℕ) : ℝ) ≠ 0 := by
      exact_mod_cast (by omega : n K + D ≠ 0)
    have hharmonic : Summable (fun j => ((j + 1 : ℕ) : ℝ)⁻¹) := by
      have h2 := hscaled.mul_left ((n K + D : ℕ) : ℝ)
      simpa only [mul_inv_cancel_left₀ hne] using h2
    -- Shift the harmonic series back to `∑ 1 / n`, which diverges.
    have hdiv : Summable (fun m : ℕ => (m : ℝ)⁻¹) :=
      (summable_nat_add_iff (f := fun m : ℕ => (m : ℝ)⁻¹) 1).mp hharmonic
    exact Real.not_summable_natCast_inv (by simpa using hdiv)

end Erdos517.Polya

namespace Erdos517

/-- Fejér gaps force some gap larger than any given bound. (Corollary of the
frequently-unbounded form above.) -/
theorem fejer_gaps_unbounded_differences {n : ℕ → ℕ} (hn : HasFejerGaps n) (D : ℕ) :
    ∃ k, D < n (k + 1) - n k := by
  obtain ⟨k, -, hk⟩ := (Filter.frequently_atTop.mp
    (Polya.gaps_unbounded_of_hasFejerGaps hn.1 hn.2 D)) 0
  exact ⟨k, hk⟩

end Erdos517
