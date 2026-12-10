module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Complex.Basic

/-!
# Erdős Problem 517, finite-order case: the statement

Erdős Problem 517 asks whether an entire function `f(z) = ∑ aₖ z^{nₖ}` with every `aₖ ≠ 0` and
`nₖ / k → ∞` (Fabry gaps) takes every value infinitely often. It is open. The statement below adds
the hypothesis that `f` has finite order, stated as `‖f z‖ ≤ C exp (‖z‖ ^ ρ)` for a natural `ρ`;
under that hypothesis the answer is yes (Pólya, Math. Z. 29 (1929)).

`HasFabryGaps` and the shape of the statement are copied from Formal Conjectures
(`FormalConjecturesForMathlib/Analysis/HasGaps.lean` and `FormalConjectures/ErdosProblems/517.lean`,
Apache-2.0, The Formal Conjectures Authors); only the finite-order hypothesis `hord` is new.
-/

@[expose] public section

open Set Filter Topology

/-- A sequence of natural numbers `n₀ < n₁ < ...` is said to have Fabry gaps if `nₖ / k → ∞`.
This is the terminology adopted in [Wa01] and some other sources. -/
def HasFabryGaps (n : ℕ → ℕ) : Prop := StrictMono n ∧ Tendsto (fun k => n k / (k : ℝ)) atTop atTop

/-- A sequence of natural numbers `n₀ < n₁ < ...` is said to have Fejér gaps if `∑ 1 / nₖ < ∞`.
Copied verbatim from Formal Conjectures (`FormalConjecturesForMathlib/Analysis/HasGaps.lean`,
Apache-2.0, The Formal Conjectures Authors). -/
def HasFejerGaps (n : ℕ → ℕ) : Prop := StrictMono n ∧ Summable (fun k => (n k : ℝ)⁻¹)

namespace Erdos517

/-- **Erdős 517, finite-order case (Pólya 1929).** -/
theorem erdos_517.variants.finite_order {f : ℂ → ℂ} {n : ℕ → ℕ} (hn : HasFabryGaps n)
    {a : ℕ → ℂ} (ha : ∀ k, a k ≠ 0) (hf : ∀ z, HasSum (fun k => a k * z ^ n k) (f z))
    (hord : ∃ (ρ : ℕ) (C : ℝ), ∀ z, ‖f z‖ ≤ C * Real.exp (‖z‖ ^ ρ)) (z : ℂ) :
    {x : ℂ | f x = z}.Infinite := by
  sorry

/-- Finite lower order suffices; exact statement from Formal Conjectures PR #9698
(The Formal Conjectures Authors, Apache-2.0), crediting Sons (1970), Corollary 5. -/
theorem erdos_517.variants.finite_lower_order {f : ℂ → ℂ} {n : ℕ → ℕ} (hn : HasFabryGaps n)
    {a : ℕ → ℂ} (ha : ∀ k, a k ≠ 0) (hf : ∀ z, HasSum (fun k => a k * z ^ n k) (f z))
    (hlower : ∃ ρ : ℝ, 0 < ρ ∧ ∀ R : ℝ, ∃ r : ℝ,
      1 ≤ r ∧ R ≤ r ∧ ∀ w : ℂ, ‖w‖ = r → ‖f w‖ ≤ Real.exp (r ^ ρ)) (z : ℂ) :
    {x : ℂ | f x = z}.Infinite := by
  sorry

/-- **Fejér gaps with finite order.** This is a corollary of the finite-order result,
not the unrestricted Fejér-gap theorem. -/
theorem erdos_517.variants.fejer_of_finite_order {f : ℂ → ℂ} {n : ℕ → ℕ} (hn : HasFejerGaps n)
    {a : ℕ → ℂ} (ha : ∀ k, a k ≠ 0) (hf : ∀ z, HasSum (fun k => a k * z ^ n k) (f z))
    (hord : ∃ (ρ : ℕ) (C : ℝ), ∀ z, ‖f z‖ ≤ C * Real.exp (‖z‖ ^ ρ)) (z : ℂ) :
    {x : ℂ | f x = z}.Infinite := by
  sorry

end Erdos517
