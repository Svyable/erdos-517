module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Complex.Basic

/-!
# Erdős Problem 517, Fejér-gap variant: the statement

Erdős Problem 517 asks whether an entire function `f(z) = ∑ aₖ z^{nₖ}` with every `aₖ ≠ 0` and
`nₖ / k → ∞` (Fabry gaps) takes every value infinitely often. It is open. The statement below is
the Fejér-gap variant: `n` has Fejér gaps if `∑ 1 / nₖ < ∞`. Under that hypothesis the answer is
yes, with no growth hypothesis on `f` — this is the classical theorem of Biernacki (1928).

`HasFabryGaps`, `HasFejerGaps` and the shape of the statement are copied from Formal Conjectures
(`FormalConjecturesForMathlib/Analysis/HasGaps.lean` and `FormalConjectures/ErdosProblems/517.lean`,
Apache-2.0, The Formal Conjectures Authors). The `fejer` statement below is the Formal
Conjectures `erdos_517.variants.fejer` statement verbatim.
-/

@[expose] public section

open Polynomial Set Filter Topology

/-- A sequence of natural numbers `n₀ < n₁ < ...` is said to have Fabry gaps if `nₖ / k → ∞`.
This is the terminology adopted in [Wa01] and some other sources. -/
def HasFabryGaps (n : ℕ → ℕ) : Prop := StrictMono n ∧ Tendsto (fun k => n k / (k : ℝ)) atTop atTop

/-- A sequence of natural numbers `n₀ < n₁ < ...` is said to have Fejér gaps if `∑ 1 / nₖ < ∞`.
Copied verbatim from Formal Conjectures (`FormalConjecturesForMathlib/Analysis/HasGaps.lean`,
Apache-2.0, The Formal Conjectures Authors). -/
def HasFejerGaps (n : ℕ → ℕ) : Prop := StrictMono n ∧ Summable (fun k => (n k : ℝ)⁻¹)

namespace Erdos517

/-- **Biernacki (1928), Fejér case.** A lacunary entire series with Fejér gaps takes every
value infinitely often. -/
theorem infinite_preimage_of_fejer_gaps {f : ℂ → ℂ} {n : ℕ → ℕ} (hn : HasFejerGaps n)
    {a : ℕ → ℂ} (ha : ∀ k, a k ≠ 0) (hf : ∀ z, HasSum (fun k => a k * z ^ n k) (f z))
    (w : ℂ) :
    {x : ℂ | f x = w}.Infinite := by
  sorry

/-- If `f(z) = ∑ aₖzⁿₖ` is an entire function (with `aₖ ≠ 0` for all `k`) such that
`∑ 1 / nₖ < ∞`, then `f` assumes every value infinitely often. This theorem is proved
in [Bi28]. -/
theorem erdos_517.variants.fejer {f : ℂ → ℂ} {n : ℕ → ℕ} (hn : HasFejerGaps n) {a : ℕ → ℂ}
    (ha : ∀ k, a k ≠ 0) (hf : ∀ z, HasSum (fun k => a k * z ^ n k) (f z)) (z : ℂ) :
    {x : ℂ | f x = z}.Infinite := by
  sorry

/-- **The `g`-constant corollary.** If a lacunary Fejér entire function `f` admits a
representation `f z = P.eval z * Complex.exp (g z)` with `P` a polynomial, then `g` is
constant. -/
theorem fejer_g_constant {f : ℂ → ℂ} {n : ℕ → ℕ} (hn : HasFejerGaps n)
    {a : ℕ → ℂ} (ha : ∀ k, a k ≠ 0) (hf : ∀ z, HasSum (fun k => a k * z ^ n k) (f z))
    {P : ℂ[X]} {g : ℂ → ℂ} (hfg : ∀ z, f z = P.eval z * Complex.exp (g z)) :
    ∃ c, ∀ z, g z = c := by
  sorry

end Erdos517
