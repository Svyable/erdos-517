module

public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Fabry gaps

The definition is copied verbatim from Formal Conjectures
(`FormalConjecturesForMathlib/Analysis/HasGaps.lean`, Apache-2.0, The Formal Conjectures Authors),
so the statement below is the Formal Conjectures statement.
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
