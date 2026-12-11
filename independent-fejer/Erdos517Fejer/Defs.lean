module

public import Mathlib

/-!
# Erdős Problem 517: definitions

The gap definitions, copied verbatim from `FormalConjecturesForMathlib/Analysis/HasGaps.lean`
in Formal Conjectures; the same text is in `Challenge.lean`.
-/

@[expose] public section

open Set Filter Topology

/-- A sequence of natural numbers `n₀ < n₁ < ...` is said to have Fabry gaps if `nₖ / k → ∞`.
This is the terminology adopted in [Wa01] and some other sources. -/
def HasFabryGaps (n : ℕ → ℕ) : Prop := StrictMono n ∧ Tendsto (fun k => n k / (k : ℝ)) atTop atTop

/-- A sequence of natural numbers `n₀ < n₁ < ...` is said to have Fejér gaps if `∑' 1 / nₖ < ∞`.
This is the terminology adopted in [Wa01] and some other sources. -/
def HasFejerGaps (n : ℕ → ℕ) : Prop := StrictMono n ∧ Summable (fun k => (n k : ℝ)⁻¹)

end
