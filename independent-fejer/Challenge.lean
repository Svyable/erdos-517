module

public import Mathlib

/-!
# Erdős Problem 517, Fejér-gap variant

If `f(z) = ∑ aₖ z^{nₖ}` is entire, with `aₖ ≠ 0` for all `k` and `∑ 1 / nₖ < ∞`, then `f` takes
every value infinitely often (https://www.erdosproblems.com/517). This is
`Erdos517.erdos_517.variants.fejer` in Formal Conjectures, stated over Mathlib alone: the two gap
definitions are copied verbatim from `FormalConjecturesForMathlib/Analysis/HasGaps.lean`.
-/

@[expose] public section

open Set Filter Topology

/-- A sequence of natural numbers `n₀ < n₁ < ...` is said to have Fabry gaps if `nₖ / k → ∞`.
This is the terminology adopted in [Wa01] and some other sources. -/
def HasFabryGaps (n : ℕ → ℕ) : Prop := StrictMono n ∧ Tendsto (fun k => n k / (k : ℝ)) atTop atTop

/-- A sequence of natural numbers `n₀ < n₁ < ...` is said to have Fejér gaps if `∑' 1 / nₖ < ∞`.
This is the terminology adopted in [Wa01] and some other sources. -/
def HasFejerGaps (n : ℕ → ℕ) : Prop := StrictMono n ∧ Summable (fun k => (n k : ℝ)⁻¹)

namespace Erdos517

/-- If `f(z) = ∑ aₖzⁿₖ` is an entire function (with `aₖ ≠ 0` for all `k`) such that `∑ 1 / nₖ < ∞`,
then `f` assumes every value infinitely often. This theorem is proved in [Bi28]. -/
theorem erdos_517.variants.fejer {f : ℂ → ℂ} {n : ℕ → ℕ} (hn : HasFejerGaps n) {a : ℕ → ℂ}
    (ha : ∀ k, a k ≠ 0) (hf : ∀ z, HasSum (fun k => a k * z ^ n k) (f z)) (z : ℂ) :
    {x : ℂ | f x = z}.Infinite := by
  sorry

end Erdos517

end
