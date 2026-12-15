module

public import Erdos517Fejer.Main

/-! # Erdős Problem 517, Fejér-gap variant: the proof of the theorem of `Challenge.lean` -/

public section

namespace Erdos517

/-- If `f(z) = ∑ aₖzⁿₖ` is an entire function (with `aₖ ≠ 0` for all `k`) such that `∑ 1 / nₖ < ∞`,
then `f` assumes every value infinitely often. This theorem is proved in [Bi28]. -/
theorem erdos_517.variants.fejer {f : ℂ → ℂ} {n : ℕ → ℕ} (hn : HasFejerGaps n) {a : ℕ → ℂ}
    (ha : ∀ k, a k ≠ 0) (hf : ∀ z, HasSum (fun k => a k * z ^ n k) (f z)) (z : ℂ) :
    {x : ℂ | f x = z}.Infinite :=
  E517.fejer hn ha hf z

end Erdos517

end
