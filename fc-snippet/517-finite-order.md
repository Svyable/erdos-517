# Formal Conjectures integration template

This is a proposed statement for the upstream `517.lean` module, not part of the proof package. The `sorry` is a placeholder for the upstream statement; the standalone proof is in `Erdos517/Main.lean`.

```lean
/-- If `f(z) = ∑ aₖzⁿₖ` is an entire function of finite order (with `aₖ ≠ 0` for all `k`) such that
`nₖ / k → ∞`, then `f` assumes every value infinitely often. This is a theorem of Pólya:
G. Pólya, *Untersuchungen über Lücken und Singularitäten von Potenzreihen*, Math. Z. 29 (1929),
549–640. Finite order is stated as `‖f z‖ ≤ C exp (‖z‖ ^ ρ)` for some natural `ρ`. -/
@[category research solved, AMS 30]
theorem erdos_517.variants.finite_order {f : ℂ → ℂ} {n : ℕ → ℕ} (hn : HasFabryGaps n)
    {a : ℕ → ℂ} (ha : ∀ k, a k ≠ 0) (hf : ∀ z, HasSum (fun k => a k * z ^ n k) (f z))
    (hord : ∃ (ρ : ℕ) (C : ℝ), ∀ z, ‖f z‖ ≤ C * Real.exp (‖z‖ ^ ρ)) (z : ℂ) :
    {x : ℂ | f x = z}.Infinite := by
  sorry
```
