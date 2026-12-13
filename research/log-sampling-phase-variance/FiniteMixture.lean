import Mathlib

/-! Finite variance identity underlying the radial layer-cake bound.
The analytic integration and polynomial sector estimates are in PROOF.md.
This file does not state or solve the unrestricted Fabry-gap problem. -/

namespace Erdos517.LogSampling

open scoped BigOperators

theorem finite_mixture_variance {ι : Type*} (s : Finset ι)
    (w x : ι → ℝ) (μ : ℝ)
    (hm : ∑ i ∈ s, w i = 1)
    (hμ : ∑ i ∈ s, w i * x i = μ) :
    (∑ i ∈ s, w i * (x i - μ)^2) =
      (∑ i ∈ s, w i * (x i)^2) - μ^2 := by
  calc
    (∑ i ∈ s, w i * (x i - μ)^2) =
        ∑ i ∈ s, (w i * (x i)^2 - (w i * x i) * (2*μ) + w i * μ^2) := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = (∑ i ∈ s, w i * (x i)^2) -
        (∑ i ∈ s, w i * x i) * (2*μ) + (∑ i ∈ s, w i) * μ^2 := by
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_mul]
    _ = _ := by rw [hm, hμ]; ring

theorem finite_mixture_square_le {ι : Type*} (s : Finset ι)
    (w x : ι → ℝ)
    (hn : ∀ i ∈ s, 0 ≤ w i)
    (hm : ∑ i ∈ s, w i = 1) :
    (∑ i ∈ s, w i * x i)^2 ≤ ∑ i ∈ s, w i * (x i)^2 := by
  let μ := ∑ i ∈ s, w i * x i
  have h : 0 ≤ ∑ i ∈ s, w i * (x i - μ)^2 :=
    Finset.sum_nonneg (fun i hi => mul_nonneg (hn i hi) (sq_nonneg _))
  rw [finite_mixture_variance s w x μ hm rfl] at h
  exact sub_nonneg.mp h

theorem finite_mixture_pair_le {ι : Type*} (s : Finset ι)
    (w x y : ι → ℝ)
    (hn : ∀ i ∈ s, 0 ≤ w i)
    (hm : ∑ i ∈ s, w i = 1) :
    (∑ i ∈ s, w i * x i)^2 + (∑ i ∈ s, w i * y i)^2 ≤
      (∑ i ∈ s, w i * (x i)^2) + (∑ i ∈ s, w i * (y i)^2) :=
  add_le_add (finite_mixture_square_le s w x hn hm)
    (finite_mixture_square_le s w y hn hm)

#print axioms finite_mixture_variance
#print axioms finite_mixture_square_le
#print axioms finite_mixture_pair_le

end Erdos517.LogSampling
