import Mathlib

/-! Finite real aggregation cores for the localized radial frame.
The angular count and continuous maximal estimates are written separately. -/

namespace LocalizedFrame517

theorem square_split (u v : ℝ) : (u + v)^2 ≤ 2*u^2 + 2*v^2 := by
  nlinarith [sq_nonneg (u - v)]

theorem cell_sum_bound {ι : Type*} (s : Finset ι)
    (samples masses values slopes : ι → ℝ) (b cap : ℝ)
    (hb : 0 < b)
    (hm : ∀ i ∈ s, masses i ≤ cap)
    (hv : ∀ i ∈ s, 0 ≤ values i)
    (hw : ∀ i ∈ s, 0 ≤ slopes i)
    (hsample : ∀ i ∈ s,
      samples i ≤ masses i * (2*b*values i + 2/b*slopes i)) :
    ∑ i ∈ s, samples i ≤
      cap * (2*b*(∑ i ∈ s, values i) + 2/b*(∑ i ∈ s, slopes i)) := by
  calc
    ∑ i ∈ s, samples i ≤
        ∑ i ∈ s, cap * (2*b*values i + 2/b*slopes i) := by
      apply Finset.sum_le_sum
      intro i hi
      have h : 0 ≤ 2*b*values i + 2/b*slopes i :=
        add_nonneg (mul_nonneg (by positivity) (hv i hi))
          (mul_nonneg (by positivity) (hw i hi))
      exact (hsample i hi).trans (mul_le_mul_of_nonneg_right (hm i hi) h)
    _ = _ := by simp only [mul_add, Finset.mul_sum, Finset.sum_add_distrib]

theorem combine_frame {n k b e v w : ℝ}
    (hn : 0 ≤ n) (hk : 0 ≤ k) (hb : 0 < b)
    (hv : v ≤ 24*e) (hw : w ≤ 24*b^2*e) :
    (n/b+k)*(2*b*v+2/b*w) ≤ 96*(n+k*b)*e := by
  have hc : 0 ≤ n/b+k := add_nonneg (div_nonneg hn hb.le) hk
  have hv' := mul_le_mul_of_nonneg_left hv (show 0 ≤ 2*b by positivity)
  have hw' := mul_le_mul_of_nonneg_left hw (show 0 ≤ 2/b by positivity)
  have hwb : 2/b*(24*b^2*e) = 48*b*e := by
    field_simp [ne_of_gt hb] <;> ring
  rw [hwb] at hw'
  have hsum : 2*b*v+2/b*w ≤ 96*b*e := by linarith only [hv', hw']
  calc
    (n/b+k)*(2*b*v+2/b*w) ≤ (n/b+k)*(96*b*e) :=
      mul_le_mul_of_nonneg_left hsum hc
    _ = _ := by field_simp [ne_of_gt hb] <;> ring

theorem density_frame {n k b d : ℝ} (hd : 0 < d) (h : k*b ≤ n) :
    96*(n+k*b)/d ≤ 192*n/d := by
  apply div_le_div_of_nonneg_right _ hd.le
  linarith

end LocalizedFrame517

#print axioms LocalizedFrame517.square_split
#print axioms LocalizedFrame517.cell_sum_bound
#print axioms LocalizedFrame517.combine_frame
#print axioms LocalizedFrame517.density_frame
