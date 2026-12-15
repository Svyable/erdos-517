import Mathlib

open scoped BigOperators

namespace ShiftedQuotientMask517

/-- Coefficient row in the first or later wrap of monic polynomial division. -/
def wrapCoeff {R : Type*} [CommRing R] (c b : ℕ → R) (k s : ℕ) : R :=
  - ∑ i ∈ Finset.range (s + 1), if s ≤ i + k then c i * b (i + k - s) else 0

/-- The exact mask can use the actual support of both the section and its reciprocal. -/
theorem wrap_zero_precise {R : Type*} [CommRing R] (c b : ℕ → R) (k s : ℕ)
    (h : ∀ i ≤ s, s ≤ i + k → c i = 0 ∨ b (i + k - s) = 0) :
    wrapCoeff c b k s = 0 := by
  unfold wrapCoeff
  apply neg_eq_zero.mpr
  apply Finset.sum_eq_zero
  intro i hi
  have his : i ≤ s := by
    have hm := Finset.mem_range.mp hi
    omega
  by_cases hsk : s ≤ i + k
  · rcases h i his hsk with hc | hb
    · simp [hsk, hc]
    · simp [hsk, hb]
  · simp [hsk]

/-- Coarser mask using only the section support and wrap width. -/
theorem wrap_zero {R : Type*} [CommRing R] (c b : ℕ → R) (k s : ℕ)
    (h : ∀ i ≤ s, c i ≠ 0 → i + k < s) :
    wrapCoeff c b k s = 0 := by
  apply wrap_zero_precise
  intro i hi hsk
  left
  by_contra hc
  have hh := h i hi hc
  omega

/-- The unwrapped columns are coordinate basis vectors. -/
def transferRow {R : Type*} [CommRing R] (c b : ℕ → R) (d u s : ℕ) : R :=
  if u < d then (if u = s then 1 else 0) else wrapCoeff c b (u - d) s

/-- Every finite repair sum vanishes on a forbidden shifted coefficient row. -/
theorem repair_annihilation {R : Type*} [CommRing R] (c b a : ℕ → R)
    (J : Finset ℕ) (d L s : ℕ)
    (hbound : ∀ u ∈ J, u ≤ d + L)
    (he : ∀ u ∈ J, u < d → u ≠ s)
    (hmask : ∀ i ≤ s, c i ≠ 0 → i + L < s) :
    ∑ u ∈ J, a u * transferRow c b d u s = 0 := by
  apply Finset.sum_eq_zero
  intro u hu
  by_cases h : u < d
  · simp [transferRow, h, he u hu h]
  · have hk : u - d ≤ L := by
      have hh := hbound u hu
      omega
    have hz : wrapCoeff c b (u - d) s = 0 := by
      apply wrap_zero
      intro i hi hc
      have hh := hmask i hi hc
      omega
    simp [transferRow, h, hz]

end ShiftedQuotientMask517

#print axioms ShiftedQuotientMask517.wrap_zero_precise
#print axioms ShiftedQuotientMask517.wrap_zero
#print axioms ShiftedQuotientMask517.repair_annihilation
