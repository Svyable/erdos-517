import Mathlib

namespace LocallySparseRegularConcentration517

/-- Distinct thin residue representatives cannot give the same degree. -/
theorem radix_unique (p a b c e : ℕ) (ha : a < p) (hc : c < p)
    (h : a + p * b = c + p * e) : a = c ∧ b = e := by
  have hbe : b = e := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hstep := Nat.mul_le_mul_left p (show b + 1 ≤ e by omega)
      rw [Nat.mul_add, Nat.mul_one] at hstep
      omega
    · have hstep := Nat.mul_le_mul_left p (show e + 1 ≤ b by omega)
      rw [Nat.mul_add, Nat.mul_one] at hstep
      omega
  subst e
  exact ⟨by omega, rfl⟩

/-- A bounded degree constrains its quotient in the thin residue box. -/
theorem bounded_quotient (p a b X B : ℕ)
    (hdegree : a + p * b ≤ X) (hcut : X < p * (B + 1)) :
    b ≤ B := by
  by_contra h
  have hstep := Nat.mul_le_mul_left p (show B + 1 ≤ b by omega)
  omega

/-- The count depends on the box dimensions rather than the coefficient sizes. -/
theorem support_box (S : Finset ℕ) (p L B : ℕ)
    (h : ∀ n ∈ S, ∃ a ∈ Finset.range (L + 1),
      ∃ b ∈ Finset.range (B + 1), n = a + p * b) :
    S.card ≤ (L + 1) * (B + 1) := by
  classical
  let box := (Finset.range (L + 1)).product (Finset.range (B + 1))
  let deg : ℕ × ℕ → ℕ := fun ab => ab.1 + p * ab.2
  have hsub : S ⊆ box.image deg := by
    intro n hn
    obtain ⟨a, ha, b, hb, rfl⟩ := h n hn
    apply Finset.mem_image.mpr
    exact ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩, rfl⟩
  calc
    S.card ≤ (box.image deg).card := Finset.card_le_card hsub
    _ ≤ box.card := Finset.card_image_le
    _ = (L + 1) * (B + 1) := by simp [box]

end LocallySparseRegularConcentration517

#print axioms LocallySparseRegularConcentration517.radix_unique
#print axioms LocallySparseRegularConcentration517.bounded_quotient
#print axioms LocallySparseRegularConcentration517.support_box
