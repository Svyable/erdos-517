import Mathlib

namespace NestedRepairDefect517

/-- A simultaneous lift preserving both old root jets and the Taylor jet.
The explicit Bezout identity is a hypothesis of the algebraic lemma. -/
theorem locked_lift {R : Type*} [CommRing R] (jet old new u v g target : R)
    (h : (jet * old) * u + new * v = 1) :
    ∃ g' : R, jet ∣ g' - g ∧ old ∣ g' - g ∧ new ∣ g' - target := by
  have hu : (jet * old) * u = 1 - new * v := by
    calc
      (jet * old) * u = ((jet * old) * u + new * v) - new * v := by ring
      _ = 1 - new * v := by rw [h]
  refine ⟨g + (jet * old) * (u * (target - g)), ?_, ?_, ?_⟩
  · refine ⟨old * (u * (target - g)), ?_⟩
    ring
  · refine ⟨jet * (u * (target - g)), ?_⟩
    ring
  · refine ⟨-(v * (target - g)), ?_⟩
    calc
      g + (jet * old) * (u * (target - g)) - target =
          (target - g) * ((jet * old) * u - 1) := by ring
      _ = new * (-(v * (target - g))) := by rw [hu]; ring

/-- If the previous difference is divisible by a section, adding a multiple
of the accumulated lock polynomial preserves that section congruence. -/
theorem preserve_section {R : Type*} [CommRing R] (T B g target h : R)
    (hTB : T ∣ B) (hgt : T ∣ g - target) :
    T ∣ (g + B * h) - target := by
  obtain ⟨b, hb⟩ := hTB
  obtain ⟨c, hc⟩ := hgt
  refine ⟨c + b * h, ?_⟩
  calc
    (g + B * h) - target = (g - target) + B * h := by ring
    _ = T * (c + b * h) := by rw [hb, hc]; ring

end NestedRepairDefect517

#print axioms NestedRepairDefect517.locked_lift
#print axioms NestedRepairDefect517.preserve_section
