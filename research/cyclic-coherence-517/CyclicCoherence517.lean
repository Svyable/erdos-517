import Mathlib

namespace CyclicCoherence517

theorem positive_part_difference (a b : ℝ) :
    max 0 (a - b) = (|a - b| + (a - b)) / 2 := by
  by_cases h : 0 ≤ a - b
  · rw [max_eq_right h, abs_of_nonneg h]
    ring
  · have h' : a - b ≤ 0 := le_of_lt (lt_of_not_ge h)
    rw [max_eq_left h', abs_of_nonpos h']
    ring

theorem positive_difference_le_parts (a b : ℝ) :
    max 0 (a - b) ≤ max 0 a + max 0 (-b) := by
  apply max_le
  · exact add_nonneg (le_max_left _ _) (le_max_left _ _)
  · have ha : a ≤ max 0 a := le_max_right _ _
    have hb : -b ≤ max 0 (-b) := le_max_right _ _
    linarith

end CyclicCoherence517

#print axioms CyclicCoherence517.positive_part_difference
#print axioms CyclicCoherence517.positive_difference_le_parts
