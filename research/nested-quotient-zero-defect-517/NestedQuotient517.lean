import Mathlib

namespace NestedQuotient517

/-- A correction annihilated by the old map can attain any target under
the new surjective map if its factor is invertible there. -/
theorem simultaneous_correction {R A B : Type*}
    [CommRing R] [CommRing A] [CommRing B]
    (oldMap : R →+* A) (nextMap : R →+* B)
    (g v : R) (inv target : B)
    (hv : oldMap v = 0) (hi : nextMap v * inv = 1)
    (hs : Function.Surjective nextMap) :
    ∃ h : R, oldMap (g + v * h) = oldMap g ∧
      nextMap (g + v * h) = target := by
  obtain ⟨h, hh⟩ := hs (inv * (target - nextMap g))
  refine ⟨h, ?_, ?_⟩
  · rw [map_add, map_mul, hv, zero_mul, add_zero]
  · rw [map_add, map_mul, hh, ← mul_assoc, hi, one_mul]
    abel

/-- A power of a unit remains a unit, including the zeroth power. -/
theorem power_has_inverse {R : Type*} [CommRing R]
    (x y : R) (h : x * y = 1) (n : ℕ) :
    x ^ n * y ^ n = 1 := by
  rw [← mul_pow, h, one_pow]

end NestedQuotient517

#print axioms NestedQuotient517.simultaneous_correction
#print axioms NestedQuotient517.power_has_inverse
