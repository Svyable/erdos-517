import Mathlib

namespace ImaginaryTranslationDefect517

/-- Each quadratic factor pays at most three times its linear slope after rescaling. -/
theorem quadratic_charge (a b y : ℝ) (ha : 0 ≤ a)
    (hmax : y * a ≤ 2) (hb : 2 * y * b = a) :
    2 * y * (b + a ^ 2 / 2) ≤ 3 * a := by
  have hprod := mul_le_mul_of_nonneg_right hmax ha
  nlinarith only [hb, hprod]

/-- Far factors exhibit a nonzero second-order translation defect. -/
theorem far_quadratic_charge (a b y : ℝ) (ha : 0 ≤ a)
    (hmax : 2 * y * a ≤ 1) (hb : 2 * y * b = a) :
    a / 2 ≤ 2 * y * (b - a ^ 2 / 2) := by
  have hprod := mul_le_mul_of_nonneg_right hmax ha
  nlinarith only [hb, hprod]

/-- At four times the support pressure the Laplace denominator is at least one half. -/
theorem radius_denominator (sigma eta delta : ℝ) (hd : 0 < delta)
    (hse : sigma ≤ eta) (hr : 4 * eta ≤ delta) :
    1 / 2 ≤ 1 - (sigma + eta) / delta := by
  have h : (sigma + eta) / delta ≤ 1 / 2 :=
    (div_le_iff₀ hd).2 (by linarith)
  linarith

/-- Squared radius comparison for the adaptive curvature lower bound. -/
theorem adaptive_square (sigma eta : ℝ) (hs : 0 ≤ sigma)
    (hse : sigma ≤ eta) : (4 * eta) ^ 2 + sigma ^ 2 ≤ 17 * eta ^ 2 := by
  have he : 0 ≤ eta := le_trans hs hse
  have h := mul_le_mul hse hse hs he
  nlinarith only [h]

end ImaginaryTranslationDefect517

#print axioms ImaginaryTranslationDefect517.quadratic_charge
#print axioms ImaginaryTranslationDefect517.far_quadratic_charge
#print axioms ImaginaryTranslationDefect517.radius_denominator
#print axioms ImaginaryTranslationDefect517.adaptive_square
