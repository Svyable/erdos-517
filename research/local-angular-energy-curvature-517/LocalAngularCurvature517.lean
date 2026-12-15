import Mathlib

namespace LocalAngularCurvature517

/-- The signed angular entropy floor after the harmonic mean estimate. -/
theorem entropy_floor (a d D H J W A : ℝ) (hH : 0 < H)
    (hmean : a * (d - D) ≤ H * (J + W / 2 + A / 2)) :
    2 * (a * (d - D) / H) - 2 * J - W ≤ A := by
  have h : a * (d - D) / H ≤ J + W / 2 + A / 2 :=
    (div_le_iff₀ hH).2 (by simpa only [mul_comm H (J + W / 2 + A / 2)] using hmean)
  linarith only [h]

/-- Integrating a local squared norm of at least 1/16 on the bad set. -/
theorem omitted_energy_floor (e b : ℝ) (hb : b ≤ 1)
    (hlocal : e ≤ 1 / 4 → b / 16 ≤ e) : b / 16 ≤ e := by
  by_cases he : e ≤ 1 / 4
  · exact hlocal he
  · linarith only [hb, lt_of_not_ge he]

/-- A variance lower bound from the measure of the bad arcs. -/
theorem variance_floor (eta b B V : ℝ) (hb : B ≤ b)
    (hvar : (1 - eta)^2 * b ≤ V) :
    (1 - eta)^2 * B ≤ V :=
  le_trans (mul_le_mul_of_nonneg_left hb (sq_nonneg (1 - eta))) hvar

/-- The separated subseries forces omitted local norm at a low-energy center. -/
theorem local_norm_floor (s f t : ℝ) (hs : 3 / 4 ≤ s)
    (hf : f ≤ 1 / 2) (htriangle : s ≤ f + t) :
    1 / 4 ≤ t := by
  linarith only [hs, hf, htriangle]

end LocalAngularCurvature517

#print axioms LocalAngularCurvature517.entropy_floor
#print axioms LocalAngularCurvature517.omitted_energy_floor
#print axioms LocalAngularCurvature517.variance_floor
#print axioms LocalAngularCurvature517.local_norm_floor
