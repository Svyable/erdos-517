import Mathlib

/-! Scalar cross-multiplied forms of the positive harmonic filter envelope. -/
namespace HarmonicRepair517

theorem filter_lower (A J H t : ℝ)
    (h : (1-t)^2 * H ≤ (1-t^2)*A-J) :
    J-2*t*(1-t)*A ≤ (1-t)^2*(A-H) := by
  calc
    J-2*t*(1-t)*A ≤ (1-t^2)*A-(1-t)^2*H-2*t*(1-t)*A := by linarith
    _ = (1-t)^2*(A-H) := by ring

theorem filter_upper (A J H t : ℝ)
    (h : (1-t^2)*A-J ≤ (1+t)^2*H) :
    (1+t)^2*(A-H) ≤ J+2*t*(1+t)*A := by
  calc
    (1+t)^2*(A-H) = (1-t^2)*A-(1+t)^2*H+2*t*(1+t)*A := by ring
    _ ≤ J+2*t*(1+t)*A := by linarith

end HarmonicRepair517

#print axioms HarmonicRepair517.filter_lower
#print axioms HarmonicRepair517.filter_upper
