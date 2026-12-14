import Mathlib

namespace FractionalTiltBoundary517

/-- The pairwise formula for a two-point variance. -/
theorem two_point_variance (p a b : ℝ) :
    p * a^2 + (1-p) * b^2 - (p*a + (1-p)*b)^2 =
      p*(1-p)*(a-b)^2 := by
  ring

/-- A nonnegative weight preserves the squared Lipschitz envelope. -/
theorem weighted_lipschitz (w a b h n m : ℝ) (hw : 0 ≤ w)
    (hgap : (a-b)^2 ≤ h^2*(n-m)^2) :
    w*(a-b)^2 ≤ w*(h^2*(n-m)^2) :=
  mul_le_mul_of_nonneg_left hgap hw

/-- Convex secants transfer an error in the central fractional log partition. -/
theorem secant_charge
    (jm j0 jp km k0 kp lo hi slope T C : ℝ)
    (hm : km ≤ jm) (hp : kp ≤ jp)
    (hc : j0-C ≤ k0)
    (hlo : lo*T ≤ j0-jm) (hhi : jp-j0 ≤ hi*T)
    (hl : k0-km ≤ slope*T) (hr : slope*T ≤ kp-k0) :
    lo*T-C ≤ slope*T ∧ slope*T ≤ hi*T+C := by
  constructor <;> linarith only [hm, hp, hc, hlo, hhi, hl, hr]

/-- Covariance pressure with an integrated log-amplitude variance cap. -/
theorem boundary_pressure (gap A B H : ℝ)
    (hA : 0 ≤ A) (hB : 2*B ≤ H) (hg : gap^2 ≤ 4*A*B) :
    gap^2 ≤ 2*H*A := by
  have h := mul_le_mul_of_nonneg_left hB hA
  nlinarith only [h, hg]

/-- The reciprocal-energy occupation integrand bound. -/
theorem reciprocal_integrand (gap V R : ℝ)
    (hgap : 0 < gap) (hR : 0 < R-1)
    (h : gap^2 ≤ V*(R-1)) :
    1/(R-1) ≤ V/gap^2 := by
  have hsq : 0 < gap^2 := by positivity
  apply (div_le_div_iff₀ hR hsq).2
  simpa only [one_mul] using h

end FractionalTiltBoundary517

#print axioms FractionalTiltBoundary517.two_point_variance
#print axioms FractionalTiltBoundary517.weighted_lipschitz
#print axioms FractionalTiltBoundary517.secant_charge
#print axioms FractionalTiltBoundary517.boundary_pressure
#print axioms FractionalTiltBoundary517.reciprocal_integrand
