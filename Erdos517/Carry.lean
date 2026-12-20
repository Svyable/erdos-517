import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.Ring

open Finset
namespace Erdos517
variable {R : Type*} [CommRing R]

/-- Truncate a second-order recurrence at a zero. -/
lemma carry_step (t p : R) (a : ℕ → R) (a0 : a 0 = 1) (a1 : a 1 = p)
    (rec : ∀ k, a (k+2) = p * a (k+1) - a k)
    (m : ℕ) (last : a m = 1) (zero : a (m+1) = 0) :
    (∑ k ∈ range (m+1), a k * t^k) * (1-p*t+t^2) = 1+t^(m+2) := by
  suffices h : ∀ n, (∑ k ∈ range (n+1), a k * t^k) * (1-p*t+t^2) =
      1 - a (n+1)*t^(n+1) + a n*t^(n+2) by
    simpa [last, zero] using h m
  intro n
  induction n with
  | zero => simp [a0, a1]
  | succ n ih =>
    rw [sum_range_succ, add_mul, ih, rec n, pow_succ t (n+2), pow_succ t (n+1)]
    ring

/-- Exact finite identity, valid also in a polynomial ring. The unpaired
factor has its first nonconstant coefficient at the next place value. -/
theorem carry_product (A V L W : ℕ → R) (init : L 0 = 1)
    (step : ∀ i, A i * V i = L (i+1) * (1+W i)) (n : ℕ) :
    (∏ i ∈ range n, A i) * (∏ i ∈ range n, V i) =
      L n * ∏ i ∈ range n, (1 + (L i - 1 + W i) + (L i - 1)*W i) := by
  induction n with
  | zero => simp [init]
  | succ n ih =>
    rw [prod_range_succ, prod_range_succ, prod_range_succ]
    rw [mul_mul_mul_comm, ih, step n]
    ring

#print axioms carry_step
#print axioms carry_product

/-- Four exponents in a digit rectangle. If B=A+zA' and the A rectangle
has determinant zero, the determinant for B is forced and nonzero whenever
the two increments and the off-diagonal product are nonzero. -/
theorem euler_rectangle (s u v a b c d : R) (rankOne : a*d = b*c) :
    ((s+1)*a)*((s+u+v+1)*d) - ((s+u+1)*b)*((s+v+1)*c) = -(u*v)*(b*c) := by
  calc
    _ = (s+1)*(s+u+v+1)*(a*d) - (s+u+1)*(s+v+1)*(b*c) := by ring
    _ = _ := by rw [rankOne]; ring

/-- No rank assumption. The two minors cannot both be small without a
correspondingly small off-diagonal product. -/
theorem euler_minor_identity (s u v a b c d : R) :
    (s+1)*(s+u+v+1)*(a*d-b*c) -
    (((s+1)*a)*((s+u+v+1)*d) - ((s+u+1)*b)*((s+v+1)*c)) = u*v*(b*c) := by
  ring

#print axioms euler_rectangle
#print axioms euler_minor_identity
end Erdos517
