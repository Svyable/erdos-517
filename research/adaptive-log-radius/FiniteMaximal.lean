import Mathlib

/-! Finite square budgets for the truncated maximal radial-order argument.
The dyadic decomposition and analytic root/logarithmic estimates are in
PROOF.md. The statements here certify only the finite scalar inequalities. -/

namespace Erdos517.AdaptiveLogRadius

theorem list_square_nonneg (xs : List ℝ) :
    0 ≤ (xs.map (fun x => x^2)).sum := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_nonneg (sq_nonneg a) ih

theorem list_square_difference (xs : List ℝ) (a : ℝ) :
    (xs.map (fun x => (x-a)^2)).sum =
      (xs.map (fun x => x^2)).sum - 2*a*xs.sum + (xs.length : ℝ)*a^2 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    rw [ih]
    ring

theorem list_cauchy_square (xs : List ℝ) :
    xs.sum^2 ≤ (xs.length : ℝ)*(xs.map (fun x => x^2)).sum := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have hv := list_square_nonneg (xs.map (fun x => x-a))
    simp only [List.map_map, Function.comp_def] at hv
    rw [list_square_difference xs a] at hv
    simp only [List.sum_cons, List.map_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    nlinarith only [ih, hv]

theorem prefix_square_budget (xs : List ℝ) (p b e : ℝ) (L : ℕ)
    (hp : 0 ≤ p) (hb : 0 ≤ b) (hs : 0 ≤ xs.sum)
    (hbound : p ≤ xs.sum+b) (hl : xs.length ≤ L)
    (he : (xs.map (fun x => x^2)).sum ≤ e) :
    p^2 ≤ 2*(L : ℝ)*e + 2*b^2 := by
  have hL : (xs.length : ℝ) ≤ (L : ℝ) := by exact_mod_cast hl
  have hq := list_square_nonneg xs
  have hprod : (xs.length : ℝ)*(xs.map (fun x => x^2)).sum ≤ (L : ℝ)*e :=
    mul_le_mul hL he hq (by positivity)
  have hc := le_trans (list_cauchy_square xs) hprod
  have hsq : p^2 ≤ (xs.sum+b)^2 := by
    have hm := mul_nonneg (sub_nonneg.mpr hbound)
      (show 0 ≤ xs.sum+b+p by linarith)
    nlinarith only [hm]
  nlinarith only [hsq, hc, sq_nonneg (xs.sum-b)]

theorem interval_square_budget (u p q m : ℝ)
    (hu : 0 ≤ u) (hm : 0 ≤ m)
    (h : u ≤ p+q) (hp : p ≤ m) (hq : q ≤ m) :
    u^2 ≤ 4*m^2 := by
  have h1 : u ≤ 2*m := by linarith
  have h2 := mul_nonneg (sub_nonneg.mpr h1) (show 0 ≤ 2*m+u by linarith)
  nlinarith only [h2]

#print axioms list_square_nonneg
#print axioms list_square_difference
#print axioms list_cauchy_square
#print axioms prefix_square_budget
#print axioms interval_square_budget

end Erdos517.AdaptiveLogRadius
