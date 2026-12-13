import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Nat.Cast.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

/-!
# Erdős 517: confluent (value + derivative) residue-lane image

Repair-rank replacement for the one-slot-per-root Hall model.  PR #79
certified the value-only obstruction: two even monomials have two
assignment slots but cannot take opposite values at `±1`.  PR #80 gives
the multi-packet confluent rank formula in writing.  This module
Lean-certifies the exact confluent image for the two-even-powers control
and the derivative equivariance behind it:

* derivative response in one residue lane rotates by the same scalar as
  value response (up to the explicit factor `ζ`);
* two distinct even exponents realize exactly the targets
  `(v, v, d, -d)` at `(1, -1)` for (value, derivative): rank `2`, not
  `4` (one slot per root per jet) and not `1` (value only — the
  derivative adds one genuine dimension);
* one even exponent realizes exactly `(v, v, a·v, -a·v)`: the singleton
  value–derivative lock `d = a·v`;
* coefficients achieving `(v, d)` are unique and given by the exact
  repair-cost formulas with denominator `b - a`.

This is a finite repair-rank bridge, not a resolution of unrestricted
Erdős #517.  The analytic residual (actual Fabry target minor / partial
packet extraction) is unchanged and stated in `PROOF.md`.
-/

namespace ConfluentLaneImage517

open scoped BigOperators

theorem rootPower_eq_mod {K : Type*} [CommMonoid K] {ζ : K} {q : ℕ}
    (hζ : ζ ^ q = 1) (j : ℕ) : ζ ^ j = ζ ^ (j % q) := by
  conv_lhs => rw [← Nat.mod_add_div j q]
  rw [pow_add, pow_mul, hζ, one_pow, mul_one]

/-- Value response of a coefficient vector supported on `J`. -/
def response {K : Type*} [CommSemiring K] (J : Finset ℕ) (c : ℕ → K)
    (z : K) : K :=
  ∑ j ∈ J, c j * z ^ j

/-- Formal derivative response.  The `j = 0` term is `0` by the factor
`j`, so the Nat-subtraction exponent is harmless. -/
def derivResponse {K : Type*} [CommRing K] (J : Finset ℕ) (c : ℕ → K)
    (z : K) : K :=
  ∑ j ∈ J, c j * j * z ^ (j - 1)

/-- Value equivariance in one residue lane (restated from PR #79 for
self-containment). -/
theorem response_equivariant {K : Type*} [CommSemiring K] {ζ z : K}
    {q a : ℕ} (hζ : ζ ^ q = 1) (J : Finset ℕ) (c : ℕ → K)
    (hJ : ∀ j ∈ J, j % q = a) :
    response J c (ζ * z) = ζ ^ a * response J c z := by
  classical
  unfold response
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [mul_pow, rootPower_eq_mod hζ j, hJ j hj]
  ac_rfl

/-- **Derivative equivariance in one residue lane.**  The derivative
response rotates by the same lane scalar as the value response, with the
explicit factor `ζ` absorbing the exponent shift `j ↦ j - 1`.  In
particular a single residue lane cannot supply independent derivative
requests at rotated roots, exactly as for values. -/
theorem deriv_equivariant {K : Type*} [CommRing K] {ζ z : K}
    {q a : ℕ} (hζ : ζ ^ q = 1) (J : Finset ℕ) (c : ℕ → K)
    (hJ : ∀ j ∈ J, j % q = a) :
    ζ * derivResponse J c (ζ * z) = ζ ^ a * derivResponse J c z := by
  classical
  unfold derivResponse
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  cases j with
  | zero => simp
  | succ j =>
    have key : ζ * (ζ * z) ^ j = ζ ^ a * z ^ j := by
      rw [mul_pow, ← mul_assoc, ← pow_succ', rootPower_eq_mod hζ (j + 1),
        hJ (j + 1) hj]
    simp only [Nat.add_sub_cancel]
    calc ζ * (c (j + 1) * ↑(j + 1) * (ζ * z) ^ j)
        = (c (j + 1) * ↑(j + 1)) * (ζ * (ζ * z) ^ j) := by ac_rfl
      _ = (c (j + 1) * ↑(j + 1)) * (ζ ^ a * z ^ j) := by rw [key]
      _ = ζ ^ a * (c (j + 1) * ↑(j + 1) * z ^ j) := by ac_rfl

/-- Euler homogeneity for a singleton: value and derivative responses of
one monomial are locked by `z · D = n · V`. -/
theorem euler_singleton {K : Type*} [CommRing K] (n : ℕ) (c : ℕ → K)
    (z : K) :
    z * derivResponse {n} c z = n * response {n} c z := by
  cases n with
  | zero => simp [response, derivResponse]
  | succ n =>
    simp only [response, derivResponse, Finset.sum_singleton,
      Nat.add_sub_cancel]
    push_cast
    rw [pow_succ]
    ring

theorem deriv_term_even_neg {K : Type*} [CommRing K] {j : ℕ}
    (hj : Even j) (x : K) :
    x * j * (-1 : K) ^ (j - 1) = -(x * j) := by
  obtain ⟨k, hk⟩ := hj
  cases k with
  | zero => simp [hk]
  | succ k =>
    have hodd : Odd (j - 1) := ⟨k, by omega⟩
    rw [hodd.neg_one_pow]
    ring

/-- **Exact confluent image of two distinct even exponents at `±1`.**
Targets `(v, v', d, d')` for (value at `1`, value at `-1`, derivative at
`1`, derivative at `-1`) are realizable iff `v' = v` and `d' = -d`.
The repair rank is exactly `2`: the derivative constraint adds one
genuine dimension beyond the value-only diagonal of PR #79, but the two
roots do not supply four independent slots. -/
theorem two_even_image_exact {K : Type*} [Field K] [CharZero K]
    {a b : ℕ} (hab : a < b) (ha : Even a) (hb : Even b)
    (v v' d d' : K) :
    (∃ c : ℕ → K,
      response {a, b} c 1 = v ∧ response {a, b} c (-1) = v' ∧
      derivResponse {a, b} c 1 = d ∧ derivResponse {a, b} c (-1) = d') ↔
    v' = v ∧ d' = -d := by
  have hne : a ≠ b := ne_of_lt hab
  have hba : ((b : K) - a) ≠ 0 := by
    have h : ((b - a : ℕ) : K) ≠ 0 :=
      Nat.cast_ne_zero.mpr (by omega)
    rwa [Nat.cast_sub hab.le] at h
  constructor
  · rintro ⟨c, hv, hv', hd, hd'⟩
    have hlane : ∀ j ∈ ({a, b} : Finset ℕ), j % 2 = 0 := by
      intro j hj
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl
      · exact Nat.even_iff.mp ha
      · exact Nat.even_iff.mp hb
    have hval := response_equivariant (K := K) (ζ := -1) (z := 1)
      (q := 2) (a := 0) (by norm_num) {a, b} c hlane
    have hder := deriv_equivariant (K := K) (ζ := -1) (z := 1)
      (q := 2) (a := 0) (by norm_num) {a, b} c hlane
    simp only [neg_mul, one_mul, pow_zero] at hval hder
    rw [hv, hv'] at hval
    rw [hd, hd'] at hder
    exact ⟨hval, neg_eq_iff_eq_neg.mp hder⟩
  · rintro ⟨hv', hd'⟩
    rw [hv', hd']
    refine ⟨fun j => if j = a then ((b : K) * v - d) / ((b : K) - a)
      else if j = b then (d - a * v) / ((b : K) - a) else 0, ?_, ?_, ?_, ?_⟩
    · simp only [response, Finset.sum_pair hne, one_pow, mul_one]
      simp [Ne.symm hne]
      field_simp
      ring
    · simp only [response, Finset.sum_pair hne, ha.neg_one_pow,
        hb.neg_one_pow, mul_one]
      simp [Ne.symm hne]
      field_simp
      ring
    · simp only [derivResponse, Finset.sum_pair hne, one_pow, mul_one]
      simp [Ne.symm hne]
      field_simp
      ring
    · simp only [derivResponse, Finset.sum_pair hne]
      rw [deriv_term_even_neg ha, deriv_term_even_neg hb]
      simp [Ne.symm hne]
      field_simp
      ring

/-- **Singleton value–derivative lock.**  One even exponent `a` realizes
exactly `(v, v, a·v, -a·v)` at `±1`: value and derivative requests in a
singleton lane are not independent, they satisfy `d = a·v`.  This is the
confluent strengthening of the singleton-lane obstruction: a repair
matching that assigns one slot to the value and another to the
derivative of the same singleton lane overcounts by one. -/
theorem one_even_image_exact {K : Type*} [Field K] [CharZero K]
    {a : ℕ} (ha : Even a) (v v' d d' : K) :
    (∃ c : ℕ → K,
      response {a} c 1 = v ∧ response {a} c (-1) = v' ∧
      derivResponse {a} c 1 = d ∧ derivResponse {a} c (-1) = d') ↔
    v' = v ∧ d' = -d ∧ d = a * v := by
  constructor
  · rintro ⟨c, hv, hv', hd, hd'⟩
    have hlane : ∀ j ∈ ({a} : Finset ℕ), j % 2 = 0 := by
      intro j hj
      simp only [Finset.mem_singleton] at hj
      rw [hj]
      exact Nat.even_iff.mp ha
    have hval := response_equivariant (K := K) (ζ := -1) (z := 1)
      (q := 2) (a := 0) (by norm_num) {a} c hlane
    have hder := deriv_equivariant (K := K) (ζ := -1) (z := 1)
      (q := 2) (a := 0) (by norm_num) {a} c hlane
    simp only [neg_mul, one_mul, pow_zero] at hval hder
    rw [hv, hv'] at hval
    rw [hd, hd'] at hder
    have hlock : d = a * v := by
      have hv1 : c a = v := by
        simpa [response] using hv
      have hd1 : c a * a = d := by
        simpa [derivResponse] using hd
      rw [hv1] at hd1
      rw [← hd1]
      ring
    exact ⟨hval, neg_eq_iff_eq_neg.mp hder, hlock⟩
  · rintro ⟨hv', hd', hdd⟩
    rw [hv', hd', hdd]
    refine ⟨fun j => if j = a then v else 0, ?_, ?_, ?_, ?_⟩
    · simp [response]
    · simp [response, ha.neg_one_pow]
    · simp [derivResponse]
      ring
    · simp only [derivResponse, Finset.sum_singleton]
      rw [deriv_term_even_neg ha]
      simp
      ring

/-- **Exact repair coefficients and uniqueness.**  Any coefficients on
two distinct exponents achieving value `v` and derivative `d` at `1`
are forced to the displayed formulas; the repair cost denominator is
exactly the exponent gap `b - a`. -/
theorem two_exponent_coefficients_unique {K : Type*} [Field K]
    [CharZero K] {a b : ℕ} (hab : a < b) (c : ℕ → K) (v d : K)
    (hv : response {a, b} c 1 = v)
    (hd : derivResponse {a, b} c 1 = d) :
    c a = ((b : K) * v - d) / ((b : K) - a) ∧
    c b = (d - a * v) / ((b : K) - a) := by
  have hne : a ≠ b := ne_of_lt hab
  have hba : ((b : K) - a) ≠ 0 := by
    have h : ((b - a : ℕ) : K) ≠ 0 :=
      Nat.cast_ne_zero.mpr (by omega)
    rwa [Nat.cast_sub hab.le] at h
  have h1 : c a + c b = v := by
    simpa [response, Finset.sum_pair hne] using hv
  have h2 : c a * a + c b * b = d := by
    simpa [derivResponse, Finset.sum_pair hne] using hd
  constructor
  · rw [eq_div_iff hba]
    linear_combination (b : K) * h1 - h2
  · rw [eq_div_iff hba]
    linear_combination h2 - (a : K) * h1

/-- **Two slots, confluent rank two (the PR #79 control, completed).**
Exponents `{2, 4}` admit an injective assignment to two requests, and
the confluent target `(0, 0, 1, -1)` is realizable, but neither the
value-opposite target `(1, -1, 0, 0)` nor the derivative-equal target
`(0, 0, 1, 1)` is.  One-slot-per-root Hall counting, even extended to
one slot per root per jet, overcounts the repair rank. -/
theorem two_slots_confluent_rank_two {K : Type*} [Field K] [CharZero K] :
    (∃ f : Fin 2 → ℕ, Function.Injective f ∧
      ∀ i, f i ∈ ({2, 4} : Finset ℕ)) ∧
    (∃ c : ℕ → K,
      response {2, 4} c 1 = 0 ∧ response {2, 4} c (-1) = 0 ∧
      derivResponse {2, 4} c 1 = 1 ∧ derivResponse {2, 4} c (-1) = -1) ∧
    ¬ (∃ c : ℕ → K,
      response {2, 4} c 1 = 0 ∧ response {2, 4} c (-1) = 0 ∧
      derivResponse {2, 4} c 1 = 1 ∧ derivResponse {2, 4} c (-1) = 1) ∧
    ¬ (∃ c : ℕ → K,
      response {2, 4} c 1 = 1 ∧ response {2, 4} c (-1) = -1 ∧
      derivResponse {2, 4} c 1 = 0 ∧ derivResponse {2, 4} c (-1) = 0) := by
  have himg := two_even_image_exact (K := K) (a := 2) (b := 4)
    (by norm_num) (by decide) (by decide)
  refine ⟨⟨fun i => 2 + 2 * i.val, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro i j hij
    apply Fin.ext
    change 2 + 2 * i.val = 2 + 2 * j.val at hij
    omega
  · intro i
    have hi : i.val = 0 ∨ i.val = 1 := by omega
    rcases hi with hi | hi <;> simp [hi]
  · exact (himg 0 0 1 (-1)).mpr ⟨rfl, rfl⟩
  · intro h
    have h' := (himg 0 0 1 1).mp h
    have h2 : (2 : K) = 0 := by linear_combination h'.2
    exact (Nat.cast_ne_zero.mpr (by norm_num : (2 : ℕ) ≠ 0)) (by push_cast; exact h2)
  · intro h
    have h' := (himg 1 (-1) 0 0).mp h
    have h2 : (2 : K) = 0 := by linear_combination -h'.1
    exact (Nat.cast_ne_zero.mpr (by norm_num : (2 : ℕ) ≠ 0)) (by push_cast; exact h2)

#print axioms deriv_equivariant
#print axioms euler_singleton
#print axioms two_even_image_exact
#print axioms one_even_image_exact
#print axioms two_exponent_coefficients_unique
#print axioms two_slots_confluent_rank_two

end ConfluentLaneImage517
