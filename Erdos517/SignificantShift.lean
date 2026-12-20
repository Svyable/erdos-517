import Mathlib

open Finset
noncomputable section
namespace Erdos517.Significant

/-- Keep a level only if its radial increment exceeds the small-step
allowance and its predecessor is at most twice as long. -/
def goodIncrement (δ e : ℕ → ℝ) (i : ℕ) : ℝ :=
  if e i ≤ δ (i+1) ∧ δ i ≤ 2 * δ (i+1) then δ (i+1) else 0

/-- Bad levels cannot absorb all the divergent radial movement. -/
theorem good_level_budget (δ e : ℕ → ℝ)
    (hd : ∀ i, 0 ≤ δ i) (he : ∀ i, 0 ≤ e i) (N : ℕ) :
    (∑ i ∈ range N, δ i) ≤
      2 * (∑ i ∈ range N, goodIncrement δ e i) +
      2 * (∑ i ∈ range N, e i) + 2 * δ 0 := by
  have point (i : ℕ) : δ (i+1) ≤ goodIncrement δ e i + e i + δ i / 2 := by
    by_cases h : e i ≤ δ (i+1)
    · by_cases h' : δ i ≤ 2 * δ (i+1)
      · simp [goodIncrement, h, h']; linarith [he i, hd i]
      · simp [goodIncrement, h, h']; linarith [he i, hd i]
    · simp [goodIncrement, h]; linarith [he i, hd i]
  have a := sum_le_sum (s := range N) (fun i _ => point i)
  rw [sum_add_distrib, sum_add_distrib] at a
  simp only [div_eq_mul_inv, ← sum_mul] at a
  have b := sum_range_succ' δ N
  rw [sum_range_succ] at b
  norm_num at a
  linarith [hd N]

theorem good_level_nonsummable (δ e : ℕ → ℝ)
    (hd : ∀ i, 0 ≤ δ i) (he : ∀ i, 0 ≤ e i)
    (hne : ¬ Summable δ) (hs : Summable e) :
    ¬ Summable (goodIncrement δ e) := by
  intro hg
  apply hne
  have hg0 (i : ℕ) : 0 ≤ goodIncrement δ e i := by
    unfold goodIncrement
    split <;> simp_all
  apply summable_of_sum_range_le hd
    (c := 2 * (∑' i, goodIncrement δ e i) + 2 * (∑' i, e i) + 2 * δ 0)
  intro N
  have a := good_level_budget δ e hd he N
  have b := hg.sum_le_tsum (range N) (fun i _ => hg0 i)
  have c := hs.sum_le_tsum (range N) (fun i _ => he i)
  linarith

/-- Finite cutoffs and column budgets suffice for global summability.
No uniform cutoff and no independence of rows are required. -/
theorem charge_transport (r e b : ℕ → ℝ) (w : ℕ → ℕ → ℝ) (cut : ℕ → ℕ)
    (hr : ∀ i, 0 ≤ r i) (he : ∀ i, 0 ≤ e i) (hb : ∀ j, 0 ≤ b j)
    (hw : ∀ i j, 0 ≤ w i j) (se : Summable e) (sb : Summable b)
    (row : ∀ i, r i ≤ e i + ∑ j ∈ range (cut i), w i j)
    (column : ∀ N j, ∑ i ∈ range N, w i j ≤ b j) :
    Summable r := by
  apply summable_of_sum_range_le hr (c := (∑' i, e i) + ∑' j, b j)
  intro N
  let K := ∑ i ∈ range N, cut i
  have hk (i : ℕ) (hi : i ∈ range N) : cut i ≤ K :=
    single_le_sum (fun j _ => Nat.zero_le (cut j)) hi
  have widen (i : ℕ) (hi : i ∈ range N) :
      (∑ j ∈ range (cut i), w i j) ≤ ∑ j ∈ range K, w i j := by
    apply sum_le_sum_of_subset_of_nonneg
    · intro j hj
      exact mem_range.mpr (lt_of_lt_of_le (mem_range.mp hj) (hk i hi))
    · intro j _ _
      exact hw i j
  calc
    _ ≤ ∑ i ∈ range N, (e i + ∑ j ∈ range K, w i j) :=
      sum_le_sum fun i hi => (row i).trans (add_le_add_left (widen i hi) _)
    _ = (∑ i ∈ range N, e i) + ∑ j ∈ range K, ∑ i ∈ range N, w i j := by
      rw [sum_add_distrib]
      congr 1
      exact sum_comm
    _ ≤ (∑ i ∈ range N, e i) + ∑ j ∈ range K, b j :=
      add_le_add le_rfl (sum_le_sum fun j _ => column N j)
    _ ≤ _ := add_le_add (se.sum_le_tsum _ fun i _ => he i)
      (sb.sum_le_tsum _ fun j _ => hb j)

/-- Weighted triangle inequality with no division by either weight. -/
lemma weighted_triangle_sq (X Z y r s : ℝ)
    (hx : 0 ≤ X) (hz : 0 ≤ Z) (hy : 0 ≤ y) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (tri : y ≤ r+s) :
    X*Z*y^2 ≤ X*(X+Z)*r^2 + Z*(X+Z)*s^2 := by
  have h := (sq_le_sq₀ hy (add_nonneg hr hs)).mpr tri
  calc
    _ ≤ X*Z*(r+s)^2 := mul_le_mul_of_nonneg_left h (mul_nonneg hx hz)
    _ ≤ _ := by nlinarith [sq_nonneg (X*r-Z*s)]

/-- One shared complex scalar must pay for both hit rows and miss rows.
The result is independent of phases and does not require disjoint sets. -/
theorem hit_miss_pressure (A B : Finset ℕ) (x y : ℕ → ℂ) (h : ℂ)
    (hit : 0 < ∑ i ∈ A, ‖x i‖^2)
    (miss : ∀ i ∈ B, y i = 0) :
    (∑ i ∈ B, ‖x i‖^2) * (∑ i ∈ A, ‖y i‖^2) ≤
      ((∑ i ∈ A, ‖x i‖^2) + (∑ i ∈ B, ‖x i‖^2)) *
      ((∑ i ∈ A, ‖y i-h*x i‖^2) + (∑ i ∈ B, ‖y i-h*x i‖^2)) := by
  let X := ∑ i ∈ A, ‖x i‖^2
  let Z := ∑ i ∈ B, ‖x i‖^2
  let Y := ∑ i ∈ A, ‖y i‖^2
  let R := ∑ i ∈ A, ‖y i-h*x i‖^2
  let T := ∑ i ∈ B, ‖y i-h*x i‖^2
  have hx : 0 < X := hit
  have hz : 0 ≤ Z := sum_nonneg fun i _ => sq_nonneg _
  have point (i : ℕ) :
      X*Z*‖y i‖^2 ≤
        X*(X+Z)*‖y i-h*x i‖^2 + Z*(X+Z)*‖h*x i‖^2 := by
    apply weighted_triangle_sq _ _ _ _ _ hx.le hz (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
    have h' := norm_add_le (y i-h*x i) (h*x i)
    simpa only [sub_add_cancel] using h'
  have hs : X*Z*Y ≤ X*(X+Z)*R + Z*(X+Z)*(‖h‖^2*X) := by
    calc
      _ = ∑ i ∈ A, X*Z*‖y i‖^2 := by rw [mul_sum]
      _ ≤ ∑ i ∈ A, (X*(X+Z)*‖y i-h*x i‖^2 + Z*(X+Z)*‖h*x i‖^2) :=
        sum_le_sum fun i _ => point i
      _ = _ := by simp only [sum_add_distrib, norm_mul, mul_pow, ← mul_sum]; rfl
  have ht : T = ‖h‖^2*Z := by
    dsimp [T,Z]
    rw [mul_sum]
    apply sum_congr rfl
    intro i hi
    rw [miss i hi, zero_sub, norm_neg, norm_mul, mul_pow]
  change Z*Y ≤ (X+Z)*(R+T)
  apply le_of_mul_le_mul_left ?_ hx
  calc
    X*(Z*Y) = X*Z*Y := by ring
    _ ≤ _ := hs
    _ = X*((X+Z)*(R+T)) := by rw [ht]; ring

/-- The common logarithmic derivative coefficient at positive shift d
has been removed from the full convolution row. -/
def remainingRow (a h : ℕ → ℂ) (d i : ℕ) : ℂ :=
  (∑ j ∈ range (i+d), h (i+d-j)*a j) - h d*a i

/-- Actual signed coefficient rows, with degree-indexed zeros included.
The miss set consists of lower endpoints whose translated coefficient is zero. -/
theorem common_shift_pressure (a h : ℕ → ℂ) (d : ℕ) (A B : Finset ℕ)
    (row : ∀ n : ℕ, (n : ℂ)*a n = ∑ j ∈ range n, h (n-j)*a j)
    (hit : 0 < ∑ i ∈ A, ‖a i‖^2)
    (miss : ∀ i ∈ B, a (i+d) = 0) :
    (∑ i ∈ B, ‖a i‖^2) * (∑ i ∈ A, ‖((i+d : ℕ) : ℂ)*a (i+d)‖^2) ≤
      ((∑ i ∈ A, ‖a i‖^2) + (∑ i ∈ B, ‖a i‖^2)) *
      ((∑ i ∈ A, ‖remainingRow a h d i‖^2) +
       (∑ i ∈ B, ‖remainingRow a h d i‖^2)) := by
  have eq (i : ℕ) : remainingRow a h d i = ((i+d : ℕ) : ℂ)*a (i+d)-h d*a i := by
    unfold remainingRow
    rw [← row]
  simp_rw [eq]
  exact hit_miss_pressure A B a (fun i => ((i+d : ℕ) : ℂ)*a (i+d)) (h d) hit
    (fun i hi => by rw [miss i hi, mul_zero])

/-- Two paths around a rectangle use the same two symbol coefficients.
Eliminating these coefficients yields a defect independent of the top entry. -/
theorem rectangle_commutator (a b c d h k p q r : ℂ) :
    (p-q)*b*c =
      a*((r*d-k*b)-(r*d-h*c)) + c*(p*b-h*a) - b*(q*c-k*a) := by
  ring

theorem rectangle_residual_bound (a b c d h k p q r : ℂ) :
    ‖(p-q)*b*c‖ ≤
      ‖a‖*(‖r*d-k*b‖+‖r*d-h*c‖) + ‖c‖*‖p*b-h*a‖ + ‖b‖*‖q*c-k*a‖ := by
  rw [rectangle_commutator a b c d h k p q r]
  calc
    _ ≤ ‖a*((r*d-k*b)-(r*d-h*c)) + c*(p*b-h*a)‖ + ‖b*(q*c-k*a)‖ :=
      norm_sub_le _ _
    _ ≤ (‖a*((r*d-k*b)-(r*d-h*c))‖ + ‖c*(p*b-h*a)‖) + ‖b*(q*c-k*a)‖ :=
      add_le_add_right (norm_add_le _ _) _
    _ = (‖a‖*‖(r*d-k*b)-(r*d-h*c)‖ + ‖c‖*‖p*b-h*a‖) + ‖b‖*‖q*c-k*a‖ := by
      simp only [norm_mul]
    _ ≤ _ := add_le_add_right (add_le_add_right
      (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (norm_nonneg _)) _) _

lemma four_square (a b c d e f g : ℝ) :
    (a*(b+c)+d*e+f*g)^2 ≤ (2*a^2+d^2+f^2)*(b^2+c^2+e^2+g^2) := by
  nlinarith [sq_nonneg (a*c-a*b), sq_nonneg (a*e-d*b), sq_nonneg (a*g-f*b),
    sq_nonneg (a*e-d*c), sq_nonneg (a*g-f*c), sq_nonneg (d*g-f*e)]

/-- The two common shifts must jointly spend residual energy on an actual
coefficient rectangle. The upper corner need not be nonzero. -/
theorem common_rectangle_energy (a h : ℕ → ℂ) (s u v : ℕ)
    (row : ∀ n : ℕ, (n : ℂ)*a n = ∑ j ∈ range n, h (n-j)*a j) :
    ‖(((s+u : ℕ) : ℂ)-((s+v : ℕ) : ℂ))*a (s+u)*a (s+v)‖^2 ≤
      (2*‖a s‖^2+‖a (s+v)‖^2+‖a (s+u)‖^2) *
      (‖remainingRow a h v (s+u)‖^2+‖remainingRow a h u (s+v)‖^2+
       ‖remainingRow a h u s‖^2+‖remainingRow a h v s‖^2) := by
  have eq (d i : ℕ) :
      remainingRow a h d i = ((i+d : ℕ) : ℂ)*a (i+d)-h d*a i := by
    unfold remainingRow
    rw [← row]
  simp only [eq, show s+v+u = s+u+v by omega]
  have b := rectangle_residual_bound (a s) (a (s+u)) (a (s+v)) (a (s+u+v))
    (h u) (h v) ((s+u : ℕ) : ℂ) ((s+v : ℕ) : ℂ) ((s+u+v : ℕ) : ℂ)
  refine ((sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr b).trans ?_
  exact four_square _ _ _ _ _ _ _

/-- In particular two unequal shifts cannot both fit all four actual rows. -/
theorem rectangle_not_exact_fit (a b c d h k p q r : ℂ)
    (pq : p ≠ q) (hb : b ≠ 0) (hc : c ≠ 0)
    (ru : p*b-h*a = 0) (rv : q*c-k*a = 0)
    (topv : r*d-k*b = 0) (topu : r*d-h*c = 0) : False := by
  have e := rectangle_commutator a b c d h k p q r
  have z : (p-q)*b*c = 0 := by
    simpa only [ru, rv, topv, topu, sub_zero, mul_zero, add_zero] using e
  exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr pq) hb) hc z

#print axioms rectangle_commutator
#print axioms rectangle_residual_bound
#print axioms common_rectangle_energy
#print axioms rectangle_not_exact_fit

#print axioms good_level_budget
#print axioms good_level_nonsummable
#print axioms charge_transport
#print axioms hit_miss_pressure
#print axioms common_shift_pressure
end Erdos517.Significant
