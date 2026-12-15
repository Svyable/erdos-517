module

public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public section

open Filter

namespace Erdos517.SparseTruncation

/-- The numerical core of the forward/reverse derivative step in
Akhtari–Vaaler. Index j+1 is the tagged coefficient among K+2 terms. -/
theorem rank_binomial_merge (K j : ℕ) (w p q M : ℝ) (hw : 0 < w)
    (hf : p*q ≤ w * ((K.choose j : ℕ) : ℝ) * M)
    (hb : (w-p)*q ≤ w * ((K.choose (j+1) : ℕ) : ℝ) * M) :
    q ≤ (((K+1).choose (j+1) : ℕ) : ℝ) * M := by
  apply le_of_mul_le_mul_left _ hw
  rw [Nat.choose_succ_succ, Nat.cast_add, add_mul, mul_add]
  nlinarith only [hf, hb]

/-- Once sparse truncation bounds a tagged coefficient by its support rank,
no cofinal polynomial bound for the truncation's support count is possible. -/
theorem no_cofinal_rank_majorant (n : ℕ → ℕ) (m A : ℕ)
    (hs : ∃ j : ℕ, m + A*j < n j)
    (C : ℕ → ℝ)
    (h : ∀ j : ℕ, ∀ᶠ r : ℝ in atTop, r^(n j) ≤ C j * r^(m+A*j)) :
    False := by
  obtain ⟨j, hj⟩ := hs
  obtain ⟨r, hr, hrbound⟩ := ((eventually_gt_atTop (max 1 (C j))).and (h j)).exists
  have hr1 : 1 < r := lt_of_le_of_lt (le_max_left _ _) hr
  have hrC : C j < r := lt_of_le_of_lt (le_max_right _ _) hr
  have hp : 0 < r^(m+A*j) := pow_pos (zero_lt_one.trans hr1) _
  have hl : r^(m+A*j+1) ≤ r^(n j) := pow_le_pow_right₀ hr1.le hj
  rw [pow_succ] at hl
  have hh := hl.trans hrbound
  rw [mul_comm (r^(m+A*j)) r] at hh
  exact (not_le_of_gt hrC) (le_of_mul_le_mul_right hh hp)

/-- A cofinal set version, with polynomial truncation estimate only at radii
where the support count is polynomially bounded. -/
theorem no_cofinal_sequence_rank_majorant (n : ℕ → ℕ) (m A : ℕ)
    (hs : ∃ j : ℕ, m + A*j < n j)
    (C : ℕ → ℝ) (r : ℕ → ℝ) (hr : Tendsto r atTop atTop)
    (h : ∀ j : ℕ, ∀ᶠ k : ℕ in atTop, r k ^ (n j) ≤ C j * (r k)^(m+A*j)) :
    False := by
  obtain ⟨j, hj⟩ := hs
  obtain ⟨k, hk, hb⟩ := ((hr.eventually (eventually_gt_atTop (max 1 (C j)))).and (h j)).exists
  have hr1 : 1 < r k := lt_of_le_of_lt (le_max_left _ _) hk
  have hrC : C j < r k := lt_of_le_of_lt (le_max_right _ _) hk
  have hp : 0 < (r k)^(m+A*j) := pow_pos (zero_lt_one.trans hr1) _
  have hl : (r k)^(m+A*j+1) ≤ (r k)^(n j) := pow_le_pow_right₀ hr1.le hj
  rw [pow_succ] at hl
  have hh := hl.trans hb
  rw [mul_comm ((r k)^(m+A*j)) (r k)] at hh
  exact (not_le_of_gt hrC) (le_of_mul_le_mul_right hh hp)

theorem fabry_exceeds_affine (n : ℕ → ℕ) (m A : ℕ)
    (hn : Tendsto (fun j : ℕ => (n j : ℝ) / (j : ℝ)) atTop atTop) :
    ∃ j : ℕ, m + A*j < n j := by
  obtain ⟨j, hj, hratio⟩ :=
    ((eventually_gt_atTop (0 : ℕ)).and (hn.eventually (eventually_gt_atTop ((m+A : ℕ) : ℝ)))).exists
  have hj' : (0 : ℝ) < j := by exact_mod_cast hj
  have h₁ : ((m : ℝ) + A) * j < n j := by
    have h₂ := (lt_div_iff₀ hj').mp hratio
    simpa only [Nat.cast_add] using h₂
  have h₂ : (m : ℝ) ≤ (m : ℝ) * j := by
    have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast hj
    simpa using mul_le_mul_of_nonneg_left hj1 (Nat.cast_nonneg m)
  refine ⟨j, ?_⟩
  exact_mod_cast (show (m : ℝ) + (A : ℝ) * j < n j by linarith only [h₁,h₂])

/-- AV's rank-specific binomial bound, with a truncation containing
cofinally only polynomially many terms, rules out Fabry support. -/
theorem no_cofinal_sparse_truncations (n count : ℕ → ℕ) (m A : ℕ)
    (hn : Tendsto (fun j : ℕ => (n j : ℝ) / (j : ℝ)) atTop atTop)
    (r : ℕ → ℝ) (hr : Tendsto r atTop atTop)
    (D : ℝ) (C : ℕ → ℝ) (hC : ∀ j, 0 ≤ C j)
    (hcount : ∀ᶠ k : ℕ in atTop, (count k : ℝ) ≤ D * r k ^ A)
    (hcoeff : ∀ j, ∀ᶠ k : ℕ in atTop,
      r k ^ (n j) ≤ (C j * r k ^ m) * ((count k).choose j : ℝ)) : False := by
  apply no_cofinal_sequence_rank_majorant n m A (fabry_exceeds_affine n m A hn)
    (fun j => C j * D^j) r hr
  intro j
  filter_upwards [hcount, hcoeff j, hr.eventually (eventually_ge_atTop 0)] with k hc hj hk
  have hc' : ((count k).choose j : ℝ) ≤ (D * r k ^ A) ^ j := by
    calc
      ((count k).choose j : ℝ) ≤ (count k : ℝ) ^ j := by
        exact_mod_cast Nat.choose_le_pow (count k) j
      _ ≤ _ := pow_le_pow_left₀ (Nat.cast_nonneg _) hc _
  calc
    r k ^ (n j) ≤ (C j * r k ^ m) * ((count k).choose j : ℝ) := hj
    _ ≤ (C j * r k ^ m) * (D * r k ^ A) ^ j :=
      mul_le_mul_of_nonneg_left hc' (mul_nonneg (hC j) (pow_nonneg hk _))
    _ = C j * D ^ j * (r k) ^ (m+A*j) := by rw [mul_pow, ← pow_mul, pow_add]; ring

#print axioms fabry_exceeds_affine
#print axioms no_cofinal_sparse_truncations
#print axioms rank_binomial_merge
#print axioms no_cofinal_rank_majorant
#print axioms no_cofinal_sequence_rank_majorant
end Erdos517.SparseTruncation
