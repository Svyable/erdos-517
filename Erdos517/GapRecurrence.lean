module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

open scoped BigOperators
namespace Erdos517.GapRecurrence

variable {K : Type*} [Field K] [CharZero K]

/-- Coefficient recurrence obtained from the logarithmic-derivative identity.
It suffices to require it for n at least the recurrence width. -/
def Holds (L μ : ℕ) (B D c : ℕ → K) : Prop :=
  ∀ n : ℕ, L ≤ n →
    D 0 * ((n : K) - (μ : K)) * c n =
      ∑ j ∈ Finset.Icc 1 L, (B j - ((n - j : ℕ) : K) * D j) * c (n - j)

omit [CharZero K] in
/-- Convert the coefficient convolution of Dz g' - Bg = 0 into the bounded-width recurrence. -/
theorem holds_of_convolution {L μ : ℕ} {B D c : ℕ → K}
    (h0 : B 0 = (μ : K) * D 0)
    (hB : ∀ j, L < j → B j = 0) (hD : ∀ j, L < j → D j = 0)
    (hc : ∀ n, (∑ j ∈ Finset.range (n+1),
      (B j - ((n-j : ℕ) : K) * D j) * c (n-j)) = 0) :
    Holds L μ B D c := by
  intro n hn
  let F : ℕ → K := fun j => (B j - ((n-j : ℕ) : K) * D j) * c (n-j)
  have hsub : insert 0 (Finset.Icc 1 L) ⊆ Finset.range (n+1) := by
    intro j hj
    simp only [Finset.mem_insert, Finset.mem_Icc, Finset.mem_range] at hj ⊢
    omega
  have hsum : (∑ j ∈ insert 0 (Finset.Icc 1 L), F j) = ∑ j ∈ Finset.range (n+1), F j := by
    apply Finset.sum_subset hsub
    intro j _ hj
    have hj' : L < j := by
      simp only [Finset.mem_insert, Finset.mem_Icc] at hj
      omega
    simp [F, hB j hj', hD j hj']
  rw [Finset.sum_insert (by simp : 0 ∉ Finset.Icc 1 L)] at hsum
  have hz : F 0 + (∑ j ∈ Finset.Icc 1 L, F j) = 0 := hsum.trans (hc n)
  change D 0 * ((n : K) - (μ : K)) * c n = ∑ j ∈ Finset.Icc 1 L, F j
  have he : F 0 = -(D 0 * ((n : K) - (μ : K)) * c n) := by
    simp only [F, Nat.sub_zero, h0]
    ring
  rw [he] at hz
  exact neg_add_eq_zero.mp hz

/-- The local single-gap obstruction, stated without assuming an enumeration of the support. -/
theorem gap_le_width {L μ a b : ℕ} {B D c : ℕ → K}
    (h : Holds L μ B D c) (hD : D 0 ≠ 0) (hab : a < b) (hμ : μ < b)
    (hcb : c b ≠ 0) (hgap : ∀ t, a < t → t < b → c t = 0) :
    b - a ≤ L := by
  by_contra! hlarge
  have hbL : L ≤ b := by omega
  have hz : (∑ j ∈ Finset.Icc 1 L, (B j - ((b - j : ℕ) : K) * D j) * c (b-j)) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    have hh := Finset.mem_Icc.mp hj
    rw [hgap (b-j) (by omega) (by omega), mul_zero]
  have hnb : ((b : K) - (μ : K)) ≠ 0 := by
    apply sub_ne_zero.mpr
    exact_mod_cast hμ.ne'
  exact (mul_ne_zero (mul_ne_zero hD hnb) hcb) ((h b hbL).trans hz)

omit [CharZero K] in
/-- Two empty intervals around a nonzero coefficient isolate one recurrence lag. -/
theorem isolated_lag {L μ a n b j : ℕ} {B D c : ℕ → K}
    (h : Holds L μ B D c) (hj : j ∈ Finset.Icc 1 L)
    (hL : L < n + j - a) (hnb : n + j < b)
    (hcn : c n ≠ 0) (hl : ∀ t, a < t → t < n → c t = 0)
    (hr : ∀ t, n < t → t < b → c t = 0) :
    B j = (n : K) * D j := by
  have hAt : L ≤ n + j := by omega
  have hj' := Finset.mem_Icc.mp hj
  have hrow := h (n+j) hAt
  rw [hr (n+j) (by omega) hnb, mul_zero] at hrow
  rw [Finset.sum_eq_single j] at hrow
  · have ht : n+j-j = n := by omega
    rw [ht] at hrow
    exact sub_eq_zero.mp ((mul_eq_zero.mp hrow.symm).resolve_right hcn)
  · intro k hk hkne
    have hk' := Finset.mem_Icc.mp hk
    have ha' : a < n+j-k := by omega
    by_cases hkn : k < j
    · rw [hr (n+j-k) (by omega) (by omega), mul_zero]
    · rw [hl (n+j-k) ha' (by omega), mul_zero]
  · exact fun hn => (hn hj).elim

/-- The singled-out coefficient lag has at most one exceptional central index. -/
theorem exceptional_index_unique {B D : ℕ → K} {j u v : ℕ}
    (hD : D j ≠ 0) (hu : B j = (u : K) * D j) (hv : B j = (v : K) * D j) : u = v := by
  have hh : (u : K) = (v : K) := mul_right_cancel₀ hD (hu.symm.trans hv)
  exact_mod_cast hh

omit [CharZero K] in
/-- The lag s gives the adjacent-gap obstruction for width d+s. -/
theorem adjacent_exception {d s μ a n b : ℕ} {B D c : ℕ → K}
    (h : Holds (d+s) μ B D c) (hs : 0 < s)
    (hleft : d < n-a) (hright : s < b-n)
    (hcn : c n ≠ 0) (hl : ∀ t, a < t → t < n → c t = 0)
    (hr : ∀ t, n < t → t < b → c t = 0) :
    B s = (n : K) * D s := by
  apply isolated_lag h (show s ∈ Finset.Icc 1 (d+s) from Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    (a := a) (b := b) (by omega) (by omega) hcn hl hr

end Erdos517.GapRecurrence

#print axioms Erdos517.GapRecurrence.gap_le_width
#print axioms Erdos517.GapRecurrence.isolated_lag
#print axioms Erdos517.GapRecurrence.exceptional_index_unique
#print axioms Erdos517.GapRecurrence.adjacent_exception


namespace Erdos517.GapRecurrence

/-- A potential for the regime in which long gaps charge their right neighbors. -/
def charge (M m : ℤ) : ℤ := max (2*M) (M+2*m)
def potential (M m x : ℤ) : ℤ := if M < x then charge M m - 2*(M+m) else 0

/-- A single allowed adjacent pair satisfies an amortized bound on the next gap. -/
theorem charge_right_pair {M m a b : ℤ}
    (hb : b ≤ M+m) (h : a ≤ M ∨ b ≤ m) :
    2*b ≤ charge M m + potential M m a - potential M m b := by
  have h₁ : 2*M ≤ charge M m := le_max_left _ _
  have h₂ : M+2*m ≤ charge M m := le_max_right _ _
  unfold potential
  split <;> split <;> omega

/-- Summing the pair inequalities telescopes; the endpoint cost is independent of length. -/
theorem charge_right_window (M m : ℤ)
    (g : ℕ → ℤ) (N : ℕ) (hcap : ∀ i, g i ≤ M+m)
    (h : ∀ i < N, g i ≤ M ∨ g (i+1) ≤ m) :
    2 * (∑ i ∈ Finset.range N, g (i+1)) ≤
      (N : ℤ) * charge M m + potential M m (g 0) - potential M m (g N) := by
  have ht := Finset.sum_le_sum (s := Finset.range N)
    (fun i hi => charge_right_pair (hcap (i+1)) (h i (Finset.mem_range.mp hi)))
  rw [← Finset.mul_sum] at ht
  calc
    _ ≤ ∑ i ∈ Finset.range N, (charge M m + potential M m (g i) - potential M m (g (i+1))) := ht
    _ = _ := by
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_range, nsmul_eq_mul]
      have htel := Finset.sum_range_sub (fun i => potential M m (g i)) N
      rw [Finset.sum_sub_distrib] at htel
      linarith only [htel]

/-- The left-charging regime is obtained by reversing the sequence. -/
theorem charge_left_pair {M m a b : ℤ}
    (ha : a ≤ M+m) (h : a ≤ m ∨ b ≤ M) :
    2*a ≤ charge M m + potential M m b - potential M m a :=
  charge_right_pair ha h.symm

/-- The left-charging inequality telescopes in the reverse direction. -/
theorem charge_left_window (M m : ℤ) (g : ℕ → ℤ) (N : ℕ)
    (hcap : ∀ i, g i ≤ M+m)
    (h : ∀ i < N, g i ≤ m ∨ g (i+1) ≤ M) :
    2 * (∑ i ∈ Finset.range N, g i) ≤
      (N : ℤ) * charge M m + potential M m (g N) - potential M m (g 0) := by
  have ht := Finset.sum_le_sum (s := Finset.range N)
    (fun i hi => charge_left_pair (hcap i) (h i (Finset.mem_range.mp hi)))
  rw [← Finset.mul_sum] at ht
  calc
    _ ≤ ∑ i ∈ Finset.range N, (charge M m + potential M m (g (i+1)) - potential M m (g i)) := ht
    _ = _ := by
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_range, nsmul_eq_mul]
      have htel := Finset.sum_range_sub (fun i => potential M m (g i)) N
      rw [Finset.sum_sub_distrib] at htel
      linarith only [htel]

theorem endpoint_cost (M m a b : ℤ) (hm : 0 ≤ m) (hM : 0 ≤ M) :
    potential M m a - potential M m b ≤ 2*(M+m) - charge M m := by
  have h : charge M m ≤ 2*(M+m) := max_le (by omega) (by omega)
  unfold potential
  split <;> split <;> omega

end Erdos517.GapRecurrence

#print axioms Erdos517.GapRecurrence.charge_left_window
#print axioms Erdos517.GapRecurrence.endpoint_cost
#print axioms Erdos517.GapRecurrence.charge_right_pair
#print axioms Erdos517.GapRecurrence.charge_right_window
#print axioms Erdos517.GapRecurrence.charge_left_pair
#print axioms Erdos517.GapRecurrence.holds_of_convolution
