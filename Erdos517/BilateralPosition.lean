import Mathlib

open Finset
open scoped BigOperators

namespace Erdos517.BilateralPosition

variable {K : Type*} [Field K] [CharZero K]

/-- Actual consecutive support, with zero-extension to all integer indices. -/
def SupportEnumeration (a : ℤ → K) (s : ℕ → ℕ) : Prop :=
  StrictMono s ∧ ∀ t : ℤ, a t ≠ 0 ↔ ∃ i, (s i : ℤ) = t

/-- The coefficient identity of P D F = B F, D = z d/dz,
    normalized at zero.  The upper summation padding is harmless
    because both coefficient tables vanish beyond their degrees. -/
def CoefficientRecurrence (a : ℤ → K) (P B : ℕ → K)
    (m d p : ℕ) : Prop :=
  P 0 ≠ 0 ∧
  (∀ j > m, P j = 0) ∧ (∀ j > m+d, B j = 0) ∧
  ∀ n : ℕ, P 0 * (n : K) * a n =
    ∑ j ∈ Icc 1 (m+d+p),
      (B j - ((n : K) - (j : K)) * P j) * a ((n : ℤ) - (j : ℤ))

def gap (s : ℕ → ℕ) (i : ℕ) : ℕ := s (i+1) - s i

/-- A repeated single-predecessor long-gap pattern would force the same
    absolute Taylor position, not just the same translated shadow. -/
theorem position_rigidity {a : ℤ → K} {P B : ℕ → K}
    {s : ℕ → ℕ} {m d p i : ℕ}
    (hs : SupportEnumeration a s)
    (hr : CoefficientRecurrence a P B m d p)
    (hp : 0 < p) (hBp : B p ≠ 0)
    (hy : gap s (i+1) ≤ d) (hym : m < gap s (i+1))
    (hwide : m+d < gap s i + gap s (i+1))
    (hblank : p < gap s (i+2)) :
    B (gap s (i+1)) ≠ 0 ∧
      (s (i+2) : K) *
          (P 0 * B (p+gap s (i+1)) - P p * B (gap s (i+1))) +
        B p * B (gap s (i+1)) = 0 := by
  classical
  rcases hs with ⟨hm,hs⟩
  rcases hr with ⟨hP0,hP,hB,hrec⟩
  let n := s (i+2)
  let y := gap s (i+1)
  have h01 : s i < s (i+1) := hm (by omega)
  have h12 : s (i+1) < n := hm (by omega)
  have h23 : n < s (i+3) := hm (by omega)
  have hyEq : n = s (i+1) + y := by
    dsimp [n,y,gap]
    omega
  have hW : s i + (m+d) < n := by
    simp only [gap] at hwide
    dsimp [n] at *
    omega
  have hNF : n+p < s (i+3) := by
    simp only [gap] at hblank
    dsimp [n] at *
    omega
  have hny : a ((n : ℤ) - (y : ℤ)) = a (s (i+1) : ℤ) := by
    congr 1
    omega
  have hypos : 0 < y := by
    dsimp [y,gap]
    omega
  have han : a (n : ℤ) ≠ 0 := (hs _).mpr ⟨i+2,rfl⟩
  have hav : a (s (i+1) : ℤ) ≠ 0 := (hs _).mpr ⟨i+1,rfl⟩
  have prior (j : ℕ) (hj : 1 ≤ j) (hjW : j ≤ m+d) (hne : j ≠ y) :
      a ((n : ℤ) - (j : ℤ)) = 0 := by
    by_contra h
    obtain ⟨k,hk⟩ := (hs _).mp h
    have hklo : i < k := by
      by_contra! hh
      have := hm.monotone hh
      omega
    have hkhi : k < i+2 := by
      by_contra! hh
      have := hm.monotone hh
      dsimp [n] at *
      omega
    have hkval : k = i+1 := by omega
    subst k
    exact hne (by omega)
  have blank : a ((n+p : ℕ) : ℤ) = 0 := by
    by_contra h
    obtain ⟨k,hk⟩ := (hs _).mp h
    have hklo : i+2 < k := by
      by_contra! hh
      have := hm.monotone hh
      dsimp [n] at *
      omega
    have hkhi : k < i+3 := by
      by_contra! hh
      have := hm.monotone hh
      omega
    omega
  have prior2 (j : ℕ) (hj : j ≤ m+d)
      (hne1 : j ≠ p) (hne2 : j ≠ p+y) :
      a (((n+p : ℕ) : ℤ) - (j : ℤ)) = 0 := by
    by_contra h
    obtain ⟨k,hk⟩ := (hs _).mp h
    have hklo : i < k := by
      by_contra! hh
      have := hm.monotone hh
      omega
    have hkhi : k < i+3 := by
      by_contra! hh
      have := hm.monotone hh
      omega
    have hkval : k = i+1 ∨ k = i+2 := by omega
    rcases hkval with rfl|rfl
    · exact hne2 (by omega)
    · dsimp [n] at *
      exact hne1 (by omega)
  have hym' : m < y := hym
  have hy' : y ≤ d := hy
  have hmemY : y ∈ Icc 1 (m+d+p) := mem_Icc.mpr ⟨by omega,by omega⟩
  have hmemP : p ∈ Icc 1 (m+d+p) := mem_Icc.mpr ⟨by omega,by omega⟩
  have hmemPY : p+y ∈ Icc 1 (m+d+p) := mem_Icc.mpr ⟨by omega,by omega⟩
  have hAP : P y = 0 := hP y hym'
  have hAPY : P (p+y) = 0 := hP _ (by omega)
  have eq1 : P 0 * (n : K) * a n = B y * a (s (i+1) : ℤ) := by
    have h := hrec n
    rw [sum_eq_single y] at h
    · simpa [hAP,hny] using h
    · intro j hj hne
      by_cases hjW : j ≤ m+d
      · rw [prior j (mem_Icc.mp hj).1 hjW hne,mul_zero]
      · rw [hB j (by omega),hP j (by omega)]
        ring
    · exact fun h => (h hmemY).elim
  have hBy : B y ≠ 0 := by
    intro h
    rw [h,zero_mul] at eq1
    have hn : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    exact (mul_ne_zero (mul_ne_zero hP0 hn) han) eq1
  let f : ℕ → K := fun j =>
      (B j - (((n+p : ℕ) : K) - (j : K)) * P j) *
        a (((n+p : ℕ) : ℤ) - (j : ℤ))
  have hzero (j : ℕ) (hne1 : j ≠ p) (hne2 : j ≠ p+y) : f j = 0 := by
    dsimp [f]
    by_cases hjW : j ≤ m+d
    · rw [prior2 j hjW hne1 hne2,mul_zero]
    · rw [hB j (by omega),hP j (by omega)]
      ring
  have hsum : (∑ j ∈ Icc 1 (m+d+p), f j) = f (p+y) + f p := by
    rw [← sum_erase_add _ _ hmemP]
    rw [sum_eq_single (p+y)]
    · intro j hj hne
      exact hzero j (ne_of_mem_erase hj) hne
    · intro hn
      exact (hn (mem_erase.mpr ⟨by omega,hmemPY⟩)).elim
  have h := hrec (n+p)
  rw [blank,mul_zero] at h
  change 0 = ∑ j ∈ Icc 1 (m+d+p), f j at h
  rw [hsum] at h
  have heqP : f p = (B p - (n : K)*P p)*a n := by
    dsimp [f]
    rw [show (((n+p : ℕ) : ℤ) - (p : ℤ)) = (n : ℤ) by omega]
    push_cast
    ring
  have heqPY : f (p+y) = B (p+y)*a (s (i+1) : ℤ) := by
    dsimp [f]
    rw [hAPY,show (((n+p : ℕ) : ℤ) - ((p+y : ℕ) : ℤ)) = (s (i+1) : ℤ) by omega]
    ring
  rw [heqP,heqPY] at h
  have hz :
      ((n : K)*(P 0*B (p+y)-P p*B y)+B p*B y) *
        a (s (i+1) : ℤ) = 0 := by
    linear_combination -(P 0*(n:K))*h - (B p-(n:K)*P p)*eq1
  exact ⟨hBy,(mul_eq_zero.mp hz).resolve_right hav⟩

theorem position_unique {P B : ℕ → K} {p y n n' : ℕ}
    (hp : B p ≠ 0) (hy : B y ≠ 0)
    (h : (n:K)*(P 0*B (p+y)-P p*B y)+B p*B y=0)
    (h' : (n':K)*(P 0*B (p+y)-P p*B y)+B p*B y=0) :
    n=n' := by
  have hc : P 0*B (p+y)-P p*B y ≠ 0 := by
    intro he
    rw [he,mul_zero,zero_add] at h
    exact (mul_ne_zero hp hy) h
  have he : ((n:K)-(n':K))*(P 0*B (p+y)-P p*B y)=0 := by
    linear_combination h-h'
  have hcast : (n:K)=(n':K) := sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right hc)
  exact_mod_cast hcast

end Erdos517.BilateralPosition
