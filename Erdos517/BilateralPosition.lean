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
    (hp : 0 < p)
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
  change s (i+1) < s (i+2) at h12
  change s (i+2) < s (i+3) at h23
  have hyEq : n = s (i+1) + y := by
    change s (i+2) = s (i+1) + (s (i+2)-s (i+1))
    omega
  have hW : s i + (m+d) < n := by
    change m+d < (s (i+1)-s i)+(s (i+2)-s (i+1)) at hwide
    change s i+(m+d)<s (i+2)
    omega
  have hNF : n+p < s (i+3) := by
    change p < s (i+3)-s (i+2) at hblank
    change s (i+2)+p<s (i+3)
    omega
  have hny : a ((n : ℤ) - (y : ℤ)) = a (s (i+1) : ℤ) := by
    congr 1
    omega
  have hypos : 0 < y := by
    change 0 < s (i+2)-s (i+1)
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
    · have hz := prior2 j hjW hne1 hne2
      push_cast at hz
      rw [hz,mul_zero]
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
    rw [show (n : ℤ)+(p : ℤ)-(p : ℤ) = (n : ℤ) by omega]
    push_cast
    ring
  have heqPY : f (p+y) = B (p+y)*a (s (i+1) : ℤ) := by
    dsimp [f]
    rw [hAPY,show (n : ℤ)+(p : ℤ)-((p : ℤ)+(y : ℤ)) = (s (i+1) : ℤ) by omega]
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


/-- The disjoint triples capture exactly the long-gap obstruction.
    No analytic density theorem is used in this finite count. -/
def badTriple (s : ℕ → ℕ) (m d p k : ℕ) : Prop :=
  gap s (3*k) ≤ d ∧ gap s (3*k+1) ≤ d ∧ gap s (3*k+2) ≤ d ∧
    m+d < gap s (3*k)+gap s (3*k+1) ∧ p < gap s (3*k+2)

noncomputable def badTriples (s : ℕ → ℕ) (m d p L : ℕ) : Finset ℕ := by
  classical
  exact (range L).filter (badTriple s m d p)

theorem badTriple_count {a : ℤ → K} {P B : ℕ → K}
    {s : ℕ → ℕ} {m d p L : ℕ}
    (hs : SupportEnumeration a s) (hr : CoefficientRecurrence a P B m d p)
    (hp : 0<p) (hBp : B p ≠ 0) :
    (badTriples s m d p L).card ≤ d-m := by
  classical
  let f : ℕ → ℕ := fun k => gap s (3*k+1)
  have hmaps : Set.MapsTo f ↑(badTriples s m d p L) ↑(Icc (m+1) d) := by
    intro k hk
    simp only [mem_coe,badTriples,mem_filter,badTriple] at hk
    apply mem_Icc.mpr
    dsimp [f]
    omega
  have hinj : Set.InjOn f ↑(badTriples s m d p L) := by
    intro k hk l hl he
    simp only [mem_coe,badTriples,mem_filter,badTriple] at hk hl
    have hym : m < gap s (3*k+1) := by omega
    have hyl : m < gap s (3*l+1) := by omega
    have h1 := position_rigidity hs hr hp hk.2.2.1 hym hk.2.2.2.2.1 hk.2.2.2.2.2
    have h2 := position_rigidity hs hr hp hl.2.2.1 hyl hl.2.2.2.2.1 hl.2.2.2.2.2
    dsimp [f] at he
    rw [←he] at h2
    have hpos := position_unique hBp h1.1 h1.2 h2.2
    have hidx : 3*k+2 = 3*l+2 := hs.1.injective hpos
    omega
  have h := Finset.card_le_card_of_injOn f hmaps hinj
  simpa using h

/-- One triple pays the baseline, plus a bounded position exception or
    the exact positive excess beyond the spectral maximum gap. -/
theorem triple_tariff {x y z m d p : ℕ} (hM : max m p ≤ d) :
    x+y+z ≤ (2*d+max m p) +
      (d-max m p)*(if x≤d ∧ y≤d ∧ z≤d ∧ m+d<x+y ∧ p<z then 1 else 0) +
      (d-max m p+1)*((x-d)+(y-d)+(z-d)) := by
  by_cases hreg : x≤d ∧ y≤d ∧ z≤d
  · have he : (x-d)+(y-d)+(z-d)=0 := by omega
    rw [he,mul_zero,add_zero]
    by_cases hlong : m+d<x+y ∧ p<z
    · have h : x≤d ∧ y≤d ∧ z≤d ∧ m+d<x+y ∧ p<z :=
        ⟨hreg.1,hreg.2.1,hreg.2.2,hlong.1,hlong.2⟩
      rw [ite_eq_left h,mul_one]
      omega
    · have h : ¬(x≤d ∧ y≤d ∧ z≤d ∧ m+d<x+y ∧ p<z) := by
        tauto
      rw [ite_eq_right h,mul_zero,add_zero]
      omega
  · have h : ¬(x≤d ∧ y≤d ∧ z≤d ∧ m+d<x+y ∧ p<z) := by tauto
    rw [ite_eq_right h,mul_zero,add_zero]
    let E := (x-d)+(y-d)+(z-d)
    have hE : 1 ≤ E := by dsimp [E]; omega
    have hspan : x+y+z ≤ 3*d+E := by dsimp [E]; omega
    have hpay : d-max m p ≤ (d-max m p)*E := by
      simpa using Nat.mul_le_mul_left (d-max m p) hE
    change x+y+z ≤ (2*d+max m p)+(d-max m p+1)*E
    rw [Nat.add_mul,one_mul]
    omega

def tripleExcess (s : ℕ → ℕ) (d k : ℕ) : ℕ :=
  (gap s (3*k)-d)+(gap s (3*k+1)-d)+(gap s (3*k+2)-d)

theorem triple_span_sum {s : ℕ → ℕ} (hs : Monotone s) (L : ℕ) :
    (∑ k ∈ range L, (gap s (3*k)+gap s (3*k+1)+gap s (3*k+2))) =
      s (3*L)-s 0 := by
  induction L with
  | zero => simp
  | succ L ih =>
      rw [sum_range_succ,ih]
      simp only [gap]
      have h0 := hs (show 0 ≤ 3*L by omega)
      have h1 := hs (show 3*L ≤ 3*L+1 by omega)
      have h2 := hs (show 3*L+1 ≤ 3*L+2 by omega)
      have h3 := hs (show 3*L+2 ≤ 3*L+2+1 by omega)
      rw [show 3*(L+1)=3*L+2+1 by omega,
        show 3*L+1+1=3*L+2 by omega]
      omega

theorem triple_excess_sum (s : ℕ → ℕ) (d L : ℕ) :
    (∑ k ∈ range L, tripleExcess s d k) =
      ∑ j ∈ range (3*L), (gap s j-d) := by
  induction L with
  | zero => simp
  | succ L ih =>
      rw [sum_range_succ,ih,show 3*(L+1)=3*L+2+1 by omega]
      rw [sum_range_succ,sum_range_succ,sum_range_succ]
      simp only [tripleExcess]
      omega

/-- Explicit finite quantitative refinement, conditional exactly on the
    spectral blank-window budget supplied by the older block theorem's
    written Taylor transport.  The entire-function transport is not assumed
    certified by this algebraic declaration. -/
theorem finite_span_bound {a : ℤ → K} {P B : ℕ → K}
    {s : ℕ → ℕ} {m d p L : ℕ}
    (hs : SupportEnumeration a s) (hr : CoefficientRecurrence a P B m d p)
    (hp : 0<p) (hBp : B p ≠ 0) (hM : max m p ≤ d)
    (hblank : (∑ j ∈ range (3*L), (gap s j-d)) ≤ m) :
    s (3*L) ≤ s 0+L*(2*d+max m p)+d*(d-max m p)+m := by
  classical
  let M := max m p
  let T := 2*d+M
  let D := d-M
  have hD : M+D=d := by dsimp [M,D]; omega
  have hm : m ≤ d := by omega
  have hcount := badTriple_count (L:=L) hs hr hp hBp
  have hsum : (∑ k ∈ range L,
        (gap s (3*k)+gap s (3*k+1)+gap s (3*k+2))) ≤
      ∑ k ∈ range L, (T + D*(if badTriple s m d p k then 1 else 0) +
        (D+1)*tripleExcess s d k) := by
    apply sum_le_sum
    intro k _
    have ht := triple_tariff (x:=gap s (3*k)) (y:=gap s (3*k+1))
        (z:=gap s (3*k+2)) hM
    by_cases hb : badTriple s m d p k
    · rw [ite_eq_left hb]
      unfold badTriple at hb
      rw [ite_eq_left hb] at ht
      exact ht
    · rw [ite_eq_right hb]
      unfold badTriple at hb
      rw [ite_eq_right hb] at ht
      exact ht
  have hbad : (∑ k ∈ range L, (if badTriple s m d p k then 1 else 0 : ℕ)) =
      (badTriples s m d p L).card := by
    rw [badTriples,card_filter]
  have hrhs :
      (∑ k ∈ range L, (T + D*(if badTriple s m d p k then 1 else 0) +
        (D+1)*tripleExcess s d k)) =
      L*T + D*(badTriples s m d p L).card +
        (D+1)*(∑ k ∈ range L, tripleExcess s d k) := by
    rw [sum_add_distrib,sum_add_distrib,←mul_sum,←mul_sum,hbad,
      sum_const,card_range,nsmul_eq_mul]
    simp
  rw [hrhs] at hsum
  have hE : (∑ k ∈ range L,tripleExcess s d k) ≤ m := by
    rw [triple_excess_sum]
    exact hblank
  have hpay1 := Nat.mul_le_mul_left D hcount
  have hpay2 := Nat.mul_le_mul_left (D+1) hE
  have hcost : D*(d-m)+(D+1)*m=d*D+m := by
    rw [Nat.add_mul,one_mul,← add_assoc,← Nat.mul_add, Nat.sub_add_cancel hm]
    ring
  have hspan := triple_span_sum hs.1.monotone L
  have h0 := hs.1.monotone (show 0≤3*L by omega)
  dsimp [T,D,M] at *
  omega

/-- Every three recovered steps which fit in the displayed finite budget
    are actual support points.  This is the explicit finite-density witness. -/
theorem finite_section_witness {a : ℤ → K} {P B : ℕ → K}
    {s : ℕ → ℕ} {m d p L N : ℕ}
    (hs : SupportEnumeration a s) (hr : CoefficientRecurrence a P B m d p)
    (hp : 0<p) (hBp : B p ≠ 0) (hM : max m p ≤ d)
    (hblank : (∑ j ∈ range (3*L), (gap s j-d)) ≤ m)
    (hN : s 0+L*(2*d+max m p)+d*(d-max m p)+m ≤ N) :
    ∀ i ≤ 3*L, s i ≤ N := by
  intro i hi
  exact (hs.1.monotone hi).trans ((finite_span_bound hs hr hp hBp hM hblank).trans hN)

#print axioms position_rigidity
#print axioms position_unique
#print axioms badTriple_count
#print axioms triple_tariff
#print axioms triple_span_sum
#print axioms triple_excess_sum
#print axioms finite_span_bound
#print axioms finite_section_witness


omit [CharZero K] in
/-- Arithmetic transport of the actual blank-start budget, independently
    of the analytic block-matrix identification in the older proof. -/
theorem gap_budget_of_blank_count {a : ℤ → K} {s : ℕ → ℕ} {d m N : ℕ}
    (hs : SupportEnumeration a s) (hd : 0<d)
    (hcount : ∀ Z : Finset ℕ,
      (∀ t ∈ Z, ∀ j : ℕ, j < d → a ((t+j : ℕ) : ℤ) = 0) → Z.card ≤ m) :
    (∑ i ∈ range N, (gap s i-d)) ≤ m := by
  classical
  let I : ℕ → Finset ℕ := fun i => Icc (s i+1) (s (i+1)-d)
  let Z := (range N).biUnion I
  have hcard (i : ℕ) : (I i).card=gap s i-d := by
    simp only [I,Nat.card_Icc,gap]
    omega
  have hdisj : (↑(range N) : Set ℕ).PairwiseDisjoint I := by
    intro i _ k _ hne
    apply disjoint_left.mpr
    intro t ht hu
    simp only [I,mem_Icc] at ht hu
    rcases lt_or_gt_of_ne hne with hik|hki
    · have h := hs.1.monotone (show i+1 ≤ k by omega)
      omega
    · have h := hs.1.monotone (show k+1 ≤ i by omega)
      omega
  have hzcard : Z.card=∑ i ∈ range N,(gap s i-d) := by
    dsimp [Z]
    rw [card_biUnion hdisj]
    exact sum_congr rfl (fun i _ => hcard i)
  rw [←hzcard]
  apply hcount
  intro t ht j hj
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp ht
  simp only [I,mem_Icc] at hi
  by_contra h
  obtain ⟨k,hk⟩ := (hs.2 _).mp h
  have hlo : i < k := by
    by_contra! hh
    have := hs.1.monotone hh
    omega
  have hhi : k < i+1 := by
    by_contra! hh
    have := hs.1.monotone hh
    omega
  omega

/-- Exact finite section as a direct consumer of the older blank-start
    theorem's stated conclusion, rather than its sum-of-gaps paraphrase. -/
theorem finite_span_of_blank_count {a : ℤ → K} {P B : ℕ → K}
    {s : ℕ → ℕ} {m d p L : ℕ}
    (hs : SupportEnumeration a s) (hr : CoefficientRecurrence a P B m d p)
    (hp : 0<p) (hBp : B p≠0) (hM : max m p≤d)
    (hcount : ∀ Z : Finset ℕ,
      (∀ t ∈ Z, ∀ j : ℕ, j < d → a ((t+j : ℕ) : ℤ) = 0) → Z.card ≤ m) :
    s (3*L) ≤ s 0+L*(2*d+max m p)+d*(d-max m p)+m :=
  finite_span_bound hs hr hp hBp hM
    (gap_budget_of_blank_count hs (by omega) hcount)

#print axioms gap_budget_of_blank_count
#print axioms finite_span_of_blank_count

end Erdos517.BilateralPosition
