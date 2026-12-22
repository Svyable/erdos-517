module
public import Mathlib

/-! # Fabry series with cancellations
The main input has the quantifiers of Formal Conjectures 517.
No analytic descent is assumed silently. -/

@[expose] public section
open Filter Set
namespace FabryTransfer

def Gaps (n : ℕ → ℕ) : Prop :=
  StrictMono n ∧ Tendsto (fun k => (n k : ℝ) / k) atTop atTop

def Main517 : Prop :=
  ∀ {f : ℂ → ℂ} {n : ℕ → ℕ}, Gaps n →
    ∀ {a : ℕ → ℂ}, (∀ k, a k ≠ 0) →
    (∀ z, HasSum (fun k => a k * z ^ n k) (f z)) →
    ∀ w : ℂ, {x : ℂ | f x = w}.Infinite

theorem subsequence {n m : ℕ → ℕ} (hn : Gaps n) (hm : StrictMono m) :
    Gaps (n ∘ m) := by
  refine ⟨hn.1.comp hm, tendsto_atTop_mono (f := fun k => (n k : ℝ) / k) ?_ hn.2⟩
  intro k
  exact div_le_div_of_nonneg_right (by exact_mod_cast hn.1.monotone (hm.id_le k))
    (Nat.cast_nonneg k)

theorem masked (H : Main517) {f : ℂ → ℂ} {n : ℕ → ℕ} (hn : Gaps n)
    {a : ℕ → ℂ} (ha : {k | a k ≠ 0}.Infinite)
    (hf : ∀ z, HasSum (fun k => a k * z ^ n k) (f z)) (w : ℂ) :
    {x : ℂ | f x = w}.Infinite := by
  classical
  let p := fun k => a k ≠ 0
  have hi : (Set.ofPred p).Infinite := ha
  have hm := Nat.nth_strictMono hi
  refine H (subsequence hn hm) (a := a ∘ Nat.nth p) (Nat.nth_mem_of_infinite hi) ?_ w
  intro z
  have hz : ∀ k ∉ Set.range (Nat.nth p), a k * z ^ n k = 0 := by
    rw [Nat.range_nth_of_infinite hi]
    intro k hk
    have h : ¬ a k ≠ 0 := hk
    rw [not_not.mp h, zero_mul]
  exact (hm.injective.hasSum_iff hz).mpr (hf z)

/-- A difference of dilates may cancel infinitely many coefficients. -/
theorem dilation (H : Main517) {f : ℂ → ℂ} {n : ℕ → ℕ} (hn : Gaps n)
    {a : ℕ → ℂ} (ha : ∀ k, a k ≠ 0)
    (hf : ∀ z, HasSum (fun k => a k * z ^ n k) (f z))
    (q c : ℂ) (hs : {k | q ^ n k ≠ c}.Infinite) (w : ℂ) :
    {x : ℂ | f (q * x) - c * f x = w}.Infinite := by
  refine masked H (f := fun x => f (q * x) - c * f x) hn
    (a := fun k => a k * (q ^ n k - c)) ?_ ?_ (w := w)
  · exact hs.mono fun k hk => mul_ne_zero (ha k) (sub_ne_zero.mpr hk)
  intro z
  have h := (hf (q * z)).sub ((hf z).mul_left c)
  convert h using 1
  funext k
  rw [mul_pow]
  ring

/-- At a large right gap the leading shift of a banded operator survives.
The second premise on b is exactly the local triangular identity needed at a gap. -/
theorem survives {n : ℕ → ℕ} (hn : StrictMono n) (D : ℕ)
    (hg : ∃ᶠ k in atTop, D < n (k + 1) - n k)
    {a b t : ℕ → ℂ} (ha : ∀ k, a k ≠ 0)
    (ht : ∀ᶠ k in atTop, t (n k) ≠ 0)
    (hb : ∀ k, D < n (k + 1) - n k → b (n k + D) = a k * t (n k)) :
    {j | b j ≠ 0}.Infinite := by
  intro hfin
  obtain ⟨B, hB⟩ := hfin.bddAbove
  obtain ⟨k, hgap, hne, hbig⟩ :=
    (hg.and_eventually (ht.and (eventually_gt_atTop B))).exists
  have hmem : n k + D ∈ {j | b j ≠ 0} := by
    change b (n k + D) ≠ 0
    rw [hb k hgap]
    exact mul_ne_zero (ha k) hne
  exact (not_lt_of_ge (hB hmem)) (hbig.trans_le ((hn.id_le k).trans (Nat.le_add_right _ _)))

end FabryTransfer
#print axioms FabryTransfer.survives
#print axioms FabryTransfer.dilation

