import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Data.Finset.Interval

/-!
# Single-use transport for interval-supported repairs

A repair request is a window, and its available repairs are the actual supported
indices in that closed window. Multiple requests may have identical windows.
Hall's arbitrary-family tests reduce exactly to containment tests on intervals.
This is a finite capacity theorem, not the analytic supply theorem in Erdős #517.
-/

namespace RepairTransport517

open Finset

variable {ι : Type*} [Fintype ι]

/-- The actual supported repair indices in one window. -/
def available (S : Finset ℕ) (lo hi : ι → ℕ) (i : ι) : Finset ℕ :=
  S ∩ Icc (lo i) (hi i)

/-- Requests whose entire eligible support is contained in the tested interval. -/
def contained (S : Finset ℕ) (lo hi : ι → ℕ) (a b : ℕ) : Finset ι :=
  univ.filter (fun i => available S lo hi i ⊆ S ∩ Icc a b)

/-- Interval cuts imply all of Hall's cuts. A missing supported index splits any
nonconvex obstruction into two strictly smaller candidate obstructions. -/
theorem hall_of_interval_cuts (S : Finset ℕ) (lo hi : ι → ℕ)
    (hn : ∀ i, (available S lo hi i).Nonempty)
    (hcuts : ∀ a b, (contained S lo hi a b).card ≤ (S ∩ Icc a b).card) :
    ∀ J : Finset ι, J.card ≤ (J.biUnion (available S lo hi)).card := by
  classical
  intro J
  induction J using Finset.strongInductionOn with
  | _ J ih =>
    by_cases hJ : J.Nonempty
    · let U := J.biUnion (available S lo hi)
      change J.card ≤ U.card
      have hU : U.Nonempty := by
        obtain ⟨i, hiJ⟩ := hJ
        obtain ⟨x, hx⟩ := hn i
        exact ⟨x, mem_biUnion.mpr ⟨i, hiJ, hx⟩⟩
      let a := U.min' hU
      let b := U.max' hU
      have ha : a ∈ U := min'_mem _ _
      have hb : b ∈ U := max'_mem _ _
      have incl : ∀ {x}, x ∈ U → x ∈ S ∩ Icc a b := by
        intro x hx
        obtain ⟨i, _, hxi⟩ := mem_biUnion.mp hx
        exact mem_inter.mpr ⟨(mem_inter.mp hxi).1,
          mem_Icc.mpr ⟨min'_le _ _ hx, le_max' _ _ hx⟩⟩
      by_cases hfull : S ∩ Icc a b ⊆ U
      · have hJcut : J ⊆ contained S lo hi a b := by
          intro i hiJ
          exact mem_filter.mpr ⟨mem_univ _, fun x hx =>
            incl (mem_biUnion.mpr ⟨i, hiJ, hx⟩)⟩
        exact (card_le_card hJcut).trans ((hcuts a b).trans (card_le_card hfull))
      · obtain ⟨m, hm, hmU⟩ := Finset.not_subset.mp hfull
        obtain ⟨hmS, hmI⟩ := mem_inter.mp hm
        obtain ⟨ham, hmb⟩ := mem_Icc.mp hmI
        have cut (i) (hiJ : i ∈ J) : hi i < m ∨ m < lo i := by
          by_contra! h
          exact hmU (mem_biUnion.mpr ⟨i, hiJ, mem_inter.mpr
            ⟨hmS, mem_Icc.mpr ⟨h.2, h.1⟩⟩⟩)
        let L := J.filter (fun i => hi i < m)
        let R := J.filter (fun i => ¬ hi i < m)
        have splitJ : L.card + R.card = J.card := card_filter_add_card_filter_not _
        have ls : L ⊂ J := by
          apply Finset.ssubset_iff_subset_ne.mpr
          refine ⟨filter_subset _ _, ?_⟩
          intro he
          obtain ⟨i, hiJ, hbi⟩ := mem_biUnion.mp hb
          have hil : hi i < m := (mem_filter.mp (he ▸ hiJ : i ∈ L)).2
          have hib := (mem_Icc.mp (mem_inter.mp hbi).2).2
          omega
        have rs : R ⊂ J := by
          apply Finset.ssubset_iff_subset_ne.mpr
          refine ⟨filter_subset _ _, ?_⟩
          intro he
          obtain ⟨i, hiJ, hai⟩ := mem_biUnion.mp ha
          have hir : ¬ hi i < m := (mem_filter.mp (he ▸ hiJ : i ∈ R)).2
          have hmi : m < lo i := (cut i hiJ).resolve_left hir
          have hia := (mem_Icc.mp (mem_inter.mp hai).2).1
          omega
        have dis : Disjoint (L.biUnion (available S lo hi)) (R.biUnion (available S lo hi)) := by
          apply disjoint_left.mpr
          intro x hxL hxR
          obtain ⟨i, hiL, hxi⟩ := mem_biUnion.mp hxL
          obtain ⟨j, hjR, hxj⟩ := mem_biUnion.mp hxR
          have hini : hi i < m := (mem_filter.mp hiL).2
          have hjn : j ∈ J := (mem_filter.mp hjR).1
          have hjm : m < lo j := (cut j hjn).resolve_left (mem_filter.mp hjR).2
          have hxi' := (mem_Icc.mp (mem_inter.mp hxi).2).2
          have hxj' := (mem_Icc.mp (mem_inter.mp hxj).2).1
          omega
        have hsub : L.biUnion (available S lo hi) ∪ R.biUnion (available S lo hi) ⊆ U := by
          intro x hx
          rcases mem_union.mp hx with hx | hx
          · obtain ⟨i, hiL, hxi⟩ := mem_biUnion.mp hx
            exact mem_biUnion.mpr ⟨i, (mem_filter.mp hiL).1, hxi⟩
          · obtain ⟨i, hiR, hxi⟩ := mem_biUnion.mp hx
            exact mem_biUnion.mpr ⟨i, (mem_filter.mp hiR).1, hxi⟩
        calc
          J.card = L.card + R.card := splitJ.symm
          _ ≤ (L.biUnion (available S lo hi)).card + (R.biUnion (available S lo hi)).card :=
            Nat.add_le_add (ih _ ls) (ih _ rs)
          _ = _ := (card_union_of_disjoint dis).symm
          _ ≤ U.card := card_le_card hsub
    · simp [Finset.not_nonempty_iff_eq_empty.mp hJ]

/-- Exact finite single-use repair criterion. No demand can reuse an index. -/
theorem disjoint_repairs_iff_interval_cuts (S : Finset ℕ) (lo hi : ι → ℕ) :
    (∃ f : ι → ℕ, Function.Injective f ∧ ∀ i, f i ∈ available S lo hi i) ↔
      (∀ i, (available S lo hi i).Nonempty) ∧
        (∀ a b, (contained S lo hi a b).card ≤ (S ∩ Icc a b).card) := by
  classical
  constructor
  · rintro ⟨f, hinj, hf⟩
    refine ⟨fun i => ⟨f i, hf i⟩, fun a b => ?_⟩
    have hU : (contained S lo hi a b).image f ⊆ S ∩ Icc a b := by
      intro x hx
      obtain ⟨i, hiC, rfl⟩ := mem_image.mp hx
      exact (mem_filter.mp hiC).2 (hf i)
    rw [← card_image_of_injective _ hinj]
    exact card_le_card hU
  · rintro ⟨hn, hcuts⟩
    exact (all_card_le_biUnion_card_iff_exists_injective (available S lo hi)).mp
      (hall_of_interval_cuts S lo hi hn hcuts)

#print axioms hall_of_interval_cuts
#print axioms disjoint_repairs_iff_interval_cuts

end RepairTransport517
