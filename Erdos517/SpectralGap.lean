module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.Algebra.Polynomial.Roots

@[expose] public section

open Matrix Polynomial

namespace Erdos517.SpectralGap

variable {K : Type*} [Field K] [CharZero K] {d m : ℕ}

/-- The constant matrix whose characteristic roots can support a blank block.
S is a left inverse to the leading convolution block. -/
noncomputable def obstruction (S : Matrix (Fin d) (Fin d) K)
    (U : Matrix (Fin d) (Fin m) K) (V : Matrix (Fin m) (Fin d) K)
    (W : Matrix (Fin m) (Fin m) K) : Matrix (Fin m) (Fin m) K :=
  V * S * U - W

omit [CharZero K] in
theorem block_kernel_forces_root
    (T S : Matrix (Fin d) (Fin d) K) (U : Matrix (Fin d) (Fin m) K)
    (V : Matrix (Fin m) (Fin d) K) (W : Matrix (Fin m) (Fin m) K)
    (hST : S * T = 1) (n : K) (x : Fin d → K) (y : Fin m → K)
    (hnz : x ≠ 0 ∨ y ≠ 0)
    (h₁ : T *ᵥ x + U *ᵥ y = 0)
    (h₂ : V *ᵥ x + (Matrix.scalar _ n + W) *ᵥ y = 0) :
    (obstruction S U V W).charpoly.IsRoot n := by
  have hx : x + (S * U) *ᵥ y = 0 := by
    simpa only [mulVec_add, mulVec_mulVec, hST, one_mulVec, mulVec_zero] using
      congrArg (S *ᵥ ·) h₁
  have hy : y ≠ 0 := by
    intro he
    rw [he, mulVec_zero, add_zero] at hx
    exact hnz.elim (fun h => h hx) (fun h => h he)
  have hx' : x = -((S * U) *ᵥ y) := eq_neg_of_add_eq_zero_left hx
  rw [Polynomial.IsRoot.def, Matrix.eval_charpoly]
  apply Matrix.exists_mulVec_eq_zero_iff.mp
  refine ⟨y, hy, ?_⟩
  simp only [hx', mulVec_neg, mulVec_mulVec, add_mulVec] at h₂
  unfold obstruction
  rw [sub_mulVec, sub_mulVec, Matrix.mul_assoc V S U]
  simpa only [sub_eq_add_neg, neg_add_rev, neg_neg, add_assoc, add_comm, add_left_comm] using h₂

theorem bounded_natural_roots
    (M : Matrix (Fin m) (Fin m) K) (B : Finset ℕ)
    (h : ∀ n ∈ B, M.charpoly.IsRoot (n : K)) : B.card ≤ m := by
  classical
  let emb : ℕ ↪ K := ⟨Nat.cast, Nat.cast_injective⟩
  have hB : (B.map emb).val ⊆ M.charpoly.roots := by
    intro t ht
    obtain ⟨n, hn, rfl⟩ := Finset.mem_map.mp (Finset.mem_def.mpr ht)
    exact (Polynomial.mem_roots M.charpoly_monic.ne_zero).mpr (h n hn)
  simpa only [Finset.card_map, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin] using
    (Polynomial.card_le_degree_of_subset_roots hB)

theorem finite_natural_obstructions (M : Matrix (Fin m) (Fin m) K) :
    {n : ℕ | M.charpoly.IsRoot (n : K)}.Finite := by
  classical
  have hcast : Function.Injective (Nat.cast : ℕ → K) := Nat.cast_injective
  exact (M.charpoly.roots.toFinset.finite_toSet.preimage hcast.injOn).subset
    (fun n h => Multiset.mem_toFinset.mpr
      ((Polynomial.mem_roots M.charpoly_monic.ne_zero).mpr h))

omit [CharZero K] in
/-- The input window is nonzero: an order d backward recurrence with
nonzero last coefficient cannot have a blank block of length d. -/
theorem recurrence_window_nonzero (d : ℕ) (a : ℤ → K) (q : Fin (d + 1) → K)
    (ha : a 0 ≠ 0) (hq : q (Fin.last d) ≠ 0)
    (hrec : ∀ k : ℤ, (k : K) * a k =
      ∑ j : Fin (d+1), q j * a (k - (j.val : ℤ) - 1))
    (s : ℕ) : ∃ i : Fin (d+1), a ((s : ℤ) + i.val) ≠ 0 := by
  classical
  have impossible : ∀ s : ℕ, (∀ i : Fin (d+1), a ((s : ℤ) + i.val) = 0) → False := by
    intro s
    induction s with
    | zero =>
      intro h
      exact ha (by simpa using h 0)
    | succ s ih =>
      intro h
      apply ih
      intro i
      by_cases hz : i.val = 0
      · have hh := hrec ((s : ℤ) + d + 1)
        have hlast := h (Fin.last d)
        have ht : a ((s : ℤ) + d + 1) = 0 := by
          rw [show (s : ℤ) + d + 1 = ((s+1 : ℕ) : ℤ) + (Fin.last d).val by
            simp; omega]
          exact hlast
        rw [ht, mul_zero, Finset.sum_eq_single (Fin.last d)] at hh
        · have hkill : q (Fin.last d) * a (s : ℤ) = 0 := by
            have he : (s : ℤ) + d + 1 - ((Fin.last d).val : ℤ) - 1 = s := by simp; omega
            rw [he] at hh
            exact hh.symm
          simpa only [hz, Nat.cast_zero, add_zero] using (mul_eq_zero.mp hkill).resolve_left hq
        · intro j hj hjne
          have hjlt : j.val < d := by
            have hv := j.isLt
            have hn : j.val ≠ d := fun he => hjne (Fin.ext he)
            omega
          let k : Fin (d+1) := ⟨d - j.val - 1, by omega⟩
          rw [show (s : ℤ) + d + 1 - (j.val : ℤ) - 1 = ((s+1 : ℕ) : ℤ) + k.val by
            dsimp [k]; omega, h k, mul_zero]
        · simp
      · let j : Fin (d+1) := ⟨i.val - 1, by have := i.isLt; omega⟩
        rw [show (s : ℤ) + i.val = ((s+1 : ℕ) : ℤ) + j.val by dsimp [j]; omega]
        exact h j
  by_contra h
  push Not at h
  exact impossible s h

/-- Every finite list of distinct nonnegative parameters admitting a nonzero
solution of the two block equations has size at most the trailing dimension. -/
theorem upper_triangular_block_bound
    (T : Matrix (Fin d) (Fin d) K) (U : Matrix (Fin d) (Fin m) K)
    (V : Matrix (Fin m) (Fin d) K) (W : Matrix (Fin m) (Fin m) K)
    (hT : T.IsUpperTriangular) (hdiag : ∀ i, T i i ≠ 0)
    (B : Finset ℕ)
    (h : ∀ n ∈ B, ∃ (x : Fin d → K) (y : Fin m → K),
      (x ≠ 0 ∨ y ≠ 0) ∧ T *ᵥ x + U *ᵥ y = 0 ∧
      V *ᵥ x + (Matrix.scalar _ (n : K) + W) *ᵥ y = 0) :
    B.card ≤ m := by
  classical
  have hdet : IsUnit T.det := by
    apply isUnit_iff_ne_zero.mpr
    simpa [Matrix.det_of_isUpperTriangular hT, Finset.prod_ne_zero_iff] using hdiag
  apply bounded_natural_roots (obstruction T⁻¹ U V W)
  intro n hn
  obtain ⟨x,y,hnz,h₁,h₂⟩ := h n hn
  exact block_kernel_forces_root T T⁻¹ U V W (Matrix.nonsing_inv_mul T hdet)
    n x y hnz h₁ h₂

#print axioms upper_triangular_block_bound
#print axioms recurrence_window_nonzero
#print axioms block_kernel_forces_root
#print axioms bounded_natural_roots
#print axioms finite_natural_obstructions

end Erdos517.SpectralGap
