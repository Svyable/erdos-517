module

public import Erdos517.Identity
public import Erdos517.Factor
public import Erdos517.Order
public import Erdos517.Defs
public import Erdos517.Fejer
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Pólya's theorem: the finite-order case of Erdős 517

Let `f(z) = ∑ₖ aₖ z^{nₖ}` be entire with every `aₖ ≠ 0` and `n` strictly increasing.
If `f` has finite order and the gaps `n_{k+1} - n_k` are unbounded, then `f` takes every value
infinitely often. This is Pólya's 1929 theorem; it covers every Fabry-gap series of finite order,
so any counterexample to Erdős 517 must have infinite order.

Finite order is stated with a natural exponent, `‖f z‖ ≤ C exp (‖z‖^ρ)`; this is equivalent to the
usual definition because `‖z‖^σ ≤ 1 + ‖z‖^⌈σ⌉`.

Reference: G. Pólya, *Untersuchungen über Lücken und Singularitäten von Potenzreihen*,
Math. Z. 29 (1929), 549–640.
-/

@[expose] public section

open Polynomial Filter Set

namespace Erdos517.Polya

/-- An entire function of finite order with at least one nonzero value, whose `w`-points are
finite, is `w + P exp Q` with polynomials `P ≠ 0` and `Q`. -/
theorem exists_poly_exp_poly {f : ℂ → ℂ} (hf : Differentiable ℂ f) {ρ : ℕ} {C : ℝ}
    (hord : ∀ z, ‖f z‖ ≤ C * Real.exp (‖z‖ ^ ρ)) {w : ℂ} (hne : ∃ z, f z ≠ w)
    (hfin : {x | f x = w}.Finite) :
    ∃ P Q : ℂ[X], P ≠ 0 ∧ ∀ z, f z = w + P.eval z * Complex.exp (Q.eval z) := by
  set g : ℂ → ℂ := fun z => f z - w
  have hg : Differentiable ℂ g := hf.sub_const w
  have hgne : ∃ z, g z ≠ 0 := by
    obtain ⟨z, hz⟩ := hne; exact ⟨z, sub_ne_zero.mpr hz⟩
  have hgfin : {z | g z = 0}.Finite := by
    simpa [g, sub_eq_zero] using hfin
  obtain ⟨P, q, hq, ⟨R, hR⟩, hgq⟩ := exists_poly_mul_exp hg hgne hgfin
  have hP : P ≠ 0 := by
    rintro rfl
    obtain ⟨z, hz⟩ := hgne
    exact hz (by simp [hgq z])
  -- `Re q ≤ K + ‖z‖^ρ`.
  set A := |C| + ‖w‖ + 1
  have hApos : 0 < A := by positivity
  obtain ⟨C', hC'⟩ := (isCompact_closedBall (0 : ℂ) R).exists_bound_of_continuousOn
    hq.continuous.continuousOn
  have hre : ∀ z, (q z).re ≤ max (Real.log A) C' + ‖z‖ ^ ρ := by
    intro z
    by_cases hz : R ≤ ‖z‖
    · have h1 := hR z hz
      have hexp : Real.exp (q z).re ≤ A * Real.exp (‖z‖ ^ ρ) := by
        rw [← Complex.norm_exp]
        have hgz : ‖g z‖ = ‖P.eval z‖ * ‖Complex.exp (q z)‖ := by rw [hgq z, norm_mul]
        have hge1 : 1 ≤ Real.exp (‖z‖ ^ ρ) := Real.one_le_exp (by positivity)
        calc ‖Complex.exp (q z)‖ ≤ ‖P.eval z‖ * ‖Complex.exp (q z)‖ :=
              le_mul_of_one_le_left (norm_nonneg _) h1
          _ = ‖g z‖ := hgz.symm
          _ ≤ ‖f z‖ + ‖w‖ := norm_sub_le _ _
          _ ≤ C * Real.exp (‖z‖ ^ ρ) + ‖w‖ * Real.exp (‖z‖ ^ ρ) := by
              have := hord z
              nlinarith [norm_nonneg w]
          _ ≤ A * Real.exp (‖z‖ ^ ρ) := by
              have hC : C ≤ |C| := le_abs_self C
              nlinarith [Real.exp_pos (‖z‖ ^ ρ)]
      have := Real.log_le_log (Real.exp_pos _) hexp
      rw [Real.log_exp, Real.log_mul hApos.ne' (Real.exp_pos _).ne', Real.log_exp] at this
      linarith [le_max_left (Real.log A) C']
    · push_neg at hz
      have hmem : z ∈ Metric.closedBall (0 : ℂ) R := by
        rw [mem_closedBall_zero_iff]; exact hz.le
      have := hC' z hmem
      have hre : (q z).re ≤ ‖q z‖ := Complex.re_le_norm _
      have : 0 ≤ ‖z‖ ^ ρ := by positivity
      linarith [le_max_right (Real.log A) C']
  obtain ⟨Q, hQ⟩ := exists_poly_of_re_le hq hre
  refine ⟨P, Q, hP, fun z => ?_⟩
  have := hgq z
  rw [hQ] at this
  simp only [g] at this
  linear_combination this

/-- **Pólya (1929).** A lacunary entire series of finite order with unbounded gaps takes every
value infinitely often. -/
theorem infinite_preimage {f : ℂ → ℂ} {n : ℕ → ℕ} (hn : StrictMono n)
    (hgap : ∀ D : ℕ, ∃ᶠ k in atTop, D < n (k + 1) - n k)
    {a : ℕ → ℂ} (ha : ∀ k, a k ≠ 0) (hf : ∀ z, HasSum (fun k => a k * z ^ n k) (f z))
    (hord : ∃ (ρ : ℕ) (C : ℝ), ∀ z, ‖f z‖ ≤ C * Real.exp (‖z‖ ^ ρ)) (w : ℂ) :
    {x : ℂ | f x = w}.Infinite := by
  intro hfin
  obtain ⟨ρ, C, hC⟩ := hord
  have hdiff : Differentiable ℂ f := differentiable_of_hasSum (hasSum_extend hn.injective hf)
  obtain ⟨hcoef, hgapc⟩ := taylorCoeff_of_lacunary hn.injective hf
  -- `f` is not constant: its coefficient at `n 1 ≥ 1` is `a 1 ≠ 0`.
  have hne : ∃ z, f z ≠ w := by
    by_contra! hconst
    have hfw : f = fun _ => w := funext hconst
    have h1 : 0 < n 1 := lt_of_le_of_lt (Nat.zero_le _) (hn zero_lt_one)
    have := hcoef 1
    rw [hfw, taylorCoeff, iteratedDeriv_const, if_neg h1.ne', mul_zero] at this
    exact ha 1 this.symm
  obtain ⟨P, Q, hP, hPQ⟩ := exists_poly_exp_poly hdiff hC hne hfin
  obtain ⟨D, T, hDT⟩ := eq_zero_of_window P Q hP w _ (coeffIdentity_of_eq P Q w hPQ)
  obtain ⟨k, hk, hkT⟩ := ((hgap D).and_eventually (eventually_ge_atTop T)).exists
  have hTk : T ≤ n (k + 1) := le_trans hkT (le_trans (hn.id_le k) (hn.monotone (Nat.le_succ k)))
  have := hDT (n (k + 1)) hTk fun j hj1 hj2 => by
    apply hgapc
    rintro ⟨i, rfl⟩
    have hik : n k < n i := by omega
    have hik' : n i < n (k + 1) := hj2
    rw [hn.lt_iff_lt] at hik hik'
    omega
  rw [hcoef] at this
  exact ha _ this

/-- Fabry gaps (`n k / k → ∞`) have unbounded differences. -/
theorem gaps_unbounded_of_hasFabryGaps {n : ℕ → ℕ} (hn : StrictMono n)
    (hfab : Tendsto (fun k => (n k : ℝ) / k) atTop atTop) (D : ℕ) :
    ∃ᶠ k in atTop, D < n (k + 1) - n k := by
  rw [Filter.frequently_atTop]
  intro K
  by_contra! hsmall
  -- For `k ≥ K`, `n k ≤ n K + D (k - K)`, so `n k / k ≤ n K + D` for `k ≥ max K 1`.
  have hlin : ∀ j, n (K + j) ≤ n K + D * j := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have := hsmall (K + j) (Nat.le_add_right K j)
      rw [← add_assoc]
      have hm : n (K + j) ≤ n (K + j + 1) := hn.monotone (Nat.le_succ _)
      rw [Nat.mul_succ]
      omega
  have hev := hfab.eventually_gt_atTop ((n K : ℝ) + D)
  obtain ⟨k, hk⟩ := (hev.and (eventually_ge_atTop (K + 1))).exists
  obtain ⟨hk1, hk2⟩ := hk
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hle : (n k : ℝ) ≤ (n K + D) * k := by
    have := hlin (k - K)
    rw [Nat.add_sub_cancel' (by omega)] at this
    have h' : (n k : ℝ) ≤ n K + D * (k - K : ℕ) := by exact_mod_cast this
    have h'' : ((k - K : ℕ) : ℝ) ≤ k := by exact_mod_cast Nat.sub_le k K
    have h1 : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
    have hnK : (0 : ℝ) ≤ n K := Nat.cast_nonneg _
    have hD : (0 : ℝ) ≤ D := Nat.cast_nonneg _
    nlinarith
  rw [lt_div_iff₀ hk0] at hk1
  linarith

end Erdos517.Polya

namespace Erdos517

/-- **Erdős 517, finite-order case (Pólya 1929).** If `f(z) = ∑ aₖ z^{nₖ}` is entire with every
`aₖ ≠ 0`, `n` has Fabry gaps and `f` has finite order, then `f` takes every value infinitely
often. Finite order is stated as `‖f z‖ ≤ C exp (‖z‖ ^ ρ)` for some natural `ρ`, which holds for
every entire function of finite order (take `ρ` above the order). -/
theorem erdos_517.variants.finite_order {f : ℂ → ℂ} {n : ℕ → ℕ} (hn : HasFabryGaps n)
    {a : ℕ → ℂ} (ha : ∀ k, a k ≠ 0) (hf : ∀ z, HasSum (fun k => a k * z ^ n k) (f z))
    (hord : ∃ (ρ : ℕ) (C : ℝ), ∀ z, ‖f z‖ ≤ C * Real.exp (‖z‖ ^ ρ)) (z : ℂ) :
    {x : ℂ | f x = z}.Infinite :=
  Polya.infinite_preimage hn.1 (Polya.gaps_unbounded_of_hasFabryGaps hn.1 hn.2) ha hf hord z

/-- **Erdős 517, Fejér + finite-order case (reduction).** If `f(z) = ∑ aₖ z^{nₖ}` is entire
with every `aₖ ≠ 0`, `n` has Fejér gaps (`∑ 1 / nₖ < ∞`) and `f` has finite order, then `f`
takes every value infinitely often. This is a reduction: Fejér gaps force unbounded
differences (one elementary lemma, `Erdos517.Polya.gaps_unbounded_of_hasFejerGaps`), and
the finite-order case is Pólya 1929. The full Fejér variant (no growth hypothesis) is
Biernacki 1928 and is now proved unconditionally as `erdos_517.variants.fejer`
(`Erdos517/Biernacki.lean`). -/
theorem erdos_517.variants.fejer_of_finite_order {f : ℂ → ℂ} {n : ℕ → ℕ} (hn : HasFejerGaps n)
    {a : ℕ → ℂ} (ha : ∀ k, a k ≠ 0) (hf : ∀ z, HasSum (fun k => a k * z ^ n k) (f z))
    (hord : ∃ (ρ : ℕ) (C : ℝ), ∀ z, ‖f z‖ ≤ C * Real.exp (‖z‖ ^ ρ)) (z : ℂ) :
    {x : ℂ | f x = z}.Infinite :=
  Polya.infinite_preimage hn.1 (Polya.gaps_unbounded_of_hasFejerGaps hn.1 hn.2) ha hf hord z

end Erdos517
