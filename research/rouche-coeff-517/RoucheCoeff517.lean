/-
Erdős #517 — Rouché coefficient control on the barrier support
`b j = ⌈j * log (j+2)⌉₊` (research, obstruction + criterion).

Status: this file does NOT prove the unrestricted (Fabry) statement.
The main statement remains unproved.  It proves, in Lean:

  1. **Dominant-monomial Rouché criterion** (`dominant_monomial_countRoots`):
     if one coefficient of a polynomial strictly dominates the sum of all
     others on a circle, the polynomial has exactly that monomial's
     exponent many roots in the disc.  This is the exact coefficient
     control that would flip a root-count argument.

  2. **Decay-only coefficient control is killed on the barrier**
     (`not_rouche_tail_domination_eventually`): there is an entire
     function `entireFun` supported exactly on the barrier sequence
     (all coefficients nonzero, super-geometric coefficient decay
     `‖coeff j‖ ≤ exp (-(R * b j))` eventually for every `R`), such that
     for every fixed `c > 1` — in particular every exponent
     `c = m / (m - D)` arising in the Biernacki root-escape assembly —
     Rouché tail domination at the polylog radius
     `exp (c * log log (N + 16)) = (log (N + 16)) ^ c` fails for all
     large `N`: at the positive point of that circle the tail is
     strictly larger than the whole Taylor section.  Hence tail
     domination cannot follow from entireness + Fabry support +
     coefficient decay alone; it must use the finite-fiber hypothesis
     (`F = P * exp g`) to force *relative* coefficient control
     (successive-coefficient ratios), which is the residual gap.

The barrier sequence is the same `⌈j * log (j+2)⌉₊` as in
`research/barrier-517/Barrier517.lean` (Fabry, not Fejér, merged #29);
the support-only root-count kill is `research/root-count-517/` (#30).
-/
import Erdos517.Rouche
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

open Filter Topology Polynomial

namespace RoucheCoeff517

/-! ## 1. The dominant-monomial Rouché criterion -/

/-- Root count of a monomial `C a * X ^ m` in any disc of positive radius
is exactly `m` (all roots at `0`). -/
private theorem nsmul_singleton_multiset' (n : ℕ) (a : ℂ) :
    n • ({a} : Multiset ℂ) = Multiset.replicate n a := by
  induction n with
  | zero => simp
  | succ n ih => rw [succ_nsmul, ih, Multiset.replicate_succ, add_comm,
      Multiset.singleton_add]

theorem countRootsInBall_monomial {a : ℂ} (ha : a ≠ 0) (m : ℕ)
    {r : ℝ} (hr : 0 < r) :
    (C a * X ^ m).countRootsInBall r = m := by
  unfold Polynomial.countRootsInBall
  rw [roots_C_mul_X_pow ha, nsmul_singleton_multiset',
    Multiset.filter_eq_self.mpr (by
      intro x hx
      rw [Multiset.mem_replicate] at hx
      obtain ⟨-, rfl⟩ := hx
      simpa using hr),
    Multiset.card_replicate]

/-- **Dominant-monomial Rouché criterion.**  If the `m`-th coefficient of
`p` strictly dominates the sum of all other coefficients on the circle
of radius `r`, then `p` has exactly `m` roots in the disc, counted with
multiplicity.  This is the coefficient control a root-count flip needs:
a single term must beat everything else on some circle. -/
theorem dominant_monomial_countRoots {p : ℂ[X]} {m : ℕ} {r : ℝ} (hr : 0 < r)
    (hm : m ≤ p.natDegree)
    (hdom : ∑ k ∈ (Finset.range (p.natDegree + 1)).erase m,
        ‖p.coeff k‖ * r ^ k < ‖p.coeff m‖ * r ^ m) :
    p.countRootsInBall r = m := by
  have hsum_nonneg : 0 ≤ ∑ k ∈ (Finset.range (p.natDegree + 1)).erase m,
      ‖p.coeff k‖ * r ^ k :=
    Finset.sum_nonneg fun k _ => mul_nonneg (norm_nonneg _) (pow_nonneg hr.le _)
  have hcoeff_pos : 0 < ‖p.coeff m‖ := by
    have h : 0 < ‖p.coeff m‖ * r ^ m := lt_of_le_of_lt hsum_nonneg hdom
    exact (mul_pos_iff_of_pos_right (pow_pos hr m)).mp h
  have hcoeff_ne : p.coeff m ≠ 0 := norm_pos_iff.mp hcoeff_pos
  have hm_mem : m ∈ Finset.range (p.natDegree + 1) :=
    Finset.mem_range.mpr (by omega)
  have hrouche := Erdos517.rouche (f := p) (g := C (p.coeff m) * X ^ m) hr
    (by
      intro z hz
      simp only [eval_mul, eval_C, eval_pow, eval_X]
      apply mul_ne_zero hcoeff_ne
      apply pow_ne_zero
      intro hz0
      rw [hz0] at hz
      simp at hz
      linarith)
    (by
      intro z hz
      have hdiff : p.eval z - (C (p.coeff m) * X ^ m).eval z
          = ∑ k ∈ (Finset.range (p.natDegree + 1)).erase m, p.coeff k * z ^ k := by
        rw [eval_eq_sum_range]
        simp only [eval_mul, eval_C, eval_pow, eval_X]
        rw [← Finset.add_sum_erase _ _ hm_mem]
        ring
      have hg_norm : ‖(C (p.coeff m) * X ^ m).eval z‖ = ‖p.coeff m‖ * r ^ m := by
        simp only [eval_mul, eval_C, eval_pow, eval_X, norm_mul, norm_pow, hz]
      rw [hdiff, hg_norm]
      calc ‖∑ k ∈ (Finset.range (p.natDegree + 1)).erase m, p.coeff k * z ^ k‖
          ≤ ∑ k ∈ (Finset.range (p.natDegree + 1)).erase m,
              ‖p.coeff k * z ^ k‖ := norm_sum_le _ _
        _ = ∑ k ∈ (Finset.range (p.natDegree + 1)).erase m,
              ‖p.coeff k‖ * r ^ k := by
            apply Finset.sum_congr rfl
            intro k _
            rw [norm_mul, norm_pow, hz]
        _ < ‖p.coeff m‖ * r ^ m := hdom)
  rw [hrouche, countRootsInBall_monomial hcoeff_ne m hr]

/-! ## 2. The barrier sequence and the slow decay scale `ψ` -/

/-- The barrier sequence `b j = ⌈j * log (j+2)⌉₊`, as in
`research/barrier-517/Barrier517.lean` (Fabry, not Fejér). -/
noncomputable def barrier (j : ℕ) : ℕ := ⌈(j : ℝ) * Real.log (j + 2)⌉₊

/-- The slow scale `ψ j = log log (j + 16)`: `ψ j → ∞`, at exactly the
`log log` rate of the reciprocal support sum `S(N)` on the barrier. -/
noncomputable def psi (j : ℕ) : ℝ := Real.log (Real.log (j + 16))

private lemma one_lt_log_of_four_le {x : ℝ} (hx : 4 ≤ x) : 1 < Real.log x := by
  have h1 : Real.exp 1 < x := by
    have he : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
    linarith
  calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ < Real.log x := Real.log_lt_log (Real.exp_pos 1) h1

private lemma one_le_log_add_two {j : ℕ} (hj : 1 ≤ j) :
    1 ≤ Real.log (j + 2 : ℝ) := by
  have h3 : (3 : ℝ) ≤ j + 2 := by
    have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
    linarith
  have h1 : Real.exp 1 ≤ (j + 2 : ℝ) := by
    have he : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
    linarith
  calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ ≤ Real.log (j + 2 : ℝ) := Real.log_le_log (Real.exp_pos 1) h1

theorem barrier_ge (j : ℕ) : (j : ℝ) * Real.log (j + 2) ≤ barrier j :=
  Nat.le_ceil _

theorem barrier_lt (j : ℕ) :
    (barrier j : ℝ) < (j : ℝ) * Real.log (j + 2) + 1 := by
  apply Nat.ceil_lt_add_one
  apply mul_nonneg (by positivity)
  apply Real.log_nonneg
  have hj : (0 : ℝ) ≤ j := by positivity
  linarith

/-- `j ≤ b j` for `j ≥ 1`, since `log (j+2) ≥ 1`. -/
theorem le_barrier {j : ℕ} (hj : 1 ≤ j) : j ≤ barrier j := by
  have h : (j : ℝ) ≤ barrier j := by
    calc (j : ℝ) = j * 1 := by ring
      _ ≤ j * Real.log (j + 2) :=
          mul_le_mul_of_nonneg_left (one_le_log_add_two hj) (by positivity)
      _ ≤ barrier j := barrier_ge j
  exact_mod_cast h

/-- Successive barrier gaps are at least `log (j+3) - 1`: the gap grows
like `log j`.  This is what makes one omitted term beat the whole
section at polylog radius in §4. -/
theorem barrier_gap_lower (j : ℕ) :
    Real.log (j + 3 : ℝ) - 1 ≤ (barrier (j + 1) : ℝ) - barrier j := by
  have h1 := barrier_ge (j + 1)
  have h2 := barrier_lt j
  have hlog : Real.log (j + 2 : ℝ) ≤ Real.log (j + 3 : ℝ) := by
    apply Real.log_le_log (by positivity)
    have hj : (0 : ℝ) ≤ j := by positivity
    linarith
  have hj : (0 : ℝ) ≤ j := by positivity
  have h3 : (j : ℝ) * Real.log (j + 2) ≤ j * Real.log (j + 3) :=
    mul_le_mul_of_nonneg_left hlog hj
  push_cast at h1
  have hcast : ((j : ℝ) + 1 + 2) = j + 3 := by ring
  rw [hcast] at h1
  linarith

/-- Barrier gaps are nonnegative (positive from `j ≥ 1` on). -/
theorem barrier_gap_nonneg (j : ℕ) :
    0 ≤ (barrier (j + 1) : ℝ) - barrier j := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · have hb0 : barrier 0 = 0 := by simp [barrier]
    rw [hb0]
    simp
  · have h := barrier_gap_lower j
    have hlog : 1 < Real.log (j + 3 : ℝ) := by
      apply one_lt_log_of_four_le
      have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
      linarith
    linarith

theorem psi_pos (j : ℕ) : 0 < psi j := by
  unfold psi
  apply Real.log_pos
  have h : (1 : ℝ) < Real.log (j + 16 : ℝ) := by
    apply one_lt_log_of_four_le
    have hj : (0 : ℝ) ≤ j := by positivity
    linarith
  exact h

theorem psi_mono : Monotone psi := by
  intro i j hij
  unfold psi
  apply Real.log_le_log (by
    have h : (1 : ℝ) < Real.log (i + 16 : ℝ) := by
      apply one_lt_log_of_four_le
      have hi : (0 : ℝ) ≤ i := by positivity
      linarith
    linarith)
  apply Real.log_le_log (by positivity)
  have hij' : (i : ℝ) ≤ j := by exact_mod_cast hij
  linarith

theorem psi_tendsto_atTop : Tendsto psi atTop atTop := by
  unfold psi
  apply Real.tendsto_log_atTop.comp
  apply Real.tendsto_log_atTop.comp
  exact tendsto_atTop_mono (fun j => by
    have hj : (0 : ℝ) ≤ j := by positivity
    linarith : ∀ j : ℕ, (j : ℝ) ≤ j + 16) tendsto_natCast_atTop_atTop

/-! ## 3. The counterexample coefficients: exact relative decay `ψ` -/

/-- Log-decay exponent, defined by its increments:
`D (j+1) - D j = (b (j+1) - b j) * ψ (j+1)`.  So the relative decay
per unit exponent is exactly `ψ (j+1) ~ log log j` — it tends to
infinity (super-geometric decay, entireness) but at exactly the
`log log` rate that polylog Rouché radii `exp (c * ψ N)`, `c > 1`,
outrun. -/
noncomputable def decayExp : ℕ → ℝ
  | 0 => 0
  | j + 1 => decayExp j + ((barrier (j + 1) : ℝ) - barrier j) * psi (j + 1)

theorem decayExp_succ (j : ℕ) :
    decayExp (j + 1)
      = decayExp j + ((barrier (j + 1) : ℝ) - barrier j) * psi (j + 1) := rfl

/-- Coefficients `coeff j = exp (-D j)`, all nonzero, positive real. -/
noncomputable def coeff (j : ℕ) : ℂ := (Real.exp (-decayExp j) : ℂ)

theorem coeff_ne_zero (j : ℕ) : coeff j ≠ 0 := by
  unfold coeff
  exact_mod_cast (Real.exp_pos _).ne'

theorem norm_coeff (j : ℕ) : ‖coeff j‖ = Real.exp (-decayExp j) := by
  unfold coeff
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]

/-- Lower bound on the decay exponent from any starting index `J ≥ 1`:
past `J`, decay per unit exponent is at least `ψ J`. -/
theorem decayExp_lower {J : ℕ} (_hJ : 1 ≤ J) {j : ℕ} (hJj : J ≤ j) :
    decayExp J + psi J * ((barrier j : ℝ) - barrier J) ≤ decayExp j := by
  induction j, hJj using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [decayExp_succ k]
    have hgap : 0 ≤ (barrier (k + 1) : ℝ) - barrier k := barrier_gap_nonneg k
    have hpsi : psi J ≤ psi (k + 1) := psi_mono (by omega)
    have hstep : psi J * ((barrier (k + 1) : ℝ) - barrier k)
        ≤ ((barrier (k + 1) : ℝ) - barrier k) * psi (k + 1) := by
      rw [mul_comm (psi J)]
      exact mul_le_mul_of_nonneg_left hpsi hgap
    have heq : decayExp J + psi J * ((barrier (k + 1) : ℝ) - barrier J)
        = (decayExp J + psi J * ((barrier k : ℝ) - barrier J))
          + psi J * ((barrier (k + 1) : ℝ) - barrier k) := by ring
    rw [heq]
    linarith

/-! ## 4. Entireness and super-geometric decay -/

/-- The entire function with the counterexample coefficients, supported
on the barrier sequence. -/
noncomputable def entireFun (z : ℂ) : ℂ := ∑' j, coeff j * z ^ barrier j

/-- The `N`-th Taylor section (terms with index `< N`). -/
noncomputable def sectionPoly (N : ℕ) : ℂ[X] :=
  ∑ j ∈ Finset.range N, C (coeff j) * X ^ barrier j

/-- Polylog radius `exp (c * ψ N) = (log (N + 16)) ^ c`. -/
noncomputable def radius (c : ℝ) (N : ℕ) : ℝ := Real.exp (c * psi N)

/-- The `j`-th term at the positive point of the polylog circle, as a
positive real. -/
noncomputable def termReal (c : ℝ) (N j : ℕ) : ℝ :=
  Real.exp (-decayExp j) * (radius c N) ^ barrier j

theorem termReal_nonneg (c : ℝ) (N j : ℕ) : 0 ≤ termReal c N j := by
  unfold termReal radius
  positivity

/-- Term norm bound: past some index, terms at any fixed `z` decay like
`exp (-j)`.  This is where `ψ J > log ‖z‖ + 1` is spent. -/
theorem exists_term_norm_le (z : ℂ) :
    ∃ C J, ∀ j ≥ J, ‖coeff j * z ^ barrier j‖ ≤ C * Real.exp (-(j : ℝ)) := by
  set R := ‖z‖ + 1 with hR
  have hRpos : 0 < R := by positivity
  have hzR : ‖z‖ ≤ R := by rw [hR]; linarith [norm_nonneg z]
  obtain ⟨J₀, hJ₀⟩ := (psi_tendsto_atTop.eventually
    (eventually_gt_atTop (Real.log R + 1))).exists
  set J := max J₀ 1 with hJ
  have hJ1 : 1 ≤ J := le_max_right _ _
  have hpsiJ : Real.log R + 1 < psi J :=
    lt_of_lt_of_le hJ₀ (psi_mono (le_max_left _ _))
  refine ⟨Real.exp (-decayExp J + psi J * barrier J), J, fun j hj => ?_⟩
  have hj1 : 1 ≤ j := le_trans hJ1 hj
  have hD := decayExp_lower hJ1 hj
  have hjb : (j : ℝ) ≤ barrier j := by exact_mod_cast le_barrier hj1
  have hb_nonneg : (0 : ℝ) ≤ barrier j := by positivity
  have hfactor : (barrier j : ℝ) ≤ barrier j * (psi J - Real.log R) := by
    apply le_mul_of_one_le_right hb_nonneg
    linarith
  have hexp_le : -decayExp j + barrier j * Real.log R
      ≤ (-decayExp J + psi J * barrier J) - j := by
    nlinarith [hD, hfactor, hjb]
  calc ‖coeff j * z ^ barrier j‖
      = Real.exp (-decayExp j) * ‖z‖ ^ barrier j := by
        rw [norm_mul, norm_pow, norm_coeff]
    _ ≤ Real.exp (-decayExp j) * R ^ barrier j := by
        apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
        exact pow_le_pow_left₀ (norm_nonneg z) hzR _
    _ = Real.exp (-decayExp j + barrier j * Real.log R) := by
        rw [Real.exp_add]
        congr 1
        rw [Real.exp_nat_mul, Real.exp_log hRpos]
    _ ≤ Real.exp ((-decayExp J + psi J * barrier J) - j) :=
        Real.exp_monotone hexp_le
    _ = Real.exp (-decayExp J + psi J * barrier J) * Real.exp (-(j : ℝ)) := by
        rw [Real.exp_sub, Real.exp_neg, div_eq_mul_inv]

theorem summable_term (z : ℂ) :
    Summable fun j => coeff j * z ^ barrier j := by
  obtain ⟨C, J, hC⟩ := exists_term_norm_le z
  exact Summable.of_norm_bounded_eventually_nat
    (Real.summable_exp_neg_nat.mul_left C)
    (by filter_upwards [eventually_ge_atTop J] with j hj using hC j hj)

/-- The series sums to `entireFun` at every point: `entireFun` is the
entire function with these barrier-supported coefficients. -/
theorem hasSum_entireFun (z : ℂ) :
    HasSum (fun j => coeff j * z ^ barrier j) (entireFun z) :=
  (summable_term z).hasSum

theorem summable_termReal (c : ℝ) (N : ℕ) :
    Summable fun j => termReal c N j := by
  obtain ⟨C, J, hC⟩ := exists_term_norm_le (radius c N : ℂ)
  apply Summable.of_norm_bounded_eventually_nat
    (Real.summable_exp_neg_nat.mul_left C)
  filter_upwards [eventually_ge_atTop J] with j hj
  have h := hC j hj
  have hnorm : ‖termReal c N j‖ = ‖coeff j * (radius c N : ℂ) ^ barrier j‖ := by
    rw [Real.norm_eq_abs, abs_of_nonneg (termReal_nonneg c N j),
      norm_mul, norm_pow, norm_coeff]
    unfold termReal radius
    rw [Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)]
  rw [hnorm]
  exact h

/-- **Super-geometric coefficient decay:** for every `R`, eventually
`‖coeff j‖ ≤ exp (-(R * b j))`.  Coefficient decay alone, at any fixed
rate, is therefore available in the counterexample. -/
theorem coeff_decay (R : ℝ) :
    ∀ᶠ j in atTop, ‖coeff j‖ ≤ Real.exp (-(R * barrier j)) := by
  obtain ⟨J₀, hJ₀⟩ := (psi_tendsto_atTop.eventually
    (eventually_gt_atTop (R + 1))).exists
  set J := max J₀ 1 with hJ
  have hJ1 : 1 ≤ J := le_max_right _ _
  have hpsiJ : R + 1 < psi J := lt_of_lt_of_le hJ₀ (psi_mono (le_max_left _ _))
  obtain ⟨M, hM⟩ := exists_nat_gt |psi J * barrier J - decayExp J|
  filter_upwards [eventually_ge_atTop (max J M)] with j hj
  have hjJ : J ≤ j := le_trans (le_max_left _ _) hj
  have hjM : M ≤ j := le_trans (le_max_right _ _) hj
  have hj1 : 1 ≤ j := le_trans hJ1 hjJ
  have hD := decayExp_lower hJ1 hjJ
  have hjb : (j : ℝ) ≤ barrier j := by exact_mod_cast le_barrier hj1
  have hb_nonneg : (0 : ℝ) ≤ barrier j := by positivity
  have hfactor : (barrier j : ℝ) ≤ barrier j * (psi J - R) := by
    apply le_mul_of_one_le_right hb_nonneg
    linarith
  have hjM' : |psi J * barrier J - decayExp J| < j := by
    calc |psi J * barrier J - decayExp J| < M := hM
      _ ≤ j := by exact_mod_cast hjM
  have hle : R * barrier j ≤ decayExp j := by
    nlinarith [hD, hfactor, hjb, neg_abs_le (psi J * barrier J - decayExp J),
      le_abs_self (psi J * barrier J - decayExp J), hjM']
  rw [norm_coeff]
  apply Real.exp_monotone
  linarith

/-! ## 5. Section versus first omitted term at polylog radius -/

/-- Log of the `j`-th term at polylog radius `exp (c * ψ N)`. -/
noncomputable def termExp (c : ℝ) (N j : ℕ) : ℝ :=
  barrier j * (c * psi N) - decayExp j

theorem termReal_eq_exp (c : ℝ) (N j : ℕ) :
    termReal c N j = Real.exp (termExp c N j) := by
  unfold termReal radius termExp
  rw [Real.exp_sub, Real.exp_nat_mul, Real.exp_neg]
  ring

/-- Exact increment of the term log: the relative decay `ψ (i+1)` is
subtracted from the radius exponent `c * ψ N`, times the barrier gap. -/
theorem termExp_succ_sub (c : ℝ) (N i : ℕ) :
    termExp c N (i + 1) - termExp c N i
      = ((barrier (i + 1) : ℝ) - barrier i) * (c * psi N - psi (i + 1)) := by
  unfold termExp
  rw [decayExp_succ i]
  ring

/-- Terms increase with index up to `N` when `c > 1`: every increment
is a nonnegative gap times at least `(c - 1) * ψ N > 0`. -/
theorem termExp_step_le {c : ℝ} (hc : 1 < c) {N i : ℕ} (hi : i < N) :
    termExp c N i ≤ termExp c N (i + 1) := by
  have hsub := termExp_succ_sub c N i
  have hgap := barrier_gap_nonneg i
  have hpsi : psi (i + 1) ≤ psi N := psi_mono hi
  have hfactor : 0 ≤ c * psi N - psi (i + 1) := by
    have h1 : psi N ≤ c * psi N := by
      apply le_mul_of_one_le_left (psi_pos N).le hc.le
    linarith
  have : 0 ≤ termExp c N (i + 1) - termExp c N i := by
    rw [hsub]
    exact mul_nonneg hgap hfactor
  linarith

private theorem le_of_succ_le {f : ℕ → ℝ} {N j m : ℕ}
    (hstep : ∀ i < N, f i ≤ f (i + 1)) (hjm : j ≤ m) (hm : m ≤ N) :
    f j ≤ f m := by
  revert hm
  induction m, hjm using Nat.le_induction with
  | base => intro _; exact le_rfl
  | succ k hk ih =>
    intro hm
    exact le_trans (ih (by omega)) (hstep k (by omega))

/-- **Section < first omitted term, eventually, at every polylog
radius exponent `c > 1`.**  The last increment alone, of size at least
`(log (N+2) - 1) * (c - 1) * ψ N`, beats the `log N` cost of summing
`N` section terms, since `ψ N = log log (N+16) → ∞`. -/
theorem section_lt_term_eventually {c : ℝ} (hc : 1 < c) :
    ∀ᶠ N in atTop,
      ∑ j ∈ Finset.range N, termReal c N j < termReal c N N := by
  have hpsi_ev : ∀ᶠ N in atTop, 2 / (c - 1) ≤ psi N :=
    psi_tendsto_atTop.eventually (eventually_ge_atTop _)
  have hlog_ev : ∀ᶠ N : ℕ in atTop, 2 < Real.log N := by
    have h : Tendsto (fun N : ℕ => Real.log N) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    exact h.eventually (eventually_gt_atTop 2)
  filter_upwards [hpsi_ev, hlog_ev, eventually_ge_atTop 2] with N hpsi hlog hN
  set G := (Real.log (N + 2 : ℝ) - 1) * ((c - 1) * psi N) with hG
  have hc1 : 0 < c - 1 := by linarith
  have hfactor2 : 2 ≤ (c - 1) * psi N := by
    have h := mul_le_mul_of_nonneg_left hpsi hc1.le
    rw [mul_div_cancel₀ _ hc1.ne'] at h
    exact h
  have hlogN2 : Real.log N ≤ Real.log (N + 2 : ℝ) := by
    apply Real.log_le_log (by positivity)
    have hN' : (0 : ℝ) ≤ N := by positivity
    linarith
  have hG_gt : Real.log N < G := by
    have h1 : 0 < Real.log N - 1 := by linarith
    have h2 : (Real.log N - 1) * 2 ≤ G := by
      apply mul_le_mul _ hfactor2 (by norm_num) (by linarith)
      linarith
    rw [hG] at h2 ⊢
    linarith
  -- Every section term is at most `exp (termExp c N N - G)`.
  have hterm_le : ∀ j < N, termReal c N j
      ≤ Real.exp (termExp c N N) * Real.exp (-G) := by
    intro j hj
    have hstep : ∀ i < N, termExp c N i ≤ termExp c N (i + 1) :=
      fun i hi => termExp_step_le hc hi
    have hj_le : termExp c N j ≤ termExp c N (N - 1) :=
      le_of_succ_le hstep (by omega) (by omega)
    have hlast : termExp c N (N - 1) + G ≤ termExp c N N := by
      have hsub := termExp_succ_sub c N (N - 1)
      have hNm1 : N - 1 + 1 = N := by omega
      rw [hNm1] at hsub
      have hgap := barrier_gap_lower (N - 1)
      have hcast : ((N - 1 : ℕ) : ℝ) + 3 = N + 2 := by
        have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
        push_cast [Nat.cast_sub (by omega : 1 ≤ N)]
        linarith
      rw [hcast, hNm1] at hgap
      have hfactor_nonneg : 0 ≤ (c - 1) * psi N :=
        mul_nonneg hc1.le (psi_pos N).le
      have hinc : G ≤ termExp c N N - termExp c N (N - 1) := by
        rw [hsub, hG]
        have heq : c * psi N - psi N = (c - 1) * psi N := by ring
        rw [heq]
        exact mul_le_mul_of_nonneg_right hgap hfactor_nonneg
      linarith
    have hexp_le : termExp c N j ≤ termExp c N N - G := by linarith
    rw [termReal_eq_exp]
    calc Real.exp (termExp c N j)
        ≤ Real.exp (termExp c N N - G) := Real.exp_monotone hexp_le
      _ = Real.exp (termExp c N N) * Real.exp (-G) := by
          rw [Real.exp_sub, Real.exp_neg]
          ring
  have hsum_le : ∑ j ∈ Finset.range N, termReal c N j
      ≤ N * (Real.exp (termExp c N N) * Real.exp (-G)) := by
    have h := Finset.sum_le_card_nsmul (Finset.range N)
      (fun j => termReal c N j)
      (Real.exp (termExp c N N) * Real.exp (-G))
      (fun j hj => hterm_le j (Finset.mem_range.mp hj))
    simpa [Finset.card_range, nsmul_eq_mul] using h
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hNexp : (N : ℝ) < Real.exp G := by
    rw [← Real.exp_log hNpos]
    exact Real.exp_lt_exp.mpr hG_gt
  have hsmall : (N : ℝ) * Real.exp (-G) < 1 := by
    calc (N : ℝ) * Real.exp (-G)
        < Real.exp G * Real.exp (-G) :=
          mul_lt_mul_of_pos_right hNexp (Real.exp_pos _)
      _ = 1 := by rw [← Real.exp_add]; simp
  calc ∑ j ∈ Finset.range N, termReal c N j
      ≤ N * (Real.exp (termExp c N N) * Real.exp (-G)) := hsum_le
    _ = Real.exp (termExp c N N) * ((N : ℝ) * Real.exp (-G)) := by ring
    _ < Real.exp (termExp c N N) * 1 :=
        mul_lt_mul_of_pos_left hsmall (Real.exp_pos _)
    _ = termReal c N N := by rw [mul_one, termReal_eq_exp]

/-! ## 6. Rouché tail domination fails -/

theorem sectionPoly_eval_radius (c : ℝ) (N : ℕ) :
    (sectionPoly N).eval (radius c N : ℂ)
      = ((∑ j ∈ Finset.range N, termReal c N j : ℝ) : ℂ) := by
  unfold sectionPoly
  rw [eval_finsetSum, Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [eval_mul, eval_C, eval_pow, eval_X]
  unfold coeff termReal
  push_cast
  ring

theorem entireFun_radius (c : ℝ) (N : ℕ) :
    entireFun (radius c N : ℂ)
      = ((∑' j, termReal c N j : ℝ) : ℂ) := by
  unfold entireFun
  rw [Complex.ofReal_tsum]
  apply tsum_congr
  intro j
  unfold coeff termReal
  push_cast
  ring

/-- **Rouché tail domination at polylog radius is false for this
entire, barrier-supported, super-geometrically decaying series**, for
every exponent `c > 1` and all large `N`: at the positive point of the
circle of radius `exp (c * ψ N)`, the tail exceeds the whole section.
So tail domination must come from the finite-fiber hypothesis forcing
relative coefficient control, not from decay/support/entireness. -/
theorem not_rouche_tail_domination_eventually {c : ℝ} (hc : 1 < c) :
    ∀ᶠ N in atTop,
      ¬ ‖entireFun (radius c N : ℂ) - (sectionPoly N).eval (radius c N : ℂ)‖
        < ‖(sectionPoly N).eval (radius c N : ℂ)‖ := by
  filter_upwards [section_lt_term_eventually hc] with N hsec hdom
  have hsum := summable_termReal c N
  have hsplit := hsum.sum_add_tsum_nat_add N
  have htail_summable : Summable fun i => termReal c N (i + N) :=
    (summable_nat_add_iff N).mpr hsum
  have htail_ge : termReal c N N ≤ ∑' i, termReal c N (i + N) := by
    have h := htail_summable.sum_le_tsum {0}
      (fun i _ => termReal_nonneg c N (i + N))
    simpa using h
  have hsection_nonneg : 0 ≤ ∑ j ∈ Finset.range N, termReal c N j :=
    Finset.sum_nonneg fun j _ => termReal_nonneg c N j
  have htail_nonneg : 0 ≤ ∑' i, termReal c N (i + N) :=
    le_trans (termReal_nonneg c N N) htail_ge
  rw [entireFun_radius, sectionPoly_eval_radius,
    ← Complex.ofReal_sub, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg hsection_nonneg] at hdom
  have hdiff : (∑' j, termReal c N j)
      - ∑ j ∈ Finset.range N, termReal c N j
      = ∑' i, termReal c N (i + N) := by linarith [hsplit]
  rw [hdiff, abs_of_nonneg htail_nonneg] at hdom
  linarith [hsec, htail_ge, hdom]

/-- Packaged obstruction: an entire barrier-supported series with all
coefficients nonzero and super-geometric decay, for which Rouché tail
domination at every polylog radius exponent `c > 1` eventually fails.
The unrestricted Erdős #517 statement is NOT proved here; this kills
decay-only coefficient control as a route to it. -/
theorem exists_entire_barrier_no_rouche_tail_domination :
    (∀ j, coeff j ≠ 0)
      ∧ (∀ z, HasSum (fun j => coeff j * z ^ barrier j) (entireFun z))
      ∧ (∀ R : ℝ, ∀ᶠ j in atTop,
          ‖coeff j‖ ≤ Real.exp (-(R * barrier j)))
      ∧ (∀ c : ℝ, 1 < c → ∀ᶠ N in atTop,
          ¬ ‖entireFun (radius c N : ℂ)
              - (sectionPoly N).eval (radius c N : ℂ)‖
            < ‖(sectionPoly N).eval (radius c N : ℂ)‖) :=
  ⟨coeff_ne_zero, hasSum_entireFun, coeff_decay,
    fun _c hc => not_rouche_tail_domination_eventually hc⟩

/-! ## 7. Limsup relative decay does not revive Rouché domination

The residual of §6 was: finite fiber forces
`limsup_j (D_{j+1} - D_j)/((b_{j+1} - b_j)·ψ j) > 1`, and a proof at
threshold `c > 1` "revives candidate 1 along a subsequence".  The
second half is false as stated: limsup control at sparse steps does
not give tail domination at any polylog radius.  Modify the §3
coefficients by a one-index spike at each power of two: extra decay
`(k+1)·gap·ψ` at index `2^k`, recovering immediately at `2^k + 1`.
Then the relative-decay ratio is unbounded along `j = 2^k - 1`
(limsup `= ∞`, in particular `> c` for every `c`), the series is
still entire, barrier-supported, all coefficients nonzero, with
super-geometric decay — and Rouché tail domination at radius
`exp(c·ψ N)` still fails for every `c > 1` and all large `N`,
because the section is only smaller than in §3 and a non-spike tail
term at index `N` or `N+1` still beats it.

Constraint left for the next attempt: finite fiber must force
relative decay `> c·ψ` on a *block* of indices (e.g. `liminf` ratio
`> 1`, or ratio `> c` for all large `j` in `[N, N^c]`), not merely
`limsup > 1`.  A single dominant step is exactly what a spike fakes. -/

/-- One-index decay spike at powers of two, height `(k+1)·gap·ψ`
at index `2^k`, zero elsewhere. -/
noncomputable def bumpHeight (j : ℕ) : ℝ :=
  if 2 ^ (Nat.log 2 j) = j then
    (Nat.log 2 j + 1 : ℝ) * ((barrier j : ℝ) - barrier (j - 1)) * psi (j - 1)
  else 0

/-- Decay exponent of the spiked coefficients. -/
noncomputable def decayExpBump (j : ℕ) : ℝ := decayExp j + bumpHeight j

/-- Spiked coefficients, positive real, all nonzero. -/
noncomputable def coeffBump (j : ℕ) : ℂ := (Real.exp (-decayExpBump j) : ℂ)

/-- The entire function with spiked coefficients. -/
noncomputable def entireFunBump (z : ℂ) : ℂ :=
  ∑' j, coeffBump j * z ^ barrier j

/-- Taylor section of the spiked series. -/
noncomputable def sectionPolyBump (N : ℕ) : ℂ[X] :=
  ∑ j ∈ Finset.range N, C (coeffBump j) * X ^ barrier j

/-- Spiked term at the positive point of the polylog circle. -/
noncomputable def termRealBump (c : ℝ) (N j : ℕ) : ℝ :=
  Real.exp (-decayExpBump j) * (radius c N) ^ barrier j

theorem bumpHeight_nonneg (j : ℕ) : 0 ≤ bumpHeight j := by
  unfold bumpHeight
  split_ifs with h
  · apply mul_nonneg _ (psi_pos _).le
    apply mul_nonneg (by positivity)
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · simp [barrier]
    · have hgap := barrier_gap_nonneg (j - 1)
      have e : j - 1 + 1 = j := by omega
      rw [e] at hgap
      exact hgap
  · exact le_rfl

theorem bumpHeight_eq_zero_of_not_pow {j : ℕ}
    (h : 2 ^ (Nat.log 2 j) ≠ j) : bumpHeight j = 0 := by
  unfold bumpHeight
  simp [h]

theorem coeffBump_ne_zero (j : ℕ) : coeffBump j ≠ 0 := by
  unfold coeffBump
  exact_mod_cast (Real.exp_pos _).ne'

theorem norm_coeffBump (j : ℕ) : ‖coeffBump j‖ = Real.exp (-decayExpBump j) := by
  unfold coeffBump
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]

theorem norm_coeffBump_le (j : ℕ) : ‖coeffBump j‖ ≤ ‖coeff j‖ := by
  rw [norm_coeffBump, norm_coeff]
  apply Real.exp_monotone
  unfold decayExpBump
  have := bumpHeight_nonneg j
  linarith

theorem summable_termBump (z : ℂ) :
    Summable fun j => coeffBump j * z ^ barrier j := by
  apply Summable.of_norm_bounded
    (g := fun j => ‖coeff j * z ^ barrier j‖)
    (summable_norm_iff.mpr (summable_term z))
  intro j
  rw [norm_mul, norm_mul]
  exact mul_le_mul_of_nonneg_right (norm_coeffBump_le j) (norm_nonneg _)

theorem hasSum_entireFunBump (z : ℂ) :
    HasSum (fun j => coeffBump j * z ^ barrier j) (entireFunBump z) :=
  (summable_termBump z).hasSum

theorem coeffBump_decay (R : ℝ) :
    ∀ᶠ j in atTop, ‖coeffBump j‖ ≤ Real.exp (-(R * barrier j)) := by
  filter_upwards [coeff_decay R] with j hj
  exact le_trans (norm_coeffBump_le j) hj

theorem termRealBump_nonneg (c : ℝ) (N j : ℕ) : 0 ≤ termRealBump c N j := by
  unfold termRealBump radius
  positivity

theorem termRealBump_le (c : ℝ) (N j : ℕ) :
    termRealBump c N j ≤ termReal c N j := by
  unfold termRealBump termReal
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg (by unfold radius; positivity) _)
  apply Real.exp_monotone
  unfold decayExpBump
  have := bumpHeight_nonneg j
  linarith

theorem termRealBump_eq_of_bump_zero {c : ℝ} {N j : ℕ}
    (h : bumpHeight j = 0) : termRealBump c N j = termReal c N j := by
  unfold termRealBump termReal decayExpBump
  rw [h, add_zero]

theorem summable_termRealBump (c : ℝ) (N : ℕ) :
    Summable fun j => termRealBump c N j :=
  Summable.of_nonneg_of_le (fun j => termRealBump_nonneg c N j)
    (fun j => termRealBump_le c N j) (summable_termReal c N)

/-- **Relative-decay ratio is unbounded** for the spiked coefficients:
along `j = 2^k - 1` the ratio exceeds `k + 1`.  In particular
`limsup ratio = ∞ > c` for every threshold `c`. -/
theorem ratio_unbounded_bump (K : ℝ) :
    ∃ j, K < (decayExpBump (j + 1) - decayExpBump j)
      / (((barrier (j + 1) : ℝ) - barrier j) * psi j) := by
  obtain ⟨k, hk⟩ := exists_nat_gt (max K 3)
  have hkK : K < k := lt_of_le_of_lt (le_max_left _ _) hk
  have hk3 : 3 < k := by
    have h : (3 : ℝ) < k := lt_of_le_of_lt (le_max_right _ _) hk
    exact_mod_cast h
  set j := 2 ^ k - 1 with hj
  have hj1 : j + 1 = 2 ^ k := by
    rw [hj]
    have h : 0 < 2 ^ k := pow_pos (by norm_num) k
    omega
  have hbump_j : bumpHeight j = 0 := by
    apply bumpHeight_eq_zero_of_not_pow
    have hlog : Nat.log 2 j < k := by
      apply Nat.log_lt_of_lt_pow (by
        rw [hj]
        have h : 1 < 2 ^ k := Nat.one_lt_pow (by omega) (by norm_num)
        omega)
      rw [hj]
      have h : 0 < 2 ^ k := pow_pos (by norm_num) k
      omega
    intro hpow
    have hle : 2 ^ (Nat.log 2 j) ≤ 2 ^ (k - 1) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [hpow, hj] at hle
    have h2k : 2 ^ k = 2 * 2 ^ (k - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ k)]
      rw [pow_succ]
      ring
    have hpos : 1 < 2 ^ (k - 1) := by
      have h : 2 ^ 1 < 2 ^ (k - 1) :=
        Nat.pow_lt_pow_right (by norm_num) (by omega)
      omega
    omega
  have hbump_succ : bumpHeight (j + 1)
      = (k + 1 : ℝ) * ((barrier (j + 1) : ℝ) - barrier j) * psi j := by
    rw [hj1]
    unfold bumpHeight
    have hlog : Nat.log 2 (2 ^ k) = k := Nat.log_pow (by norm_num) k
    rw [hlog]
    split_ifs with hcon
    · have e1 : 2 ^ k - 1 = j := rfl
      rw [e1]
    · exact absurd rfl hcon
  have hgap_pos : 0 < (barrier (j + 1) : ℝ) - barrier j := by
    have hgap := barrier_gap_lower j
    have hlog : 1 < Real.log (j + 3 : ℝ) := by
      apply one_lt_log_of_four_le
      have hj' : (3 : ℝ) ≤ j := by
        have h : 2 ^ 4 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
        have hj3 : 3 ≤ j := by rw [hj]; omega
        exact_mod_cast hj3
      linarith
    linarith
  have hden_pos : 0 < ((barrier (j + 1) : ℝ) - barrier j) * psi j :=
    mul_pos hgap_pos (psi_pos j)
  refine ⟨j, ?_⟩
  have hnum : (k + 1 : ℝ) * (((barrier (j + 1) : ℝ) - barrier j) * psi j)
      ≤ decayExpBump (j + 1) - decayExpBump j := by
    unfold decayExpBump
    rw [decayExp_succ j, hbump_j, hbump_succ]
    have hbase : 0 ≤ ((barrier (j + 1) : ℝ) - barrier j) * psi (j + 1) :=
      mul_nonneg hgap_pos.le (psi_pos _).le
    nlinarith [hbase]
  rw [lt_div_iff₀ hden_pos]
  calc K * (((barrier (j + 1) : ℝ) - barrier j) * psi j)
      < (k + 1 : ℝ) * (((barrier (j + 1) : ℝ) - barrier j) * psi j) := by
        apply mul_lt_mul_of_pos_right _ hden_pos
        have hk' : (k : ℝ) < k + 1 := by linarith
        linarith
    _ ≤ decayExpBump (j + 1) - decayExpBump j := hnum

/-- `ψ` increments by at most `1`: `ψ (N+1) ≤ ψ N + 1`. -/
theorem psi_succ_le (N : ℕ) : psi (N + 1) ≤ psi N + 1 := by
  have ha : 1 < Real.log (N + 16 : ℝ) := by
    apply one_lt_log_of_four_le
    have hN : (0 : ℝ) ≤ N := by positivity
    linarith
  have hb : Real.log (N + 16 : ℝ) ≤ Real.log (N + 17 : ℝ) := by
    apply Real.log_le_log (by positivity)
    have hN : (0 : ℝ) ≤ N := by positivity
    linarith
  have hdiff : Real.log (N + 17 : ℝ) - Real.log (N + 16 : ℝ) ≤ 1 := by
    have e : Real.log (N + 17 : ℝ) - Real.log (N + 16 : ℝ)
        = Real.log ((N + 17 : ℝ) / (N + 16)) := by
      rw [Real.log_div (by positivity) (by positivity)]
    rw [e]
    calc Real.log ((N + 17 : ℝ) / (N + 16))
        ≤ (N + 17 : ℝ) / (N + 16) - 1 :=
          Real.log_le_sub_one_of_pos (by positivity)
      _ ≤ 1 := by
          rw [div_sub_one (by positivity : (N + 16 : ℝ) ≠ 0)]
          rw [div_le_one (by positivity : (0 : ℝ) < N + 16)]
          have hN : (0 : ℝ) ≤ N := by positivity
          linarith
  have hpsi : psi (N + 1) - psi N
      = Real.log (Real.log (N + 17 : ℝ) / Real.log (N + 16 : ℝ)) := by
    unfold psi
    have e1 : ((N + 1 : ℕ) : ℝ) + 16 = N + 17 := by push_cast; ring
    rw [e1, ← Real.log_div (by linarith) (by linarith)]
  have hle : Real.log (Real.log (N + 17 : ℝ) / Real.log (N + 16 : ℝ)) ≤ 1 := by
    calc Real.log (Real.log (N + 17 : ℝ) / Real.log (N + 16 : ℝ))
        ≤ Real.log (N + 17 : ℝ) / Real.log (N + 16 : ℝ) - 1 :=
          Real.log_le_sub_one_of_pos (div_pos (by linarith) (by linarith))
      _ = (Real.log (N + 17 : ℝ) - Real.log (N + 16 : ℝ))
            / Real.log (N + 16 : ℝ) := by
          rw [sub_div, div_self (by linarith : Real.log (N + 16 : ℝ) ≠ 0)]
      _ ≤ 1 / 1 := by
          apply div_le_div₀ (by norm_num) (by linarith [hdiff]) (by norm_num) ha.le
      _ = 1 := by norm_num
  linarith

/-- Baseline terms still increase from `N` to `N + 1` at polylog
radius, eventually: the increment factor `c·ψ N - ψ (N+1)` is
eventually nonnegative since `ψ (N+1) ≤ ψ N + 1` and `ψ N → ∞`. -/
theorem termReal_le_termReal_succ_eventually {c : ℝ} (hc : 1 < c) :
    ∀ᶠ N in atTop, termReal c N N ≤ termReal c N (N + 1) := by
  have hpsi_ev : ∀ᶠ N in atTop, 1 / (c - 1) ≤ psi N :=
    psi_tendsto_atTop.eventually (eventually_ge_atTop _)
  filter_upwards [hpsi_ev] with N hpsi
  rw [termReal_eq_exp, termReal_eq_exp]
  apply Real.exp_monotone
  have hsub := termExp_succ_sub c N N
  have hgap := barrier_gap_nonneg N
  have hc1 : 0 < c - 1 := by linarith
  have hfactor : 0 ≤ c * psi N - psi (N + 1) := by
    have h1 : 1 ≤ (c - 1) * psi N := by
      have h := mul_le_mul_of_nonneg_left hpsi hc1.le
      rwa [mul_div_cancel₀ _ hc1.ne'] at h
    have h2 := psi_succ_le N
    nlinarith [h1, h2]
  have hinc : 0 ≤ termExp c N (N + 1) - termExp c N N := by
    rw [hsub]
    exact mul_nonneg hgap hfactor
  linarith

theorem sectionPolyBump_eval_radius (c : ℝ) (N : ℕ) :
    (sectionPolyBump N).eval (radius c N : ℂ)
      = ((∑ j ∈ Finset.range N, termRealBump c N j : ℝ) : ℂ) := by
  unfold sectionPolyBump
  rw [eval_finsetSum, Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [eval_mul, eval_C, eval_pow, eval_X]
  unfold coeffBump termRealBump
  push_cast
  ring

theorem entireFunBump_radius (c : ℝ) (N : ℕ) :
    entireFunBump (radius c N : ℂ)
      = ((∑' j, termRealBump c N j : ℝ) : ℂ) := by
  unfold entireFunBump
  rw [Complex.ofReal_tsum]
  apply tsum_congr
  intro j
  unfold coeffBump termRealBump
  push_cast
  ring

/-- **Rouché tail domination still fails for the spiked series**,
for every `c > 1` and all large `N`, despite the unbounded
relative-decay ratio.  The section is at most the §3 section; a
non-spike tail term at index `N` or `N + 1` beats it. -/
theorem not_rouche_tail_domination_bump_eventually {c : ℝ} (hc : 1 < c) :
    ∀ᶠ N in atTop,
      ¬ ‖entireFunBump (radius c N : ℂ)
          - (sectionPolyBump N).eval (radius c N : ℂ)‖
        < ‖(sectionPolyBump N).eval (radius c N : ℂ)‖ := by
  filter_upwards [section_lt_term_eventually hc,
    termReal_le_termReal_succ_eventually hc, eventually_ge_atTop 4]
    with N hsec hmono hN hdom
  -- A non-spike index `j ∈ {N, N+1}` whose baseline term beats the section.
  obtain ⟨j, hjN, hjbump, hjterm⟩ :
      ∃ j, N ≤ j ∧ bumpHeight j = 0 ∧ termReal c N N ≤ termReal c N j := by
    by_cases hspike : bumpHeight N = 0
    · exact ⟨N, le_rfl, hspike, le_rfl⟩
    · refine ⟨N + 1, by omega, ?_, hmono⟩
      apply bumpHeight_eq_zero_of_not_pow
      intro hpow
      -- `N` is a spike index `≥ 4`, so `N + 1` is not a power of two.
      have hNpow : 2 ^ (Nat.log 2 N) = N := by
        by_contra hne
        exact hspike (bumpHeight_eq_zero_of_not_pow hne)
      set a := Nat.log 2 N with ha
      have ha2 : 2 ≤ a := by
        by_contra hlt
        interval_cases a <;> simp at hNpow <;> omega
      have hlog : Nat.log 2 (N + 1) = a := by
        apply Nat.log_eq_of_pow_le_of_lt_pow
        · rw [hNpow]; omega
        · have h1 : N + 1 < 2 ^ (a + 1) := by
            rw [pow_succ, ← hNpow]
            have h2 : 1 < N := by omega
            nlinarith [h2]
          exact h1
      rw [hlog] at hpow
      omega
  have hsum := summable_termRealBump c N
  have hsplit := hsum.sum_add_tsum_nat_add N
  have htail_summable : Summable fun i => termRealBump c N (i + N) :=
    (summable_nat_add_iff N).mpr hsum
  have htail_ge : termReal c N N ≤ ∑' i, termRealBump c N (i + N) := by
    have h := htail_summable.sum_le_tsum {j - N}
      (fun i _ => termRealBump_nonneg c N (i + N))
    rw [Finset.sum_singleton] at h
    have e : j - N + N = j := by omega
    rw [e, termRealBump_eq_of_bump_zero hjbump] at h
    exact le_trans hjterm h
  have hsection_le : ∑ i ∈ Finset.range N, termRealBump c N i
      ≤ ∑ i ∈ Finset.range N, termReal c N i :=
    Finset.sum_le_sum fun i _ => termRealBump_le c N i
  have hsection_nonneg : 0 ≤ ∑ i ∈ Finset.range N, termRealBump c N i :=
    Finset.sum_nonneg fun i _ => termRealBump_nonneg c N i
  have htail_nonneg : 0 ≤ ∑' i, termRealBump c N (i + N) :=
    le_trans (termReal_nonneg c N N) htail_ge
  rw [entireFunBump_radius, sectionPolyBump_eval_radius,
    ← Complex.ofReal_sub, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg hsection_nonneg] at hdom
  have hdiff : (∑' i, termRealBump c N i)
      - ∑ i ∈ Finset.range N, termRealBump c N i
      = ∑' i, termRealBump c N (i + N) := by linarith [hsplit]
  rw [hdiff, abs_of_nonneg htail_nonneg] at hdom
  linarith [hsec, htail_ge, hsection_le, hdom]

/-- Packaged obstruction: an entire barrier-supported series, all
coefficients nonzero, super-geometric decay, **unbounded**
relative-decay ratio (`limsup = ∞`), for which Rouché tail
domination at every polylog radius exponent `c > 1` eventually
fails.  So `limsup ratio > 1` — even `= ∞` — does not revive
candidate 1; block/`liminf` relative control is the exact residual.
The unrestricted Erdős #517 statement is NOT proved here. -/
theorem exists_entire_barrier_limsup_ratio_no_rouche :
    (∀ j, coeffBump j ≠ 0)
      ∧ (∀ z, HasSum (fun j => coeffBump j * z ^ barrier j)
          (entireFunBump z))
      ∧ (∀ R : ℝ, ∀ᶠ j in atTop,
          ‖coeffBump j‖ ≤ Real.exp (-(R * barrier j)))
      ∧ (∀ K : ℝ, ∃ j, K < (decayExpBump (j + 1) - decayExpBump j)
          / (((barrier (j + 1) : ℝ) - barrier j) * psi j))
      ∧ (∀ c : ℝ, 1 < c → ∀ᶠ N in atTop,
          ¬ ‖entireFunBump (radius c N : ℂ)
              - (sectionPolyBump N).eval (radius c N : ℂ)‖
            < ‖(sectionPolyBump N).eval (radius c N : ℂ)‖) :=
  ⟨coeffBump_ne_zero, hasSum_entireFunBump, coeffBump_decay,
    ratio_unbounded_bump,
    fun _c hc => not_rouche_tail_domination_bump_eventually hc⟩

#print axioms ratio_unbounded_bump
#print axioms psi_succ_le
#print axioms not_rouche_tail_domination_bump_eventually
#print axioms exists_entire_barrier_limsup_ratio_no_rouche

#print axioms dominant_monomial_countRoots
#print axioms coeff_ne_zero
#print axioms hasSum_entireFun
#print axioms coeff_decay
#print axioms section_lt_term_eventually
#print axioms not_rouche_tail_domination_eventually
#print axioms exists_entire_barrier_no_rouche_tail_domination

end RoucheCoeff517
