import Erdos517.CutTransport
import Erdos517.Defs
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-! Energy and all-harmonic transport for the actual series of f minus a target.
The cut is in degree space. The radius is parametrized by its real logarithm. -/
noncomputable section
open Finset Filter Topology
namespace Erdos517.CutTransport
open SectionData

structure Energy where
  w : ℕ → ℝ
  nn : ∀ i, 0 ≤ w i
  tail : ∀ C, ∃ j, C < j ∧ 0 < w j
  conv : ∀ u, Summable (Series.mass w u)

namespace Energy
variable (e : Energy)
def lowEnergy (C : ℕ) (u : ℝ) := ∑ i ∈ range (C+1), Series.mass e.w u i

lemma nn_mass (u : ℝ) (i : ℕ) : 0 ≤ Series.mass e.w u i :=
  mul_nonneg (e.nn i) (Real.exp_pos _).le

lemma pos (u : ℝ) : 0 < Series.E e.w u := by
  obtain ⟨j, _, hj⟩ := e.tail 0
  exact (e.conv u).tsum_pos (e.nn_mass u) j (mul_pos hj (Real.exp_pos _))

lemma continuous_energy (a b : ℝ) : ContinuousOn (Series.E e.w) (Set.Icc a b) := by
  refine continuousOn_tsum (f := fun i u => Series.mass e.w u i)
    (fun i => Continuous.continuousOn ?_) (e.conv b) ?_
  · unfold Series.mass
    fun_prop
  · intro i u hu
    rw [Real.norm_of_nonneg (e.nn_mass _ _)]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left hu.2 (by positivity))) (e.nn i)

/-- One supported degree beyond the cut eventually outweighs the whole prefix. -/
lemma overtakes (C : ℕ) (a : ℝ) :
    ∃ b ≥ a, 2 * e.lowEnergy C b ≤ Series.E e.w b := by
  obtain ⟨j, hj, hp⟩ := e.tail C
  have h := Real.tendsto_exp_atTop.eventually
    (eventually_ge_atTop (2 * (∑ i ∈ range (C+1), e.w i) / e.w j))
  obtain ⟨b, hb, ha, h0⟩ := (h.and ((eventually_ge_atTop a).and (eventually_ge_atTop 0))).exists
  refine ⟨b, ha, ?_⟩
  have hC : (C : ℝ) + 1 ≤ j := by exact_mod_cast hj
  have hh : e.lowEnergy C b ≤ (∑ i ∈ range (C+1), e.w i) * Real.exp (2 * C * b) := by
    rw [sum_mul]
    refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (e.nn i)
    have hi' : (i : ℝ) ≤ C := by exact_mod_cast Nat.le_of_lt_succ (mem_range.mp hi)
    exact mul_le_mul_of_nonneg_right (by linarith) h0
  calc
    _ ≤ (2 * ∑ i ∈ range (C+1), e.w i) * Real.exp (2 * C * b) := by linarith
    _ ≤ (Real.exp b * e.w j) * Real.exp (2 * C * b) :=
      mul_le_mul_of_nonneg_right ((div_le_iff₀ hp).mp hb) (Real.exp_pos _).le
    _ ≤ Series.mass e.w b j := by
      rw [mul_comm _ (e.w j), mul_assoc, ← Real.exp_add]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
        nlinarith [mul_le_mul_of_nonneg_right hC h0])) hp.le
    _ ≤ _ := by simpa [Series.E] using (e.conv b).sum_le_tsum {j} (fun i _ => e.nn_mass b i)

theorem medians (a : ℝ) : ∀ᶠ C : ℕ in atTop,
    ∃ u ≥ a, 2 * e.lowEnergy C u = Series.E e.w u := by
  have ht : Tendsto (fun C => e.lowEnergy C a) atTop (𝓝 (Series.E e.w a)) :=
    (e.conv a).hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  filter_upwards [ht.eventually (lt_mem_nhds (show Series.E e.w a / 2 < Series.E e.w a by
    linarith [e.pos a]))] with C hc
  obtain ⟨b, hb, he⟩ := e.overtakes C a
  have cont : Continuous (e.lowEnergy C) := by unfold lowEnergy Series.mass; fun_prop
  have h := intermediate_value_Icc hb ((e.continuous_energy a b).sub
    ((continuousOn_const (c := (2 : ℝ))).mul cont.continuousOn))
  obtain ⟨u, hu, hzero⟩ := h (show (0:ℝ) ∈ Set.Icc _ _ from
    ⟨by change Series.E e.w a - 2 * e.lowEnergy C a ≤ 0; linarith,
     by change 0 ≤ Series.E e.w b - 2 * e.lowEnergy C b; linarith⟩)
  exact ⟨u, hu.1, (sub_eq_zero.mp hzero).symm⟩


def support (C : ℕ) := (range (C+1)).filter fun i => 0 < e.w i
def fiber (C d : ℕ) := (e.support C ×ˢ e.support (C+d)).filter
  (fun q => C < q.2 ∧ gap q = d)
def A (C d : ℕ) (u : ℝ) :=
  2 * ∑ q ∈ e.fiber C d, Real.sqrt (Series.X e.w q u)
def M (C d : ℕ) := sSup (Set.range fun u => e.A C d u ^ 2)
def term (C q n : ℕ) := e.M C ((n+1)*q) / ((n:ℝ)+1)^2
def Bsq (C q : ℕ) := ∑' n, e.term C q n

lemma mem_support {C i : ℕ} : i ∈ e.support C ↔ i ≤ C ∧ 0 < e.w i := by
  simp [support]

lemma section_exists (C D : ℕ) : ∃ s : SectionData,
    s.k ≤ (e.support C).card ∧ ∀ d ≤ D, ∀ u, e.A C d u ^ 2 ≤ s.M d := by
  obtain ⟨j, hj, hp⟩ := e.tail (C+D)
  let s : SectionData := ⟨e.support j, e.w,
    fun _ hi => (e.mem_support.mp hi).2, ⟨j, e.mem_support.mpr ⟨le_rfl, hp⟩⟩, C⟩
  refine ⟨s, (min_le_left _ _).trans (card_le_card ?_), ?_⟩
  · intro i hi
    obtain ⟨h1,h2⟩ := mem_filter.mp hi
    exact e.mem_support.mpr ⟨h2, (e.mem_support.mp h1).2⟩
  intro d hd u
  have sub : e.fiber C d ⊆ s.fiber d := by
    intro q hq
    obtain ⟨h, hr, hg⟩ := mem_filter.mp hq
    obtain ⟨hi,hj'⟩ := mem_product.mp h
    obtain ⟨hi,pi⟩ := e.mem_support.mp hi
    obtain ⟨hj',pj⟩ := e.mem_support.mp hj'
    exact mem_filter.mpr ⟨mem_product.mpr
      ⟨mem_filter.mpr ⟨e.mem_support.mpr ⟨by omega,pi⟩,hi⟩,
       mem_filter.mpr ⟨e.mem_support.mpr ⟨by omega,pj⟩,not_le.mpr hr⟩⟩,hg⟩
  have he : s.E u ≤ Series.E e.w u :=
    (e.conv u).sum_le_tsum s.S (fun i _ => e.nn_mass u i)
  have h (i : ℕ) : Series.mass e.w u i / Series.E e.w u ≤ s.p u i :=
    div_le_div₀ (e.nn_mass u i) le_rfl (s.E_pos u) he
  have hu : e.A C d u ≤ s.A d u := by
    unfold A SectionData.A
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Real.sqrt_nonneg _))
    refine sum_le_sum fun q _ => Real.sqrt_le_sqrt ?_
    exact mul_le_mul (h _) (h _) (div_nonneg (e.nn_mass u _) (e.pos u).le)
      ((div_nonneg (e.nn_mass u _) (e.pos u).le).trans (h _))
  exact (pow_le_pow_left₀ (by unfold A; positivity) hu 2).trans (s.A_le d u)


lemma A_le (C d : ℕ) (u : ℝ) : e.A C d u ^ 2 ≤ e.M C d := by
  obtain ⟨s, _, h⟩ := e.section_exists C d
  refine le_csSup ⟨s.M d, ?_⟩ (Set.mem_range_self u)
  rintro _ ⟨v,rfl⟩
  exact h d le_rfl v

lemma term_nn (C q n : ℕ) : 0 ≤ e.term C q n :=
  div_nonneg ((sq_nonneg _).trans (e.A_le C _ 0)) (sq_nonneg _)

lemma partial_bound (C : ℕ) (Q : Finset ℕ) (N : ℕ) :
    ∑ n ∈ range N, ∑ q ∈ Q, e.term C q n ≤ 10 * (e.support C).card := by
  obtain ⟨D, hD⟩ := Q.exists_nat_subset_range
  obtain ⟨s,hk,h⟩ := e.section_exists C (N*D)
  refine le_trans ?_ ((s.partial_budget Q N).trans
    (mul_le_mul_of_nonneg_left (by exact_mod_cast hk) (by norm_num)))
  refine sum_le_sum fun n hn => sum_le_sum fun q hq => div_le_div_of_nonneg_right ?_ (sq_nonneg _)
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨u,rfl⟩
  exact h _ (Nat.mul_le_mul (mem_range.mp hn) (mem_range.mp (hD hq)).le) u

theorem term_summable (C q : ℕ) : Summable (e.term C q) := by
  refine summable_of_sum_range_le (e.term_nn C q) (c := 10 * (e.support C).card) fun N => ?_
  simpa using e.partial_bound C {q} N

theorem harmonics (C : ℕ) (Q : Finset ℕ) :
    ∑ q ∈ Q, e.Bsq C q ≤ 10 * (e.support C).card := by
  unfold Bsq
  rw [← Summable.tsum_finsetSum (fun q _ => e.term_summable C q)]
  exact Real.tsum_le_of_sum_range_le (fun n => sum_nonneg fun q _ => e.term_nn C q n)
    (e.partial_bound C Q)

theorem budget (C : ℕ) : Summable (e.Bsq C) ∧
    ∑' q, e.Bsq C q ≤ 10 * (e.support C).card := by
  have nn : 0 ≤ e.Bsq C := fun q => tsum_nonneg (e.term_nn C q)
  exact ⟨summable_of_sum_le nn (e.harmonics C), Real.tsum_le_of_sum_le nn (e.harmonics C)⟩
end Energy


namespace Fabry
variable {n : ℕ → ℕ} {a : ℕ → ℂ} {f : ℂ → ℂ}

/-- Ordinary power-series coefficients of f - z. -/
def coeff (n : ℕ → ℕ) (a : ℕ → ℂ) (z : ℂ) (i : ℕ) :=
  Function.extend n a 0 i - if i = 0 then z else 0

theorem expansion (hn : StrictMono n)
    (hf : ∀ x, HasSum (fun k => a k * x ^ n k) (f x)) (z x : ℂ) :
    HasSum (fun i => coeff n a z i * x ^ i) (f x - z) := by
  have he : HasSum (Function.extend n (fun k => a k * x ^ n k) 0) (f x) :=
    (hasSum_extend_zero hn.injective).mpr (hf x)
  refine (he.sub (hasSum_ite_eq (0 : ℕ) z)).congr_fun ?_
  intro i
  simp only [coeff, sub_mul]
  rw [show (if i = 0 then z else (0 : ℂ)) * x ^ i = if i = 0 then z else 0 by
    by_cases hi : i = 0 <;> simp [hi]]
  by_cases hi : ∃ k, n k = i
  · obtain ⟨k,rfl⟩ := hi
    simp [hn.injective.extend_apply]
  · simp [Function.extend_apply' _ _ _ hi]

lemma convergence {b : ℕ → ℂ} {g : ℂ → ℂ}
    (hg : ∀ x, HasSum (fun i : ℕ => b i * x ^ i) (g x)) (u : ℝ) :
    Summable (Series.mass (fun i => ‖b i‖ ^ 2) u) := by
  let x : ℂ := Real.exp u
  have h := (hg x).summable.norm
  obtain ⟨M,hM⟩ := h.tendsto_atTop_zero.bddAbove_range
  apply Summable.of_nonneg_of_le (fun i => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le) _ (h.mul_left M)
  intro i
  have eq : Series.mass (fun i => ‖b i‖ ^ 2) u i = ‖b i * x ^ i‖ ^ 2 := by
    rw [Series.mass, norm_mul, norm_pow, mul_pow]
    simp only [x, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos u).le,
      ← Real.exp_nat_mul, sq (Real.exp _), ← Real.exp_add]
    ring_nf
  unfold Series.mass at eq
  rw [eq, sq]
  exact mul_le_mul_of_nonneg_right (hM ⟨i,rfl⟩) (norm_nonneg _)

def energy (hn : HasFabryGaps n) (ha : ∀ k, a k ≠ 0)
    (hf : ∀ x, HasSum (fun k => a k * x ^ n k) (f x)) (z : ℂ) : Energy where
  w i := ‖coeff n a z i‖ ^ 2
  nn i := sq_nonneg _
  tail C := by
    have h : C+1 ≤ n (C+1) := hn.1.id_le _
    refine ⟨n (C+1), h, ?_⟩
    simp only [coeff, hn.1.injective.extend_apply, ite_eq_right (show n (C+1) ≠ 0 by omega), sub_zero]
    exact pow_pos (norm_pos_iff.mpr (ha _)) _
  conv := convergence (g := fun x => f x - z) (expansion hn.1 hf z)

variable (hn : HasFabryGaps n) (ha : ∀ k, a k ≠ 0)
    (hf : ∀ x, HasSum (fun k => a k * x ^ n k) (f x))

/-- Uniform in the chosen target, including cancellation at degree zero. -/
theorem sparse {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ C : ℕ in atTop, ∀ z : ℂ,
    (((energy hn ha hf z).support C).card : ℝ) < δ * C := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hn.2.eventually (eventually_gt_atTop (3 / δ)))
  filter_upwards [eventually_ge_atTop (n (N+1))] with C hc
  let t := (range (C+1)).filter (fun i => n i ≤ C)
  have hm : N+1 ∈ t := mem_filter.mpr ⟨mem_range.mpr
    (Nat.lt_succ_of_le (le_trans (hn.1.id_le _) hc)),hc⟩
  let m := t.max' ⟨_,hm⟩
  have hmn : N+1 ≤ m := le_max' _ _ hm
  have hmc : n m ≤ C := (mem_filter.mp (max'_mem t ⟨_,hm⟩)).2
  have hpos : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hlarge := (div_lt_div_iff₀ hδ hpos).mp (hN m (by omega))
  intro z
  have sub : (energy hn ha hf z).support C ⊆ insert 0 ((range (m+1)).image n) := by
    intro i hi
    obtain ⟨hi,hp⟩ := (energy hn ha hf z).mem_support.mp hi
    by_cases hz : i = 0
    · exact mem_insert.mpr (Or.inl hz)
    have hh : ∃ k, n k = i := by
      by_contra he
      simp [energy, coeff, Function.extend_apply' _ _ _ he, hz] at hp
    obtain ⟨k,rfl⟩ := hh
    have hk : k ∈ t := mem_filter.mpr ⟨mem_range.mpr
      (Nat.lt_succ_of_le (le_trans (hn.1.id_le _) hi)), hi⟩
    exact mem_insert_of_mem (mem_image_of_mem n (mem_range.mpr
      (Nat.lt_succ_of_le (show k ≤ m from le_max' _ _ hk))))
  have hcard : ((energy hn ha hf z).support C).card ≤ m+1+1 :=
    (card_le_card sub).trans ((card_insert_le _ _).trans
      (Nat.add_le_add_right (card_image_le.trans (card_range _).le) 1))
  have hc' : (((energy hn ha hf z).support C).card : ℝ) ≤ (m:ℝ)+1+1 := by exact_mod_cast hcard
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  have hmc' : (n m : ℝ) ≤ C := by exact_mod_cast hmc
  nlinarith [mul_le_mul_of_nonneg_left hmc' hδ.le]


/-- The full harmonic charge is o(C), uniformly over target values. -/
theorem sublinear {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ C : ℕ in atTop, ∀ z : ℂ,
    ∑' q, (energy hn ha hf z).Bsq C q < δ * C := by
  filter_upwards [sparse hn ha hf (show 0 < δ / 10 by positivity)] with C h z
  exact ((energy hn ha hf z).budget C).2.trans_lt (by linarith [h z])

/-- A true half-energy cut arbitrarily far out, with small full harmonic
budget. Every sufficiently large degree cutoff works for a fixed target. -/
theorem half_energy_budget (z : ℂ) (a₀ : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ C : ℕ in atTop, ∃ u ≥ a₀,
      2 * (energy hn ha hf z).lowEnergy C u = Series.E (energy hn ha hf z).w u ∧
      0 < Series.E (energy hn ha hf z).w u ∧
      ∑' q, (energy hn ha hf z).Bsq C q < δ * C := by
  filter_upwards [(energy hn ha hf z).medians a₀, sublinear hn ha hf hδ] with C hm hb
  obtain ⟨u,hu,he⟩ := hm
  exact ⟨u,hu,he,(energy hn ha hf z).pos u,hb z⟩

theorem exceptional {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∀ᶠ C : ℕ in atTop, ∀ z : ℂ, ∀ Q : Finset ℕ,
      (∀ q ∈ Q, ε^2 ≤ (energy hn ha hf z).Bsq C q) → (Q.card : ℝ) < δ * C := by
  filter_upwards [sublinear hn ha hf (show 0 < δ * ε^2 by positivity)] with C hc z Q hQ
  let e := energy hn ha hf z
  have h : (Q.card : ℝ) * ε^2 ≤ ∑' q, e.Bsq C q := by
    simpa using (sum_le_sum hQ).trans ((e.budget C).1.sum_le_tsum Q
      (fun q _ => tsum_nonneg (e.term_nn C q)))
  apply lt_of_mul_lt_mul_right _ (sq_nonneg ε)
  exact h.trans_lt ((hc z).trans_eq (by ring))

end Fabry

namespace Energy
/-- Fraction of true energy above the cut. -/
def high (e : Energy) (C : ℕ) (u : ℝ) :=
  1 - e.lowEnergy C u / Series.E e.w u

/-- A finite spectral witness at one radius. The coefficient g n tests harmonic
n+1. Its derivative cost is normalized by the pressure. The residual allowance
η can include a truncation error. Existence of such tests is not assumed in
the transport estimates. -/
def Test (e : Energy) (C q : ℕ) (K η h : ℝ) : Prop :=
  C < q ∧ ∃ (u : ℝ) (t : Finset ℕ) (g : ℕ → ℝ),
    e.high C u ≤ h ∧
    2 * ∑ n ∈ t, (((n:ℝ)+1) * g n)^2 ≤ K^2 ∧
    1 - η ≤ (∑ n ∈ t, e.A C ((n+1)*q) u * g n) + 2 * e.high C u * K

/-- The test bound even allows each harmonic its own log-radius. -/
theorem pairing (e : Energy) (C q : ℕ) (t : Finset ℕ) (g v : ℕ → ℝ) :
    (∑ n ∈ t, e.A C ((n+1)*q) (v n) * g n)^2 ≤
      e.Bsq C q * ∑ n ∈ t, (((n:ℝ)+1) * g n)^2 := by
  let b (n : ℕ) := e.A C ((n+1)*q) (v n) / ((n:ℝ)+1)
  have eq (n : ℕ) : e.A C ((n+1)*q) (v n) * g n = b n * (((n:ℝ)+1) * g n) := by
    unfold b
    field_simp
  have bound : ∑ n ∈ t, (b n)^2 ≤ e.Bsq C q := by
    refine le_trans ?_ ((e.term_summable C q).sum_le_tsum t (fun n _ => e.term_nn C q n))
    refine sum_le_sum fun n _ => ?_
    unfold b
    rw [div_pow]
    exact div_le_div_of_nonneg_right (e.A_le C _ _) (sq_nonneg _)
  rw [sum_congr rfl (fun n _ => eq n)]
  exact (sum_mul_sq_le_sq_mul_sq t b (fun n => ((n:ℝ)+1) * g n)).trans
    (mul_le_mul_of_nonneg_right bound (sum_nonneg fun _ _ => sq_nonneg _))

lemma test_charge {e : Energy} {C q : ℕ} {K η h : ℝ} (hK : 0 < K)
    (hgap : 0 < (1-η)/K - 2*h) (ht : e.Test C q K η h) :
    (Real.sqrt 2 * ((1-η)/K - 2*h))^2 ≤ e.Bsq C q := by
  obtain ⟨_,u,t,g,hu,hcost,ht⟩ := ht
  have hp := e.pairing C q t g (fun _ => u)
  have nn : 0 ≤ e.Bsq C q := tsum_nonneg (e.term_nn C q)
  have lower : ((1-η)/K - 2*h) * K ≤ ∑ n ∈ t, e.A C ((n+1)*q) u * g n := by
    rw [sub_mul, div_mul_cancel₀ _ hK.ne']
    nlinarith [mul_le_mul_of_nonneg_right hu hK.le]
  have sq := pow_le_pow_left₀ (mul_pos hgap hK).le lower 2
  have upper := mul_le_mul_of_nonneg_left hcost nn
  apply le_of_mul_le_mul_right _ (pow_pos hK 2)
  rw [mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  linarith only [sq, hp, upper]
end Energy

namespace Fabry
variable {n : ℕ → ℕ} {a : ℕ → ℂ} {f : ℂ → ℂ}
    (hn : HasFabryGaps n) (ha : ∀ k, a k ≠ 0)
    (hf : ∀ x, HasSum (fun k => a k * x ^ n k) (f x))

theorem few_tests {K η h δ : ℝ} (hK : 0 < K)
    (hgap : 0 < (1-η)/K - 2*h) (hδ : 0 < δ) :
    ∀ᶠ C : ℕ in atTop, ∀ z : ℂ, ∀ Q : Finset ℕ,
      (∀ q ∈ Q, (energy hn ha hf z).Test C q K η h) → (Q.card : ℝ) < δ * C := by
  filter_upwards [exceptional hn ha hf hδ
    (show 0 < Real.sqrt 2 * ((1-η)/K - 2*h) by positivity)] with C hc z Q ht
  exact hc z Q fun q hq => Energy.test_charge hK hgap (ht q hq)

/-- Conditional endgame. The finite-fiber extraction hypothesis is OPEN. -/
theorem infinite_of_extraction (z : ℂ)
    (extract : {x : ℂ | f x = z}.Finite →
      ∃ K η h δ : ℝ, 0 < K ∧ 0 < (1-η)/K - 2*h ∧ 0 < δ ∧
        ∃ᶠ C : ℕ in atTop, ∃ Q : Finset ℕ, δ * C ≤ (Q.card : ℝ) ∧
          ∀ q ∈ Q, (energy hn ha hf z).Test C q K η h) :
    {x : ℂ | f x = z}.Infinite := by
  intro hfin
  obtain ⟨K,η,h,δ,hK,hgap,hδ,hfreq⟩ := extract hfin
  obtain ⟨C, ⟨Q,hQ,ht⟩, hsmall⟩ :=
    (hfreq.and_eventually (few_tests hn ha hf hK hgap hδ)).exists
  exact (hsmall z Q ht).not_ge hQ

end Fabry
end Erdos517.CutTransport
