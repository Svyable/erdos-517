module
public import Erdos517.Biernacki
public import Mathlib.Analysis.Complex.Harmonic.MeanValue
public import Mathlib.Analysis.Complex.BorelCaratheodory

public section
noncomputable section
open Polynomial Real Metric InnerProductSpace
namespace Erdos517.Significant

def cost (m j : ℕ) := -log (1 - (m:ℝ)/j)

/-- Elimination on a polynomial already dilated to the unit circle. -/
theorem charge (Q : ℂ[X]) {m : ℕ} (hm : Q.coeff m ≠ 0) :
    log ‖Q.coeff m‖ ≤ Q.logMahlerMeasure +
      ∑ j ∈ Q.support.filter (m < ·), cost m j := by
  have hmem := Polynomial.mem_support_iff.mpr hm
  have hQ : Q ≠ 0 := by intro e; simp [e] at hm
  have hdeg := Polynomial.le_natDegree_of_ne_zero hm
  rcases hdeg.eq_or_lt with e|lt
  · have z : Q.support.filter (m < ·) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro j hj
      obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp hj
      exact h₂.not_ge ((Polynomial.le_natDegree_of_ne_zero (Polynomial.mem_support_iff.mp h₁)).trans e.ge)
    rw [z, Finset.sum_empty, add_zero, logMahlerMeasure_eq_log_MahlerMeasure]
    apply Real.log_le_log (norm_pos_iff.mpr hm)
    rw [e]
    exact leadingCoeff_le_mahlerMeasure Q
  have step := mahlerMeasure_ge_of_contraction elimination_contraction Q m lt hm
  have pos : ∀ j ∈ Q.support.filter (m < ·), 0 < 1 - (m:ℝ)/j := by
    intro j hj
    have h := (Finset.mem_filter.mp hj).2
    have hj0 : 0 < (j:ℝ) := by exact_mod_cast (show 0 < j by omega)
    exact sub_pos.mpr ((div_lt_one hj0).mpr (by exact_mod_cast h))
  have hp := Finset.prod_pos pos
  have he := Real.log_le_log (mul_pos (norm_pos_iff.mpr hm) hp) step
  rw [Real.log_mul (norm_pos_iff.mpr hm).ne' hp.ne',
    Real.log_prod (fun j hj => (pos j hj).ne')] at he
  simp only [cost, Finset.sum_neg_distrib, logMahlerMeasure_eq_log_MahlerMeasure]
  linarith

/-- Compare against the same entire exponential, bypassing root counting. -/
theorem average_bound (Q : ℂ[X]) (g : ℂ → ℂ) (hg : Differentiable ℂ g)
    (b : ℝ) (nz : ∀ z : ℂ, ‖z‖ = 1 → Q.eval z ≠ 0)
    (h : ∀ z : ℂ, ‖z‖ = 1 → ‖Q.eval z‖ ≤ exp (b + (g z).re)) :
    Q.logMahlerMeasure ≤ b + (g 0).re := by
  let G := fun z => Complex.exp (b + g z)
  have hd : Differentiable ℂ G := (hg.const_add _).cexp
  have hh : HarmonicOnNhd (fun z => log ‖G z‖) (closedBall (0:ℂ) |(1:ℝ)|) := by
    intro z _
    exact (hd.analyticAt z).harmonicAt_log_norm (Complex.exp_ne_zero _)
  have av := hh.circleAverage_eq
  have qint : CircleIntegrable (fun z => log ‖Q.eval z‖) 0 1 := by
    exact (analyticOnNhd_id.aeval_polynomial Q).meromorphicOn.circleIntegrable_log_norm
  have gint : CircleIntegrable (fun z => log ‖G z‖) 0 1 :=
    (hh.continuousOn.mono sphere_subset_closedBall).circleIntegrable'
  have eq (z : ℂ) : ‖G z‖ = exp (b + (g z).re) := by
    simp [G, Complex.norm_exp]
  rw [logMahlerMeasure_def]
  rw [eq, log_exp] at av
  rw [← av]
  refine circleAverage_mono qint gint ?_
  intro z hz
  have hz' : ‖z‖ = 1 := by simpa [mem_sphere_zero_iff_norm] using hz
  exact Real.log_le_log (norm_pos_iff.mpr (nz z hz')) ((h z hz').trans_eq (eq z).symm)


/-- The second circle controls the bottom of the first circle.
This is a fixed-radius estimate, with no regularity assumption on growth. -/
theorem floor_bound {g : ℂ → ℂ} (hg : Differentiable ℂ g)
    {R M : ℝ} (hr : 1 < R) (hm : 0 < M)
    (hu : ∀ z : ℂ, ‖z‖ = R → (g z).re ≤ M)
    {z : ℂ} (hz : ‖z‖ = 1) :
    -(2*M + ‖g 0‖*(R+1))/(R-1) ≤ (g z).re := by
  have hr0 : 0 < R := by linarith
  have maps : Set.MapsTo g (ball (0 : ℂ) R) {w | w.re ≤ M} := by
    intro x hx
    change (g x).re ≤ M
    apply exp_le_exp.mp
    rw [← Complex.norm_exp]
    refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
      hg.cexp.diffContOnCl (fun y hy => ?_) (subset_closure hx)
    rw [frontier_ball (0 : ℂ) hr0.ne', mem_sphere_zero_iff_norm] at hy
    rw [Complex.norm_exp]
    exact exp_le_exp.mpr (hu y hy)
  have h := Complex.borelCaratheodory hm hg.differentiableOn maps hr0
    (show z ∈ ball (0 : ℂ) R by rw [mem_ball_zero_iff, hz]; exact hr)
  rw [hz, mul_one, ← add_div] at h
  rw [neg_div]
  exact (neg_le_neg h).trans (neg_le_of_abs_le (Complex.abs_re_le_norm _))

def sectionPoly (a : ℕ → ℂ) (S : Finset ℕ) : ℂ[X] :=
  ∑ j ∈ S, C (a j) * X^j

lemma section_coeff (a : ℕ → ℂ) (S : Finset ℕ) (j : ℕ) :
    (sectionPoly a S).coeff j = if j ∈ S then a j else 0 := by
  rw [sectionPoly, Polynomial.finsetSum_coeff]
  simp

lemma approximation {a : ℕ → ℂ} {S : Finset ℕ} {F : ℂ → ℂ}
    (hf : ∀ z, HasSum (fun j => a j * z^j) (F z))
    {v : ℕ → ℝ} {V : ℝ} (hv : HasSum v V) (hn : ∀ j, 0 ≤ v j)
    (he : ∀ j ∉ S, ‖a j‖ ≤ v j) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖F z - (sectionPoly a S).eval z‖ ≤ V := by
  have hp : HasSum (fun j => if j ∈ S then a j * z^j else 0) ((sectionPoly a S).eval z) := by
    rw [sectionPoly, Polynomial.eval_finsetSum]
    convert hasSum_sum_of_ne_finset_zero (L := SummationFilter.unconditional ℕ) (s := S)
      (f := fun j => if j ∈ S then a j * z^j else 0) (fun j hj => ite_eq_right hj) using 1
    exact Finset.sum_congr rfl fun j hj => by simp [hj]
  refine ((hf z).sub hp).norm_le_of_bounded hv ?_
  intro j
  by_cases h : j ∈ S
  · simpa [h] using hn j
  · simpa [h, norm_mul, norm_pow, hz] using he j h

/-- Prune any set of coefficients. A summable majorant for the discarded
terms and a real-part bound one circle out suffice for the sharp cost. -/
theorem selective_charge {a : ℕ → ℂ} {S : Finset ℕ} {P g : ℂ → ℂ}
    (hf : ∀ z, HasSum (fun j => a j * z^j) (P z * Complex.exp (g z)))
    (hg : Differentiable ℂ g) {R M B : ℝ} (hr : 1 < R) (hm : 0 < M)
    (hu : ∀ z : ℂ, ‖z‖ = R → (g z).re ≤ M)
    (hb : ∀ z : ℂ, ‖z‖ = 1 → 1 ≤ ‖P z‖ ∧ ‖P z‖ + 1 ≤ exp B)
    {v : ℕ → ℝ} {V : ℝ} (hv : HasSum v V) (hn : ∀ j, 0 ≤ v j)
    (he : ∀ j ∉ S, ‖a j‖ ≤ v j)
    (tiny : V < exp (-(2*M + ‖g 0‖*(R+1))/(R-1)))
    {m : ℕ} (hmem : m ∈ S) (ha : a m ≠ 0) :
    log ‖a m‖ ≤ B + (g 0).re + ∑ j ∈ S.filter (m < ·), cost m j := by
  let Q := sectionPoly a S
  have good : ∀ z : ℂ, ‖z‖ = 1 → Q.eval z ≠ 0 ∧ ‖Q.eval z‖ ≤ exp (B + (g z).re) := by
    intro z hz
    have h := approximation hf hv hn he hz
    have w := h.trans_lt (tiny.trans_le (exp_le_exp.mpr (floor_bound hg hr hm hu hz)))
    obtain ⟨lo,hi⟩ := hb z hz
    constructor
    · intro ez
      change (sectionPoly a S).eval z = 0 at ez
      rw [ez, sub_zero, norm_mul, Complex.norm_exp] at w
      exact w.not_ge (le_mul_of_one_le_left (exp_pos _).le lo)
    · have t := norm_sub_le (P z * Complex.exp (g z)) (P z * Complex.exp (g z) - Q.eval z)
      rw [sub_sub_cancel, norm_mul, Complex.norm_exp] at t
      rw [exp_add]
      refine t.trans ((add_le_add le_rfl w.le).trans ?_)
      rw [← add_one_mul]
      exact mul_le_mul_of_nonneg_right hi (exp_pos _).le
  have upper := average_bound Q g hg B (fun z hz => (good z hz).1) (fun z hz => (good z hz).2)
  have eq : Q.coeff m = a m := by simp [Q, section_coeff, hmem]
  have low := charge Q (m := m) (by rw [eq]; exact ha)
  rw [eq] at low
  refine low.trans (add_le_add upper (Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_))
  · intro j hj
    obtain ⟨hj,lt⟩ := Finset.mem_filter.mp hj
    refine Finset.mem_filter.mpr ⟨?_, lt⟩
    by_contra out
    exact Polynomial.mem_support_iff.mp hj (by simp [Q, section_coeff, out])
  · intro j hj _
    have lt := (Finset.mem_filter.mp hj).2
    have jp : 0 < (j:ℝ) := by exact_mod_cast (show 0 < j by omega)
    have hlt : (m:ℝ)/j < 1 := (div_lt_one jp).mpr (by exact_mod_cast lt)
    exact neg_nonneg.mpr (Real.log_nonpos (by linarith) (sub_le_self _ (by positivity)))

#print axioms selective_charge

/-- One selected dilation. The tail degrees are the retained significant
coefficients. All magnitudes and the upper bound refer to that same circle. -/
structure Tag (E : ℕ → Prop) where
  a : ℕ → ℂ
  P : ℂ → ℂ
  g : ℂ → ℂ
  S : Finset ℕ
  m : ℕ
  R : ℝ
  M : ℝ
  B : ℝ
  v : ℕ → ℝ
  V : ℝ
  series : ∀ z, HasSum (fun j => a j * z^j) (P z * Complex.exp (g z))
  hol : Differentiable ℂ g
  outer : 1 < R
  cap : 0 < M
  ceiling : ∀ z : ℂ, ‖z‖ = R → (g z).re ≤ M
  poly : ∀ z : ℂ, ‖z‖ = 1 → 1 ≤ ‖P z‖ ∧ ‖P z‖ + 1 ≤ exp B
  conv : HasSum v V
  nn : ∀ j, 0 ≤ v j
  tail : ∀ j ∉ S, ‖a j‖ ≤ v j
  small : V < exp (-(2*M + ‖g 0‖*(R+1))/(R-1))
  mem : m ∈ S
  pos : 0 < m
  ne : a m ≠ 0
  keep : ∀ j ∈ S, m < j → E j

variable {E : ℕ → Prop}

def Tag.upper (t : Tag E) := t.S.filter (t.m < ·)
def Tag.gain (t : Tag E) := (log ‖t.a t.m‖ - (t.B + (t.g 0).re)) / t.m
@[expose] def weight (j : ℕ) : ℝ := max 1 (log (log j))

lemma Tag.gain_le (t : Tag E) :
    t.gain ≤ ∑ j ∈ t.upper, cost t.m j / t.m := by
  have h := selective_charge t.series t.hol t.outer t.cap t.ceiling t.poly t.conv
    t.nn t.tail t.small t.mem t.ne
  rw [← Finset.sum_div]
  exact div_le_div_of_nonneg_right (sub_le_iff_le_add'.mpr h) (Nat.cast_nonneg _)

lemma far_cost {m j : ℕ} (hm : 0 < m) (hj : 2*m ≤ j) :
    cost m j / m ≤ 2 / (j:ℝ) := by
  have m0 : (0:ℝ) < m := by exact_mod_cast hm
  have j0 : (0:ℝ) < j := by exact_mod_cast (show 0 < j by omega)
  have a : 0 ≤ (m:ℝ)/j := by positivity
  have b : (m:ℝ)/j ≤ 1/2 := by
    rw [div_le_div_iff₀ j0 (by norm_num : (0:ℝ)<2)]
    have c : (2:ℝ)*m ≤ j := by exact_mod_cast hj
    linarith
  rw [div_le_iff₀ m0]
  unfold cost
  refine (neg_log_one_sub_le a b).trans ?_
  rw [show (2:ℝ)/j*m = 2*(m/j) by ring]
  nlinarith

def Tag.near (t : Tag E) := t.upper.filter (fun j => j < 2*t.m)
def Tag.far (t : Tag E) := t.upper.filter (fun j => ¬ j < 2*t.m)
def Tag.loss (t : Tag E) :=
  ∑ j ∈ t.near, max 0 (cost t.m j / t.m - 10 * weight j / j)

lemma Tag.net_le (t : Tag E) :
    t.gain - t.loss ≤ (∑ j ∈ t.near, 10 * weight j / j) +
      ∑ j ∈ t.far, 2 / (j:ℝ) := by
  have h := t.gain_le
  rw [← Finset.sum_filter_add_sum_filter_not t.upper (fun j => j < 2*t.m)] at h
  apply sub_le_iff_le_add'.mpr
  refine h.trans ?_
  rw [← add_assoc, Tag.loss, ← Finset.sum_add_distrib]
  apply add_le_add
  · exact Finset.sum_le_sum fun j _ => sub_le_iff_le_add.mp (le_max_right _ _)
  · exact Finset.sum_le_sum fun j hj => far_cost t.pos (le_of_not_gt (Finset.mem_filter.mp hj).2)

lemma exchange (I : Finset ℕ) (s : ℕ → Finset ℕ) (w : ℕ → ℝ)
    (J : Finset ℕ) (sub : ∀ i ∈ I, s i ⊆ J) :
    ∑ i ∈ I, ∑ j ∈ s i, w j =
      ∑ j ∈ J, ((I.filter (fun i => j ∈ s i)).card : ℝ) * w j := by
  calc
    _ = ∑ i ∈ I, ∑ j ∈ J, if j ∈ s i then w j else 0 := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr (sub i hi)]
    _ = _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]

/-- Global charging. The geometric selection hypotheses refer only to
degrees. The use of a common analytic exponential is inside each Tag. -/
theorem weighted_divergence [DecidablePred E] (T : ℕ → Tag E)
    (many : ∀ C : ℝ, ∃ I : Finset ℕ, C < ∑ i ∈ I, ((T i).gain - (T i).loss))
    (near : ∀ (I : Finset ℕ) j, (I.filter (fun i => j ∈ (T i).near)).card ≤ 2)
    (far : ∀ (I : Finset ℕ) j,
      ((I.filter (fun i => j ∈ (T i).far)).card : ℝ) ≤ 100 * weight j) :
    ¬ Summable (fun j => if E j then weight j / (j:ℝ) else 0) := by
  intro hs
  have pos (j : ℕ) : 0 ≤ weight j := le_trans zero_le_one (le_max_left _ _)
  obtain ⟨I, big⟩ := many (220 * ∑' j, if E j then weight j / (j:ℝ) else 0)
  let J := I.biUnion (fun i => (T i).upper)
  have sub : ∀ i ∈ I, (T i).upper ⊆ J := fun i hi => Finset.subset_biUnion_of_mem (fun z => (T z).upper) hi
  have h := Finset.sum_le_sum (s := I) (fun i _ => (T i).net_le)
  rw [Finset.sum_add_distrib,
    exchange I (fun i => (T i).near) _ J (fun i hi => (Finset.filter_subset _ _).trans (sub i hi)),
    exchange I (fun i => (T i).far) _ J (fun i hi => (Finset.filter_subset _ _).trans (sub i hi)),
    ← Finset.sum_add_distrib] at h
  apply big.not_ge
  refine h.trans (le_trans ?_ (mul_le_mul_of_nonneg_left
    (hs.sum_le_tsum J (fun j _ => by split; exact div_nonneg (pos j) (Nat.cast_nonneg _); exact le_rfl))
    (by norm_num : (0:ℝ) ≤ 220)))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj => ?_
  obtain ⟨i, _, hu⟩ := Finset.mem_biUnion.mp hj
  obtain ⟨hm, ht⟩ := Finset.mem_filter.mp hu
  rw [ite_eq_left ((T i).keep j hm ht)]
  have n : ((I.filter (fun i => j ∈ (T i).near)).card : ℝ) ≤ 2 := by exact_mod_cast near I j
  refine (add_le_add (mul_le_mul_of_nonneg_right n (div_nonneg
    (mul_nonneg (by norm_num) (pos j)) (Nat.cast_nonneg _)))
    (mul_le_mul_of_nonneg_right (far I j) (by positivity))).trans ?_
  exact le_of_eq (by ring)

#print axioms weighted_divergence

lemma spread (s : Finset ℕ) {b : ℝ} (hb : 1 ≤ b)
    (h : ∀ i ∈ s, ∀ k ∈ s, i ≤ k → (k:ℝ) - i + 1 ≤ b) : (s.card : ℝ) ≤ b := by
  rcases s.eq_empty_or_nonempty with rfl|ne
  · simp only [Finset.card_empty, Nat.cast_zero]; linarith
  let i := s.min' ne
  let k := s.max' ne
  have hi : i ∈ s := s.min'_mem ne
  have hk : k ∈ s := s.max'_mem ne
  have ik : i ≤ k := s.min'_le _ hk
  have sub : s ⊆ Finset.Icc i k :=
    fun j hj => Finset.mem_Icc.mpr ⟨s.min'_le _ hj, s.le_max' _ hj⟩
  have n := Finset.card_le_card sub
  rw [Nat.card_Icc] at n
  have u : (s.card:ℝ) + i ≤ k + 1 := by exact_mod_cast (show s.card + i ≤ k + 1 by omega)
  calc
    (s.card : ℝ) ≤ (k : ℝ) - (i : ℝ) + 1 := by linarith only [u]
    _ ≤ b := h i hi k hk ik

theorem divergent_of_spaced [DecidablePred E] (T : ℕ → Tag E)
    (many : ∀ C : ℝ, ∃ I : Finset ℕ, C < ∑ i ∈ I, ((T i).gain - (T i).loss))
    (space : ∀ i k : ℕ, i ≤ k →
      (k:ℝ)-i < log (T k).m - log (T i).m + 1)
    (window : ∀ i (j : ℕ), j ∈ (T i).upper → log j ≤ log (T i).m + 40 * weight j) :
    ¬ Summable (fun j => if E j then weight j / (j:ℝ) else 0) := by
  apply weighted_divergence T many
  · intro I j
    let J := I.filter (fun i => j ∈ (T i).near)
    have e : (J.card:ℝ) ≤ 2 := by
      apply spread J (by norm_num)
      intro i hi k hk ik
      have u := (Finset.mem_filter.mp (Finset.mem_filter.mp hi).2).2
      have v := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hk).2).1).2
      have a : (0:ℝ) < (T i).m := by exact_mod_cast (T i).pos
      have b : (0:ℝ) < (T k).m := by exact_mod_cast (T k).pos
      have lt : ((T k).m : ℝ) < 2 * (T i).m := by exact_mod_cast (v.trans u)
      have ll := Real.log_lt_log b lt
      rw [Real.log_mul (by norm_num) a.ne'] at ll
      have l : log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
      have bb : (k:ℝ) < (i:ℝ)+2 := by linarith [space i k ik]
      have cc : k < i+2 := by exact_mod_cast bb
      have dd : (k:ℝ) ≤ (i:ℝ)+1 := by exact_mod_cast (show k ≤ i+1 by omega)
      linarith
    exact_mod_cast e
  · intro I j
    have w : 1 ≤ weight j := le_max_left _ _
    apply spread _ (by linarith)
    intro i hi k hk ik
    have ui := (Finset.mem_filter.mp (Finset.mem_filter.mp hi).2).1
    have uk := (Finset.mem_filter.mp (Finset.mem_filter.mp hk).2).1
    have lt : ((T k).m:ℝ) < j := by exact_mod_cast (Finset.mem_filter.mp uk).2
    have b : (0:ℝ) < (T k).m := by exact_mod_cast (T k).pos
    linarith [space i k ik, window i j ui, Real.log_lt_log b lt]

#print axioms divergent_of_spaced

lemma cost_eq {m j : ℕ} (lt : m < j) :
    cost m j = log ((j:ℝ)/(j-m)) := by
  have p : (0:ℝ) < j := by exact_mod_cast (show 0 < j by omega)
  have v : (m:ℝ) < j := by exact_mod_cast lt
  rw [cost, show 1-(m:ℝ)/j = ((j:ℝ)-m)/j by field_simp,
    ← Real.log_inv, inv_div]

lemma loss_bound (t : Tag E) (large : 1 ≤ log t.m) :
    t.loss ≤ 2 / log t.m ^ 3 := by
  let m := t.m
  let l := log (m:ℝ)
  change 1 ≤ l at large
  have l0 : 0 < l := by linarith
  have mp : (0:ℝ) < m := by exact_mod_cast t.pos
  let N := ⌊(m:ℝ) / l^4⌋₊
  let bad := t.near.filter (fun j => j ≤ m+N)
  have card : bad.card ≤ N := by
    have sub : bad ⊆ Finset.Ioc m (m+N) := by
      intro j hj
      obtain ⟨u, v⟩ := Finset.mem_filter.mp hj
      exact Finset.mem_Ioc.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp u).1).2, v⟩
    simpa using Finset.card_le_card sub
  let err := fun j : ℕ => max 0 (cost m j / m - 10 * weight j / j)
  have one (j : ℕ) (hj : j ∈ t.near) : err j ≤ if j ≤ m+N then 2*l/m else 0 := by
    obtain ⟨h₁, h₂⟩ := Finset.mem_filter.mp hj
    have h : m < j := (Finset.mem_filter.mp h₁).2
    have j0 : (0:ℝ) < j := by exact_mod_cast (show 0 < j by omega)
    have gap : 1 ≤ (j:ℝ)-m := by
      have : (m:ℝ)+1 ≤ j := by exact_mod_cast (show m+1 ≤ j by omega)
      linarith
    have j2 : (j:ℝ) < 2*m := by exact_mod_cast h₂
    have w : 1 ≤ weight j := le_max_left _ _
    have gp : 0 < (j:ℝ)-m := by linarith
    have log2 : log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
    unfold err
    rw [cost_eq h]
    split
    next small =>
      have hlog := Real.log_le_log (div_pos j0 gp)
        ((div_le_self j0.le gap).trans j2.le)
      rw [log_mul (by norm_num) mp.ne'] at hlog
      have lw : 0 ≤ 10 * weight j / j := div_nonneg (by linarith) j0.le
      refine max_le (by positivity) ((sub_le_self _ lw).trans ?_)
      exact div_le_div_of_nonneg_right (by unfold l at *; linarith) mp.le
    next big =>
      have gn : (m:ℝ)/l^4 < (j:ℝ)-m := by
        have a := Nat.lt_floor_add_one ((m:ℝ)/l^4)
        have b : (m:ℝ) + ((N:ℝ)+1) ≤ j := by
          exact_mod_cast (show m+(N+1) ≤ j by omega)
        change (m:ℝ)/l^4 < (N:ℝ)+1 at a
        linarith
      have hdiv : (j:ℝ)/(j-m) ≤ 2*l^4 := by
        rw [div_le_iff₀ gp]
        have aa := (div_lt_iff₀ (by positivity : (0:ℝ)<l^4)).mp gn
        nlinarith
      have hlog := Real.log_le_log (div_pos j0 gp) hdiv
      rw [log_mul (by norm_num) (by positivity), log_pow, Nat.cast_ofNat] at hlog
      have le : log l ≤ weight j :=
        (Real.log_le_log l0 (Real.log_le_log mp (by exact_mod_cast h.le))).trans (le_max_right _ _)
      refine max_le le_rfl (sub_nonpos.mpr ?_)
      rw [div_le_div_iff₀ mp j0]
      calc
        _ ≤ 5 * weight j * j := mul_le_mul_of_nonneg_right (by linarith) j0.le
        _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left j2.le (show 0 ≤ weight j by linarith)]
  change (∑ j ∈ t.near, err j) ≤ 2 / l ^ 3
  refine (Finset.sum_le_sum one).trans ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have nle : (bad.card:ℝ) ≤ (m:ℝ)/l^4 :=
    (Nat.cast_le.mpr card).trans (Nat.floor_le (by positivity))
  refine (mul_le_mul_of_nonneg_right nle (by positivity : 0 ≤ 2*l/m)).trans ?_
  exact le_of_eq (by field_simp)

#print axioms loss_bound

open Filter

/-- Threshold on the actual, undilated coefficients. -/
@[expose] def Large (a : ℕ → ℂ) (ε : ℝ) (j : ℕ) : Prop :=
  3 ≤ j ∧ exp (-ε * j * log j) ≤ ‖a j‖

/-- Consequence of the geometric selection of admissible circles. This
statement exposes the selection requirement rather than assuming a charge
inequality on the target set. -/
theorem large_coefficient_obstruction (a : ℕ → ℂ) (ε : ℝ)
    [DecidablePred (Large a ε)] (T : ℕ → Tag (Large a ε))
    (big : ∀ i, 1 ≤ log (T i).m)
    (many : ∀ C : ℝ, ∃ I : Finset ℕ, C < ∑ i ∈ I, ((T i).gain - 2 / log (T i).m ^ 3))
    (space : ∀ i k : ℕ, i ≤ k →
      (k:ℝ)-i < log (T k).m - log (T i).m + 1)
    (window : ∀ i (j : ℕ), j ∈ (T i).upper → log j ≤ log (T i).m + 40 * weight j) :
    ¬ Summable (fun j => if Large a ε j then log (log j) / (j:ℝ) else 0) := by
  intro h
  refine divergent_of_spaced T ?_ space window ?_
  swap
  · refine (summable_congr_atTop ?_).mp h
    have lim : Tendsto (fun j : ℕ => log (log j)) atTop atTop :=
      Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    filter_upwards [lim.eventually (eventually_ge_atTop 1)] with j hj
    simp only [weight, max_eq_right (show 1 ≤ log (log j) from hj)]
  · intro C
    obtain ⟨I,hI⟩ := many C
    exact ⟨I, hI.trans_le (Finset.sum_le_sum fun i _ =>
      sub_le_sub_left (loss_bound (T i) (big i)) _)⟩

#print axioms large_coefficient_obstruction

/-- Data at one log-radius of the original series. No condition on the
large-set sum or the number of large coefficients occurs here. -/
structure Circle (a : ℕ → ℂ) (P g : ℂ → ℂ) (ε : ℝ) where
  t : ℝ
  h : ℝ
  K : ℝ
  U : ℝ
  M : ℝ
  B : ℝ
  m : ℕ
  N : ℕ
  pos : 0 < h
  mp : 3 ≤ m
  nz : a m ≠ 0
  le : m ≤ N
  maximum : ∀ j : ℕ, ‖a j‖ * exp ((t+2*h)*j) ≤ exp U
  low : K ≤ (ε * log m - t - h) * m
  kp : 0 ≤ K
  high : K + U ≤ h * N
  cap : 0 < M
  boundary : ∀ z : ℂ, ‖z‖ = exp h → (g (exp t * z)).re ≤ M
  factor : ∀ z : ℂ, ‖z‖ = 1 → 1 ≤ ‖P (exp t * z)‖ ∧ ‖P (exp t * z)‖ + 1 ≤ exp B
  room : exp (-K) * (1-exp (-h))⁻¹ <
    exp (-(2*M + ‖g 0‖*(exp h+1))/(exp h-1))

namespace Circle
variable {a : ℕ → ℂ} {P g : ℂ → ℂ} {ε : ℝ} [DecidablePred (Large a ε)]
    (c : Circle a P g ε)

def kept := (Finset.range (c.N+1)).filter (fun j => j ≤ c.m ∨ Large a ε j)
def coeff (j : ℕ) := a j * (exp c.t : ℂ)^j

theorem discarded (ep : 0 < ε) (j : ℕ) (out : j ∉ c.kept) :
    ‖c.coeff j‖ ≤ exp (-c.K) * exp (-c.h)^j := by
  rw [coeff, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (exp_pos _), ← exp_nat_mul, ← exp_nat_mul, ← exp_add]
  by_cases hi : c.N < j
  · have b := c.maximum j
    have d : c.K + c.U ≤ c.h * (j:ℝ) :=
      c.high.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hi.le) c.pos.le)
    calc
      _ = (‖a j‖ * exp ((c.t+2*c.h)*j)) * exp (-(2*c.h*j)) := by
        rw [mul_assoc, ← exp_add]; ring_nf
      _ ≤ exp c.U * exp (-(2*c.h*j)) := mul_le_mul_of_nonneg_right b (exp_pos _).le
      _ ≤ _ := by rw [← exp_add]; exact exp_le_exp.mpr (by linarith)
  · have no : ¬(j ≤ c.m ∨ Large a ε j) :=
      fun h => out (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),h⟩)
    have lt : c.m < j := lt_of_not_ge (fun h => no (.inl h))
    have m0 : (0:ℝ) < c.m := by exact_mod_cast (show 0 < c.m by have := c.mp; omega)
    have mj : (c.m:ℝ) ≤ j := by exact_mod_cast lt.le
    have sm : ‖a j‖ ≤ exp (-ε * j * log j) :=
      le_of_not_ge (fun h => no (.inr ⟨c.mp.trans lt.le,h⟩))
    have np : 0 ≤ ε * log c.m - c.t - c.h :=
      nonneg_of_mul_nonneg_left (c.kp.trans c.low) m0
    have lm := mul_le_mul_of_nonneg_left (log_le_log m0 mj) ep.le
    have u : c.K ≤ (ε * log j - c.t - c.h)*j :=
      c.low.trans (mul_le_mul (by linarith) mj m0.le (by linarith))
    refine (mul_le_mul_of_nonneg_right sm (exp_pos _).le).trans ?_
    rw [← exp_add]
    exact exp_le_exp.mpr (by linarith)

def tag (ep : 0 < ε)
    (hf : ∀ z, HasSum (fun j => a j * z^j) (P z * Complex.exp (g z)))
    (hg : Differentiable ℂ g) : Tag (Large a ε) where
  a := c.coeff
  P := fun z => P (exp c.t * z)
  g := fun z => g (exp c.t * z)
  S := c.kept
  m := c.m
  R := exp c.h
  M := c.M
  B := c.B
  v := fun j => exp (-c.K) * exp (-c.h)^j
  V := exp (-c.K) * (1-exp (-c.h))⁻¹
  series z := by simpa only [coeff, mul_pow, mul_assoc] using hf (exp c.t * z)
  hol := hg.comp (differentiable_const _ |>.mul differentiable_id)
  outer := one_lt_exp_iff.mpr c.pos
  cap := c.cap
  ceiling := c.boundary
  poly := c.factor
  conv := (hasSum_geometric_of_lt_one (exp_pos _).le
    (exp_lt_one_iff.mpr (neg_neg_of_pos c.pos))).mul_left _
  nn j := by positivity
  tail := c.discarded ep
  small := by simpa using c.room
  mem := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le c.le), .inl le_rfl⟩
  pos := lt_of_lt_of_le (by decide : 0 < 3) c.mp
  ne := mul_ne_zero c.nz (pow_ne_zero _ (by exact_mod_cast (exp_pos c.t).ne'))
  keep j hj lt := (Finset.mem_filter.mp hj).2.resolve_left lt.not_ge

end Circle

/-- Same series and same entire logarithm at all radii. -/
theorem significant_of_circles {a : ℕ → ℂ} {P g : ℂ → ℂ} {ε : ℝ}
    [DecidablePred (Large a ε)] (ep : 0 < ε)
    (hf : ∀ z, HasSum (fun j => a j * z^j) (P z * Complex.exp (g z)))
    (hg : Differentiable ℂ g) (c : ℕ → Circle a P g ε)
    (big : ∀ i, 1 ≤ log (c i).m)
    (many : ∀ C : ℝ, ∃ I : Finset ℕ, C < ∑ i ∈ I,
      ((log ‖a (c i).m‖ + (c i).m * (c i).t - ((c i).B + (g 0).re)) / (c i).m -
        2 / log (c i).m ^ 3))
    (space : ∀ i k : ℕ, i ≤ k → (k:ℝ)-i < log (c k).m - log (c i).m + 1)
    (window : ∀ i, log (c i).N ≤ log (c i).m + 40 * weight (c i).m) :
    ¬ Summable (fun j => if Large a ε j then log (log j) / (j:ℝ) else 0) := by
  refine large_coefficient_obstruction a ε (fun i => (c i).tag ep hf hg) big ?_ space ?_
  · intro C
    obtain ⟨I,hI⟩ := many C
    refine ⟨I,hI.trans_le (Finset.sum_le_sum fun i _ => ?_)⟩
    simp only [Tag.gain, Circle.tag, Circle.coeff, norm_mul, norm_pow, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (exp_pos _), mul_zero,
      log_mul (norm_pos_iff.mpr (c i).nz).ne' (pow_pos (exp_pos _) _).ne', log_pow, log_exp,
      le_refl]
  · intro i j hj
    obtain ⟨hs, lt⟩ := Finset.mem_filter.mp hj
    change j ∈ (c i).kept at hs
    change (c i).m < j at lt
    have jp : j ≤ (c i).N := Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp hs).1)
    have m0 : (0:ℝ) < (c i).m := by
      exact_mod_cast (show 0 < (c i).m by have := (c i).mp; omega)
    have mj : ((c i).m:ℝ) ≤ j := by exact_mod_cast lt.le
    have w : weight (c i).m ≤ weight j :=
      max_le_max le_rfl (log_le_log (lt_of_lt_of_le zero_lt_one (big i)) (log_le_log m0 mj))
    exact (log_le_log (m0.trans_le mj) (by exact_mod_cast jp : (j:ℝ) ≤ (c i).N)).trans
      ((window i).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left w (by norm_num))))

#print axioms significant_of_circles
end Erdos517.Significant
