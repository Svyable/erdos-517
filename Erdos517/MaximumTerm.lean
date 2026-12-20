module
public import Erdos517.Significant
public import Erdos517.LowerOrder

public section
noncomputable section
open Real Filter Topology
namespace Erdos517.Significant

structure Level (a : ℕ → ℂ) (U : ℝ) where
  t : ℝ
  m : ℕ
  pos : 0 < m
  nz : a m ≠ 0
  att : log ‖a m‖ + m*t = U
  top : ∀ j : ℕ, ‖a j‖ * exp (j*t) ≤ exp U

variable {a : ℕ → ℂ} {F : ℂ → ℂ}

lemma terms (hf : ∀ z, HasSum (fun j => a j * z^j) (F z)) (t : ℝ) :
    Tendsto (fun j : ℕ => ‖a j‖ * exp (j*t)) atTop (𝓝 0) := by
  simpa only [norm_zero, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (exp_pos _),
    exp_nat_mul] using (hf (exp t : ℂ)).summable.tendsto_atTop_zero.norm

theorem level_exists (hf : ∀ z, HasSum (fun j => a j * z^j) (F z))
    (ne : ∃ m > 0, a m ≠ 0) {U : ℝ} (hU : ‖a 0‖ ≤ exp U) :
    Nonempty (Level a U) := by
  classical
  let q := fun j : ℕ => (U - log ‖a j‖) / j
  have iff' (j : ℕ) (hp : 0 < j) (nz : a j ≠ 0) (t : ℝ) :
      ‖a j‖ * exp (j*t) ≤ exp U ↔ t ≤ q j := by
    have p : (0:ℝ) < j := by exact_mod_cast hp
    have z := norm_pos_iff.mpr nz
    rw [← log_le_iff_le_exp (mul_pos z (exp_pos _)), log_mul z.ne' (exp_pos _).ne',
      log_exp, show q j = (U-log ‖a j‖)/j from rfl, le_div_iff₀ p]
    constructor <;> intro h <;> linarith
  obtain ⟨i,hi,ai⟩ := ne
  obtain ⟨N,hN⟩ := eventually_atTop.1 ((terms hf (q i)).eventually (ge_mem_nhds (exp_pos U)))
  let S := (Finset.range (N+i+1)).filter (fun j => 0 < j ∧ a j ≠ 0)
  have mem : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hi,ai⟩
  obtain ⟨m,hm,low⟩ := Finset.exists_min_image S q ⟨i,mem⟩
  obtain ⟨mp,mz⟩ := (Finset.mem_filter.mp hm).2
  refine ⟨⟨q m,m,mp,mz,?_,?_⟩⟩
  · have p : (m:ℝ) ≠ 0 := by exact_mod_cast mp.ne'
    unfold q
    rw [mul_div_cancel₀ _ p]; ring
  · intro j
    by_cases j0 : j = 0
    · simpa [j0] using hU
    by_cases z : a j = 0
    · simpa [z] using (exp_pos U).le
    have jp : 0 < j := Nat.pos_of_ne_zero j0
    rw [iff' j jp z]
    by_cases lt : j < N+i+1
    · exact low _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr lt,jp,z⟩)
    exact (low i mem).trans ((iff' j jp z _).mp (hN j (by omega)))

lemma level_escape (hf : ∀ z, HasSum (fun j => a j * z^j) (F z))
    {U : ℕ → ℝ} (hu : Tendsto U atTop atTop) (T : ∀ i, Level a (U i)) :
    Tendsto (fun i => (T i).t) atTop atTop := by
  refine tendsto_atTop.2 fun b => ?_
  obtain ⟨M,hM⟩ := (terms hf b).bddAbove_range
  filter_upwards [(Real.tendsto_exp_atTop.comp hu).eventually (eventually_gt_atTop M)] with i hi
  by_contra! h
  let e := T i
  have u : exp (U i) = ‖a e.m‖ * exp (e.m*e.t) := by
    simpa only [exp_add, exp_log (norm_pos_iff.mpr e.nz)] using (congrArg exp e.att).symm
  apply (show M < exp (U i) from hi).not_ge
  rw [u]
  exact (mul_le_mul_of_nonneg_left (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left h.le (Nat.cast_nonneg _))) (norm_nonneg _)).trans
    (hM (Set.mem_range_self e.m))

lemma inner {U : ℝ} (T : Level a U) (hf : ∀ z, HasSum (fun j => a j * z^j) (F z))
    {z : ℂ} (hz : ‖z‖ ≤ exp T.t / 2) : ‖F z‖ ≤ exp U * (1-(1/2:ℝ))⁻¹ := by
  refine (hf z).norm_le_of_bounded ((hasSum_geometric_of_lt_one
    (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)).mul_left (exp U)) ?_
  intro j
  rw [norm_mul, norm_pow]
  have h := T.top j
  rw [exp_nat_mul] at h
  calc
    _ ≤ ‖a j‖ * (exp T.t / 2)^j :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hz _) (norm_nonneg _)
    _ = ‖a j‖ * exp T.t ^ j * (1/2)^j := by rw [div_eq_mul_one_div, mul_pow, mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_right h (by positivity)

#print axioms level_exists
#print axioms level_escape

lemma slow {n : ℕ → ℕ} {b : ℕ → ℂ} {f : ℂ → ℂ} (hn : HasFabryGaps n)
    (ha : ∀ i, b i ≠ 0) (hf : ∀ z, HasSum (fun i => b i * z^n i) (f z))
    {w : ℂ} (fin : {x | f x = w}.Finite)
    {U : ℕ → ℝ} (hu : Tendsto U atTop atTop)
    (T : ∀ i, Level (fejerCoeff n b w) (U i)) {p : ℝ} (hp : 0 < p) :
    ∀ᶠ i in atTop, p*(T i).t < log (U i) := by
  by_contra bad
  apply erdos_517.variants.finite_lower_order hn ha hf _ w fin
  refine ⟨4*p,by positivity,?_⟩
  intro R
  have h := hasSum_fejerCoeff hn.1.injective hf w
  have lim := level_escape h hu T
  have lim' : Tendsto (fun i => exp ((T i).t/2)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (lim.atTop_div_const (by norm_num : (0:ℝ)<2))
  obtain ⟨i,hi,hr,hR,hu'⟩ := ((not_eventually.mp bad).and_eventually
    ((lim'.eventually (eventually_ge_atTop 2)).and
      ((lim'.eventually (eventually_ge_atTop R)).and (hu.eventually (eventually_ge_atTop (‖w‖+5)))))).exists
  let r := exp ((T i).t/2)
  change 2 ≤ r at hr
  have up : 0 < U i := by linarith [norm_nonneg w]
  have u2 : U i * U i ≤ r ^ (4*p) := by
    unfold r
    rw [← exp_mul, show (T i).t/2 * (4*p) = p*(T i).t+p*(T i).t by ring, exp_add]
    have u := (Real.log_le_iff_le_exp up).mp (le_of_not_gt hi)
    exact mul_self_le_mul_self up.le u
  refine ⟨r,by linarith,hR,?_⟩
  intro z hz
  have rr : exp (T i).t = r*r := by unfold r; rw [← exp_add]; ring_nf
  have aux := inner (T i) h (z := z) (by rw [rr,hz]; nlinarith)
  have wle : ‖w‖ ≤ exp (U i) := by linarith [Real.add_one_le_exp (U i)]
  have q : U i + 3 ≤ r ^ (4*p) := by nlinarith [norm_nonneg w]
  refine le_trans ?_ (exp_le_exp.mpr q)
  rw [exp_add]
  norm_num at aux
  nlinarith [norm_sub_norm_le (f z) w, Real.add_one_le_exp 3, exp_pos (U i)]

lemma compare {U V : ℝ} (A : Level a U) (B : Level a V) :
    A.m * (B.t-A.t) ≤ V-U ∧ V-U ≤ B.m * (B.t-A.t) := by
  have f := (log_le_iff_le_exp (mul_pos (norm_pos_iff.mpr A.nz) (exp_pos _))).mpr (B.top A.m)
  have g := (log_le_iff_le_exp (mul_pos (norm_pos_iff.mpr B.nz) (exp_pos _))).mpr (A.top B.m)
  rw [log_mul (norm_pos_iff.mpr A.nz).ne' (exp_pos _).ne', log_exp] at f
  rw [log_mul (norm_pos_iff.mpr B.nz).ne' (exp_pos _).ne', log_exp] at g
  constructor <;> linarith [A.att,B.att]

#print axioms slow
end Erdos517.Significant
