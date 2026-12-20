module
public import Erdos517.PruningCircle
public section
noncomputable section
open Real Filter Finset Polynomial
namespace Erdos517.Significant

lemma poly_bound (P : ℂ[X]) {t U : ℝ} (tp : 1 ≤ t)
    (bp : log (1 + ∑ i ∈ range (P.natDegree+1), ‖P.coeff i‖) ≤ U/8)
    (dp : 8*((P.natDegree:ℝ)+1)*t ≤ U)
    (z : ℂ) (hz : ‖z‖ = exp t) : ‖P.eval z‖ + 1 ≤ exp (U/4) := by
  let B := 1 + ∑ i ∈ range (P.natDegree+1), ‖P.coeff i‖
  have hs : 1 ≤ exp t := one_le_exp_iff.mpr (by linarith)
  refine le_trans (b := B * (exp t)^P.natDegree) ?_ ?_
  · unfold B
    rw [eval_eq_sum_range, add_mul, sum_mul, one_mul, add_comm _ (1:ℝ)]
    refine add_le_add (one_le_pow₀ hs) ((norm_sum_le _ _).trans (sum_le_sum fun i hi => ?_))
    rw [norm_mul, norm_pow, hz]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hs (Nat.le_of_lt_succ (mem_range.mp hi))) (norm_nonneg _)
  · have b : 0 < B := by unfold B; positivity
    rw [← exp_nat_mul, ← exp_log b, ← exp_add, exp_le_exp]
    change log B ≤ U/8 at bp
    linarith

lemma initial {a : ℕ → ℂ} {U C : ℝ} (A : Level a (C*2^(0:ℕ))) (T : Level a U)
    (cp : 1 ≤ C) (large : 2*C ≤ U) (_tp : 1 ≤ T.t) (late : -A.t ≤ T.t)
    (small : 8*T.t ≤ log U) :
    U ≤ 4*T.m*T.t ∧ log U ≤ 2*log T.m := by
  have mp : (0:ℝ) < T.m := by exact_mod_cast T.pos
  have v : U ≤ 4*T.m*T.t := by have e := (compare A T).2; norm_num at e; nlinarith
  refine ⟨v,?_⟩
  have le : 4*T.t ≤ exp (log U/2) := by linarith [add_one_le_exp (log U/2)]
  have w : exp (log U/2) ≤ T.m := by
    apply le_of_mul_le_mul_right _ (exp_pos (log U/2))
    rw [← exp_add, add_halves, exp_log (by linarith : 0 < U)]
    nlinarith
  linarith [(le_log_iff_exp_le mp).mpr w]

lemma width {i U m t L δ ε : ℝ} (ip : 1 ≤ i) (il : i ≤ 4*L) (_lp : 512 ≤ L)
    (iu : 4*i^2 ≤ U) (mp : 0 < m) (tp : 1 ≤ t)
    (tiny : 2000*t ≤ L) (tiny' : 2000*t ≤ ε*L)
    (base : U ≤ 4*m*t) (d1 : (i^2)⁻¹ ≤ δ) (d2 : m*δ ≤ U)
    (d3 : U ≤ 4*m*δ) :
    let h := min 1 (δ/2)
    0 < h ∧ h ≤ 1 ∧ 2 ≤ U*h ∧ 1 ≤ h*(32*L^2) ∧ U/h ≤ m*L ∧
      100*(U/h) ≤ (ε*L-t-h)*m ∧ m*h ≤ U ∧ 2*h ≤ δ := by
  intro h
  have ii : 0 < i := by linarith
  have dp : 0 < δ := lt_of_lt_of_le (by positivity) d1
  have hp : 0 < h := lt_min one_pos (by positivity)
  have hh : h ≤ 1 := min_le_left _ _
  have hd : h ≤ δ/2 := min_le_right _ _
  have v : 1 ≤ 2*h*i^2 := by
    have d := (inv_le_iff_one_le_mul₀ (by positivity : 0 < i^2)).mp d1
    unfold h; rcases min_choice (1:ℝ) (δ/2) with e|e <;> rw [e] <;> nlinarith
  have b : U/h ≤ m*(8+4*t) := by
    rw [div_le_iff₀ hp]
    unfold h
    rcases min_choice (1:ℝ) (δ/2) with e|e <;> rw [e]
    · nlinarith
    · nlinarith [mul_pos (mul_pos mp (show 0 < t by linarith)) dp]
  refine ⟨hp,hh,?_,?_,b.trans (mul_le_mul_of_nonneg_left (by linarith) mp.le),?_,?_,by linarith⟩
  · nlinarith [mul_le_mul_of_nonneg_right iu hp.le]
  · nlinarith [mul_le_mul_of_nonneg_left (show i^2 ≤ 16*L^2 by nlinarith) hp.le]
  · linarith [mul_le_mul_of_nonneg_right (show 100*(8+4*t) ≤ ε*L-t-h by linarith) mp.le]
  · nlinarith

set_option maxHeartbeats 1600000 in
theorem from_levels {a : ℕ → ℂ} {P : ℂ[X]} {g : ℂ → ℂ} {ε C : ℝ}
    [DecidablePred (Large a ε)] (ep : 0 < ε)
    (hf : ∀ z, HasSum (fun j => a j * z^j) (P.eval z * Complex.exp (g z)))
    (hg : Differentiable ℂ g)
    (lo : ∃ R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → 1 ≤ ‖P.eval z‖)
    (cp : 1 ≤ C) (T : ∀ i : ℕ, Level a (C*2^i))
    (slow' : ∀ p : ℝ, 0 < p → ∀ᶠ i in atTop, p*(T i).t < log (C*2^i)) :
    ¬ Summable (fun j => if Large a ε j then log (log j) / (j:ℝ) else 0) := by
  let U := fun i : ℕ => C*2^i
  let t := fun i => (T i).t
  let m := fun i => (T i).m
  let L := fun i => log (m i)
  let δ := fun i => t (i+1) - t i
  have c0 : 0 < C := by linarith
  have up (i) : 0 < U i := by unfold U; positivity
  have mp (i) : (0:ℝ) < m i := by exact_mod_cast (T i).pos
  have step (i) : U (i+1) = 2*U i := by unfold U; rw [pow_succ]; ring
  have adj (i) : m i * δ i ≤ U i ∧ U i ≤ m (i+1) * δ i := by
    have e : U (i+1) - U i = U i := by rw [step];ring
    simpa only [e] using (show m i * δ i ≤ U (i+1) - U i ∧ U (i+1) - U i ≤ m (i+1) * δ i from
      compare (T i) (T (i+1)))
  have inc : StrictMono t := by
    apply strictMono_nat_of_lt_succ
    intro i
    exact sub_pos.mp (pos_of_mul_pos_right ((up i).trans_le (adj i).2) (mp _).le)
  have hu : Tendsto U atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).const_mul_atTop c0
  have ht : Tendsto t atTop atTop := level_escape hf hu T
  have init : ∀ᶠ i in atTop, U i ≤ 4*m i*t i ∧ log (U i) ≤ 2*L i := by
    filter_upwards [hu.eventually (eventually_ge_atTop (2*C)), ht.eventually (eventually_ge_atTop 1),
      ht.eventually (eventually_ge_atTop (-t 0)), slow' 8 (by norm_num)] with i x y z s
    exact initial (T 0) (T i) cp x y z s.le
  have hl : Tendsto L atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [init, (Real.tendsto_log_atTop.comp hu).eventually (eventually_ge_atTop (2*b))] with i v w
    change 2*b ≤ log (U i) at w
    linarith [v.2]
  have grow (i : ℕ) (hi : 10 ≤ i) : 4*(i:ℝ)^2 ≤ U i := by
    induction i, hi using Nat.le_induction with
    | base => unfold U; norm_num; linarith
    | succ i hi ih =>
      have h : (10:ℝ) ≤ i := by exact_mod_cast hi
      rw [step, Nat.cast_succ]; nlinarith
  obtain ⟨R,lower⟩ := lo
  let B := 1 + ∑ i ∈ range (P.natDegree+1), ‖P.coeff i‖
  let ok := fun i => ∃ c : Circle a P.eval g ε, c.m = m i ∧
    log c.N ≤ log c.m + 40*weight c.m ∧
    U i/c.m ≤ 4*((log ‖a c.m‖ + c.m*c.t - (c.B + (g 0).re))/c.m - 2/log c.m^3)
  have late : ∀ᶠ i in atTop, 512 ≤ L i ∧ (((i:ℝ)^2)⁻¹ ≤ δ i → δ (i-1) ≤ 2*δ i → ok i) := by
    filter_upwards [eventually_ge_atTop 10,init,hl.eventually (eventually_ge_atTop 512),
      ht.eventually (eventually_ge_atTop 1),
      (tendsto_exp_atTop.comp ht).eventually (eventually_ge_atTop R),
      hu.eventually (eventually_ge_atTop (4*‖g 0‖)),hu.eventually (eventually_ge_atTop (8*log B)),
      slow' 4000 (by norm_num),slow' (4000/ε) (by positivity),
      slow' (8*((P.natDegree:ℝ)+1)) (by positivity)] with i hi iv big tp rt gu bu sm sm' deg
    refine ⟨big,?_⟩
    intro d1 d2
    have ip : (10:ℝ) ≤ i := by exact_mod_cast hi
    have iu := grow i hi
    have il : (i:ℝ) ≤ 4*L i := by
      have lu : log (U i) ≤ 2*L i := iv.2
      unfold U at lu
      rw [log_mul c0.ne' (by positivity), log_pow] at lu
      nlinarith [log_nonneg cp, log_two.1]
    have d3 : U i ≤ 4*m i*δ i := by
      have e : i-1+1 = i := by omega
      have v := (adj (i-1)).2
      have u := step (i-1)
      rw [e] at v u
      nlinarith [mp i]
    change 4000*t i < log (U i) at sm
    change 4000/ε*t i < log (U i) at sm'
    rw [div_mul_eq_mul_div, div_lt_iff₀ ep] at sm'
    have tiny' : 2000*t i ≤ ε*L i := by
      linarith [mul_le_mul_of_nonneg_right iv.2 ep.le]
    obtain ⟨hp,hh,hu',inv,cap,low,le,small⟩ := width (by linarith : (1:ℝ) ≤ i) il big iu
      (mp i) tp (by linarith [iv.2]) tiny' iv.1 d1 (adj i).1 d3
    refine make_circle hf (T i) (by change 1 ≤ U i; nlinarith) (by change ‖g 0‖ ≤ U i/4; linarith)
      hp hh hu' big inv cap low le ?_ ?_ ?_
    · intro j
      have b := (T (i+1)).top j
      change _ ≤ exp (U (i+1)) at b
      rw [step] at b
      refine le_trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (norm_nonneg _)) b
      rw [mul_comm _ (j:ℝ)]
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg j)
      exact le_sub_iff_add_le'.mp small
    · intro z hz
      exact lower z (le_trans rt hz)
    · apply poly_bound P tp
      · change log B ≤ U i/8; linarith
      · exact deg.le.trans (by linarith [log_le_sub_one_of_pos (up i)] : log (U i) ≤ U i)
  obtain ⟨K,hK⟩ := eventually_atTop.1 late
  let good := fun i => K ≤ i ∧ ((i:ℝ)^2)⁻¹ ≤ δ i ∧ δ (i-1) ≤ 2*δ i
  obtain ⟨r,gr,space,mass⟩ := thin m δ good hl (fun i => (T i).pos) C c0
    (fun i _ => (le_div_iff₀ (mp i)).mpr (by rw [mul_comm]; exact (adj i).1))
    (good_levels t ht inc K)
  have pick (i : ℕ) : ok (r i) := (hK _ (gr i).1).2 (gr i).2.1 (gr i).2.2
  unfold ok at pick
  choose c eq win gain using pick
  apply significant_of_circles ep hf hg c _ _ _ win
  · intro i
    rw [eq]; exact le_trans (by norm_num) (hK _ (gr i).1).1
  · intro A
    obtain ⟨I,v⟩ := mass (4*A)
    refine ⟨I,?_⟩
    apply lt_of_mul_lt_mul_left _ (by norm_num : (0:ℝ) ≤ 4)
    rw [Finset.mul_sum]
    refine v.trans_le (sum_le_sum fun i _ => ?_)
    have e := gain i
    conv at e => lhs; rw [eq]
    exact e
  · intro i k hik
    rw [eq,eq]; exact space i k hik

open scoped Classical in
/-- Every finite fiber forces nonsummable logarithmic weight on coefficients
at least j^(-εj), for each positive ε. No chosen radii enter the hypotheses. -/
theorem finite_forces_large {n : ℕ → ℕ} {b : ℕ → ℂ} {f : ℂ → ℂ}
    (hn : HasFabryGaps n) (ha : ∀ i, b i ≠ 0)
    (hf : ∀ z, HasSum (fun i => b i * z^n i) (f z))
    {w : ℂ} (fin : {x | f x = w}.Finite) {ε : ℝ} (ep : 0 < ε) :
    ¬ Summable (fun j => if Large (fejerCoeff n b w) ε j then log (log j) / (j:ℝ) else 0) := by
  let a := fejerCoeff n b w
  have hs := hasSum_fejerCoeff hn.1.injective hf w
  have h1 : 0 < n 1 := hn.1.id_le 1
  have nz : a (n 1) ≠ 0 := by
    unfold a
    rw [fejerCoeff_at_n hn.1.injective 1 h1.ne']
    exact ha 1
  have ne : ∃ z, (fun z => f z - w) z ≠ 0 := by
    by_contra! H
    have eq : (fun z => f z - w) = fun _ => (0:ℂ) := funext H
    have e := taylorCoeff_fejer hn.1.injective hf w (n 1)
    rw [eq, Polya.taylorCoeff, iteratedDeriv_const, ite_eq_right h1.ne', mul_zero] at e
    exact nz e.symm
  have ff : {z | (fun z => f z - w) z = 0}.Finite := by simpa [sub_eq_zero] using fin
  obtain ⟨P,g,hg,lo,eq⟩ := Polya.exists_poly_mul_exp (Polya.differentiable_of_hasSum hs) ne ff
  let C := 1 + ‖a 0‖
  have cp : 1 ≤ C := by unfold C; simp
  have c0 : 0 < C := by linarith
  have hu : Tendsto (fun i : ℕ => C*2^i) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).const_mul_atTop c0
  have levels (i : ℕ) : Nonempty (Level a (C*2^i)) := by
    refine level_exists hs ⟨n 1,h1,nz⟩ ?_
    have v := le_mul_of_one_le_right c0.le (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := i))
    change ‖a 0‖ ≤ exp (C*2^i)
    linarith [add_one_le_exp (C*2^i),show ‖a 0‖ ≤ C by unfold C; linarith]
  let T := fun i => Classical.choice (levels i)
  exact from_levels ep (fun z => by rw [← eq]; exact hs z) hg lo cp T
    (fun _ hp => slow hn ha hf fin hu T hp)

#print axioms from_levels
#print axioms finite_forces_large
end Erdos517.Significant
