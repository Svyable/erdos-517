import Erdos517.FabryEnergy
import Erdos517.LowerOrder

/-! The scalar pressure forced by a hypothetical finite fiber, and its
consequences for the location of spectral witnesses. -/
noncomputable section
open Filter Topology Finset Real
namespace Erdos517.CutTransport.Fabry
variable {n : ℕ → ℕ} {a : ℕ → ℂ} {f : ℂ → ℂ}
    (hn : HasFabryGaps n) (ha : ∀ k, a k ≠ 0)
    (hf : ∀ x, HasSum (fun k => a k * x ^ n k) (f x))

lemma inner_bound (z : ℂ) (u : ℝ) (x : ℂ) (hx : ‖x‖ ≤ exp u / 2) :
    ‖f x - z‖ ≤ 2 * (Series.E (energy hn ha hf z).w u + 1) := by
  let e := energy hn ha hf z
  have hg := (hasSum_geometric_of_lt_one (show (0:ℝ) ≤ 1/2 by norm_num)
    (by norm_num)).mul_left (Series.E e.w u + 1)
  rw [show 2 * (Series.E (energy hn ha hf z).w u + 1) =
      (Series.E e.w u + 1) * (1 - 1/2)⁻¹ by ring]
  refine (expansion hn.1 hf z x).norm_le_of_bounded hg ?_
  intro i
  have hi : Series.mass e.w u i ≤ Series.E e.w u := by
    simpa [Series.E] using (e.conv u).sum_le_tsum {i} (fun j _ => e.nn_mass u j)
  have sqi : (‖coeff n a z i‖ * exp u ^ i)^2 = Series.mass e.w u i := by
    change _ = ‖coeff n a z i‖ ^ 2 * exp (2 * i * u)
    rw [mul_pow, ← Real.exp_nat_mul, sq (exp _), ← exp_add]
    ring_nf
  have hi' : ‖coeff n a z i‖ * exp u ^ i ≤ Series.E e.w u + 1 := by
    nlinarith [sq_nonneg (‖coeff n a z i‖ * exp u ^ i - 1/2)]
  rw [norm_mul, norm_pow]
  calc
    _ ≤ ‖coeff n a z i‖ * (exp u / 2)^i :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hx _) (norm_nonneg _)
    _ = (‖coeff n a z i‖ * exp u ^ i) * (1/2)^i := by rw [div_eq_mul_one_div, mul_pow, mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_right hi' (by positivity)

/-- At every sufficiently large log-radius the logarithm of the actual
coefficient energy exceeds every prescribed power of the radius. -/
theorem scalar_pressure (z : ℂ) (fin : {x | f x = z}.Finite) {p : ℝ} (hp : 0 < p) :
    ∀ᶠ u : ℝ in atTop, exp (p*u) < log (Series.E (energy hn ha hf z).w u) := by
  let e := energy hn ha hf z
  by_contra h
  apply erdos_517.variants.finite_lower_order hn ha hf _ z fin
  refine ⟨2*(p+1), by positivity, ?_⟩
  intro R
  have ht : Tendsto (fun u : ℝ => exp (u/2)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_id.atTop_div_const (by norm_num : (0:ℝ)<2))
  have hh : ∃ᶠ u : ℝ in atTop, ¬ exp (p*u) < log (Series.E e.w u) := not_eventually.mp h
  obtain ⟨u,hu,hr,hr',hu'⟩ := (hh.and_eventually ((ht.eventually (eventually_ge_atTop R)).and
    ((ht.eventually (eventually_ge_atTop 2)).and (eventually_ge_atTop (‖z‖+6))))).exists
  let r := exp (u/2)
  change 2 ≤ r at hr'
  refine ⟨r,by linarith,hr,?_⟩
  intro x hx
  have hr2 : exp u = r*r := by unfold r; rw [← exp_add]; ring_nf
  have hb := inner_bound hn ha hf z u x (by rw [hx, hr2]; nlinarith)
  have he := (Real.log_le_iff_le_exp (e.pos u)).mp (le_of_not_gt hu)
  have h0 : 0 ≤ u := by linarith [norm_nonneg z]
  have h1 : 1 ≤ exp (p*u) := Real.one_le_exp (by positivity)
  have h2 : 1 ≤ exp (exp (p*u)) := Real.one_le_exp (exp_pos _).le
  have h3 : exp (p*u) + (‖z‖+5) ≤ r ^ (2*(p+1)) := by
    unfold r
    rw [← exp_mul, show u/2 * (2*(p+1)) = p*u + u by ring, exp_add]
    nlinarith [Real.add_one_le_exp u]
  have h4 := Real.exp_le_exp.mpr h3
  rw [exp_add] at h4
  have t := norm_add_le (f x - z) z
  rw [sub_add_cancel] at t
  change ‖f x - z‖ ≤ 2 * (Series.E e.w u + 1) at hb
  nlinarith [mul_le_mul_of_nonneg_left (Real.add_one_le_exp (‖z‖ + 5))
    (exp_pos (exp (p*u))).le, norm_nonneg z]


/-- A finite fiber would make the energy below every polynomial cutoff
doubly exponentially small as a fraction of the total, in log-radius. -/
theorem low_escape (z : ℂ) (fin : {x | f x = z}.Finite) {p : ℝ} (hp : 0 < p) :
    ∀ᶠ u : ℝ in atTop, ∀ C : ℕ, (C:ℝ) ≤ exp (p*u) →
      exp (exp (p*u)) * (energy hn ha hf z).lowEnergy C u <
        Series.E (energy hn ha hf z).w u := by
  let e := energy hn ha hf z
  let B := Series.E e.w 0
  have hb : 0 < B := e.pos 0
  filter_upwards [scalar_pressure hn ha hf z fin (show 0 < p+1 by positivity),
    eventually_ge_atTop (max 12 (log B))] with u hu hu' C hc
  have hu0 : 12 ≤ u := (le_max_left _ _).trans hu'
  have hbu : log B ≤ u := (le_max_right _ _).trans hu'
  have h0 : 0 ≤ u := by linarith
  have low : e.lowEnergy C u ≤ B * exp (2*C*u) := by
    have hsum : ∑ i ∈ range (C+1), Series.mass e.w 0 i ≤ B :=
      (e.conv 0).sum_le_tsum _ (fun i _ => e.nn_mass 0 i)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hsum (exp_pos _).le)
    rw [sum_mul]
    refine sum_le_sum fun i hi => ?_
    have hi' : (i : ℝ) ≤ C := by exact_mod_cast Nat.le_of_lt_succ (mem_range.mp hi)
    simp only [Series.mass, mul_zero, exp_zero, mul_one]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (by linarith) h0)) (e.nn i)
  have h1 : 1 ≤ exp (p*u) := one_le_exp (by positivity)
  have h2 : 3*u + 1 ≤ exp u := by
    rw [show exp u = exp (u/2) * exp (u/2) by rw [← exp_add]; ring_nf]
    nlinarith [Real.add_one_le_exp (u/2)]
  have key : exp (p*u) + (log B + 2*C*u) ≤ exp ((p+1)*u) := by
    rw [add_mul, one_mul, exp_add]
    linarith [mul_le_mul_of_nonneg_right hc h0, mul_le_mul_of_nonneg_right h1 h0,
      mul_le_mul_of_nonneg_left h2 (exp_pos (p*u)).le]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left low (exp_pos _).le) ?_
  have he := (Real.lt_log_iff_exp_lt (e.pos u)).mp (key.trans_lt hu)
  rw [exp_add, exp_add (log B), exp_log hb] at he
  exact he

/-- In particular any actual median at sufficiently large radius must lie
above the prescribed degree scale. -/
theorem median_escape (z : ℂ) (fin : {x | f x = z}.Finite) {p : ℝ} (hp : 0 < p) :
    ∀ᶠ u : ℝ in atTop, ∀ C : ℕ, 2 * (energy hn ha hf z).lowEnergy C u =
      Series.E (energy hn ha hf z).w u → exp (p*u) < C := by
  filter_upwards [low_escape hn ha hf z fin hp, eventually_ge_atTop 0] with u hu h0 C he
  by_contra! hc
  have h1 := one_le_exp (show 0 ≤ p*u by positivity)
  have h2 : 2 ≤ exp (exp (p*u)) := by linarith [Real.add_one_le_exp (exp (p*u))]
  have h3 := (energy hn ha hf z).pos u
  exact (hu C hc).not_ge (he ▸ (mul_le_mul_of_nonneg_right h2
    (show 0 ≤ (energy hn ha hf z).lowEnergy C u by linarith)))


end Erdos517.CutTransport.Fabry

namespace Erdos517.CutTransport.Energy
open SectionData
variable (e : Energy)

def band (C d : ℕ) := (e.fiber C d).image Prod.snd

lemma shape {C d : ℕ} {q : Pair} (hq : q ∈ e.fiber C d) :
    q.1 ≤ C ∧ C < q.2 ∧ q.2 = q.1 + d := by
  obtain ⟨h,hr,hg⟩ := mem_filter.mp hq
  have hi := (e.mem_support.mp (mem_product.mp h).1).1
  unfold gap at hg
  exact ⟨hi,hr,by omega⟩

lemma band_bounds {C d j : ℕ} (hj : j ∈ e.band C d) :
    C < j ∧ d ≤ j ∧ j ≤ C+d := by
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hj
  obtain ⟨h1,h2,h3⟩ := e.shape hq
  omega

lemma amplitude_band (C d : ℕ) (u : ℝ) :
    e.A C d u ^ 2 ≤ 4 * (e.lowEnergy C u / Series.E e.w u) *
      ((∑ j ∈ e.band C d, Series.mass e.w u j) / Series.E e.w u) := by
  let p (i : ℕ) := Series.mass e.w u i / Series.E e.w u
  have pn (i : ℕ) : 0 ≤ p i := div_nonneg (e.nn_mass u i) (e.pos u).le
  have h := sum_sq_le_sum_mul_sum_of_sq_le_mul (e.fiber C d)
    (r := fun q => Real.sqrt (Series.X e.w q u)) (f := fun q => p q.1) (g := fun q => p q.2)
    (fun q _ => pn _) (fun q _ => pn _) (fun q _ => by
      have nn : 0 ≤ Series.X e.w q u := mul_nonneg (pn q.1) (pn q.2)
      rw [Real.sq_sqrt nn]
      exact le_rfl)
  have hl : ∑ q ∈ e.fiber C d, p q.1 ≤ e.lowEnergy C u / Series.E e.w u := by
    have inj : Set.InjOn (fun x : Pair => x.1) (e.fiber C d : Set Pair) := by
      intro x hx y hy hxy
      dsimp at hxy
      exact Prod.ext hxy (by rw [(e.shape hx).2.2,(e.shape hy).2.2,hxy])
    rw [← sum_image (f := p) inj]
    have sub : (e.fiber C d).image Prod.fst ⊆ range (C+1) := by
      intro i hi
      obtain ⟨q,hq,rfl⟩ := mem_image.mp hi
      exact mem_range.mpr (Nat.lt_succ_of_le (e.shape hq).1)
    refine (sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => pn i)).trans_eq ?_
    simp only [p, lowEnergy, div_eq_mul_inv, sum_mul]
  have hr : ∑ q ∈ e.fiber C d, p q.2 =
      (∑ j ∈ e.band C d, Series.mass e.w u j) / Series.E e.w u := by
    have inj : Set.InjOn (fun x : Pair => x.2) (e.fiber C d : Set Pair) := by
      intro x hx y hy hxy
      dsimp at hxy
      have := (e.shape hx).2.2
      have := (e.shape hy).2.2
      exact Prod.ext (by omega) hxy
    rw [← sum_image (f := p) inj]
    simp only [band, p, div_eq_mul_inv, sum_mul]
  rw [A, mul_pow, show (2:ℝ)^2=4 by norm_num, mul_assoc]
  refine mul_le_mul_of_nonneg_left (h.trans ?_) (by norm_num)
  exact mul_le_mul hl hr.le (sum_nonneg fun _ _ => pn _)
    ((sum_nonneg fun _ _ => pn _).trans hl)

/-- With q above the cut the right endpoints of distinct harmonics occupy
disjoint intervals. They can collectively spend the actual tail only once. -/
theorem harmonic_square (C q : ℕ) (hq : C < q) (u : ℝ) (t : Finset ℕ) :
    ∑ n ∈ t, e.A C ((n+1)*q) u ^ 2 ≤ 4 * (1-e.high C u) * e.high C u := by
  let B (n : ℕ) := e.band C ((n+1)*q)
  have sep (i j : ℕ) (h : i < j) : C + (i+1)*q < (j+1)*q := by
    rw [Nat.succ_mul j]
    have := Nat.mul_le_mul_right q (show i+1 ≤ j from h)
    omega
  have hd : (↑t : Set ℕ).PairwiseDisjoint B := by
    intro i _ j _ hij
    apply disjoint_left.mpr
    intro k hi hj
    have hi' := e.band_bounds hi
    have hj' := e.band_bounds hj
    rcases lt_or_gt_of_ne hij with h|h
    · have := sep i j h
      omega
    · have := sep j i h
      omega
  have dd : Disjoint (range (C+1)) (t.biUnion B) := by
    apply disjoint_left.mpr
    intro k hk ht
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp ht
    exact (e.band_bounds hi).1.not_ge (Nat.le_of_lt_succ (mem_range.mp hk))
  have hsum := (e.conv u).sum_le_tsum (range (C+1) ∪ t.biUnion B) (fun i _ => e.nn_mass u i)
  rw [sum_union dd, sum_biUnion hd] at hsum
  change e.lowEnergy C u + _ ≤ Series.E e.w u at hsum
  have tail : (∑ n ∈ t, (∑ j ∈ B n, Series.mass e.w u j) / Series.E e.w u) ≤
      e.high C u := by
    simp only [div_eq_mul_inv, ← sum_mul]
    rw [← div_eq_mul_inv, high, le_sub_iff_add_le, ← add_div, div_le_iff₀ (e.pos u), one_mul, add_comm]
    exact hsum
  refine (sum_le_sum (fun n (_ : n ∈ t) => e.amplitude_band C ((n+1)*q) u)).trans ?_
  rw [← mul_sum, show 1 - e.high C u = e.lowEnergy C u / Series.E e.w u by unfold high; ring]
  exact mul_le_mul_of_nonneg_left tail (mul_nonneg (by norm_num)
    (div_nonneg (sum_nonneg fun _ _ => e.nn_mass u _) (e.pos u).le))


/-- A long harmonic list cannot hide the pressure at unbounded frequencies.
The cutoff L and squared amplitude threshold b depend only on the normalized
cost and slack, independently of the section, radius and modulus. -/
theorem bounded_witness {C q L : ℕ} {K η h b : ℝ}
    (hK : 0 < K) (hgap : 0 < 1 - η - 2*h*K) (hL : 0 < L) (hb : 0 < b)
    (small : ((L:ℝ)*b + 1/(L:ℝ)^2) * K^2 < 2*(1 - η - 2*h*K)^2)
    (ht : e.Test C q K η h) :
    ∃ u : ℝ, e.high C u ≤ h ∧ ∃ l : ℕ, 1 ≤ l ∧ l ≤ L ∧ b < e.A C (l*q) u ^ 2 := by
  obtain ⟨hq,u,t,g,hu,hcost,ht⟩ := ht
  refine ⟨u, hu, ?_⟩
  by_contra! bad
  let a (n : ℕ) := e.A C ((n+1)*q) u
  let w (n : ℕ) := a n / ((n:ℝ)+1)
  have mass : ∑ n ∈ t, (a n)^2 ≤ 1 := by
    refine (e.harmonic_square C q hq u t).trans ?_
    nlinarith [sq_nonneg (1-2*e.high C u)]
  have per (n : ℕ) : (w n)^2 ≤ (if n < L then b else 0) + (a n)^2 / (L:ℝ)^2 := by
    unfold w
    rw [div_pow]
    split
    · rename_i hn
      have hle : (a n)^2 ≤ b := bad (n+1) (by omega) hn
      have hd : 1 ≤ ((n:ℝ)+1)^2 := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
      exact le_add_of_le_of_nonneg ((div_le_self (sq_nonneg _) hd).trans hle) (by positivity)
    · rename_i hn
      rw [zero_add]
      have hd : (L:ℝ) ≤ (n:ℝ)+1 := by exact_mod_cast (show L ≤ n+1 by omega)
      exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
        (pow_le_pow_left₀ (by positivity) hd 2)
  have bound : ∑ n ∈ t, (w n)^2 ≤ (L:ℝ)*b + 1/(L:ℝ)^2 := by
    refine (sum_le_sum (fun n _ => per n)).trans ?_
    rw [sum_add_distrib, ← sum_filter]
    apply add_le_add
    · have sub : t.filter (· < L) ⊆ range L := fun i hi => mem_range.mpr (mem_filter.mp hi).2
      simpa using (sum_le_sum_of_subset_of_nonneg (f := fun _ => b) sub (fun _ _ _ => hb.le))
    · simpa only [div_eq_mul_inv, sum_mul] using div_le_div_of_nonneg_right mass
        (sq_nonneg (L:ℝ))
  have cs := sum_mul_sq_le_sq_mul_sq t w (fun n => ((n:ℝ)+1) * g n)
  have eq (n : ℕ) : w n * (((n:ℝ)+1) * g n) = e.A C ((n+1)*q) u * g n := by
    unfold w a
    field_simp
  rw [sum_congr rfl (fun n _ => eq n)] at cs
  have lo : 1 - η - 2*h*K ≤ ∑ n ∈ t, e.A C ((n+1)*q) u * g n := by
    nlinarith [mul_le_mul_of_nonneg_right hu hK.le]
  have sq := pow_le_pow_left₀ hgap.le lo 2
  have hi := mul_le_mul bound hcost (by positivity) (by positivity)
  linarith only [sq, cs, hi, small]


lemma large_forces_split {C d : ℕ} (hd : C < d) (u : ℝ) :
    e.A C d u ^ 2 ≤ 4 * (e.lowEnergy C u / Series.E e.w u) ∧
    e.A C d u ^ 2 ≤ 4 * e.high C u := by
  have h := e.harmonic_square C d hd u {0}
  simp only [sum_singleton, zero_add, one_mul] at h
  constructor
  · unfold high at h
    nlinarith [sq_nonneg (e.lowEnergy C u / Series.E e.w u)]
  · nlinarith [sq_nonneg (e.high C u)]

/-- Uniform on the entire inward half-line, even when the constant term
has vanished. Compare both tails to a fixed nonzero coefficient. -/
theorem inward (U : ℝ) {b : ℝ} (hb : 0 < b) :
    ∀ᶠ C : ℕ in atTop, ∀ u ≤ U, 4 * e.high C u < b := by
  obtain ⟨j,_,hj⟩ := e.tail 0
  have hjp : 0 < Series.mass e.w U j := mul_pos hj (exp_pos _)
  have ht : Tendsto (fun C => e.lowEnergy C U) atTop (𝓝 (Series.E e.w U)) :=
    (e.conv U).hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  filter_upwards [eventually_ge_atTop j, ht.eventually (lt_mem_nhds
    (show Series.E e.w U - b * Series.mass e.w U j / 4 < Series.E e.w U by
      exact sub_lt_self _ (by positivity)))] with C hc h u hu
  let r := exp (2*j*(u-U))
  have hr : 0 < r := exp_pos _
  have eq (i : ℕ) : Series.mass e.w u i =
      Series.mass e.w U i * exp (2*i*(u-U)) := by
    unfold Series.mass
    rw [mul_assoc (e.w i), ← exp_add]
    ring_nf
  have he : Series.mass e.w U j * r ≤ Series.E e.w u := by
    change Series.mass e.w U j * exp (2*j*(u-U)) ≤ _
    rw [← eq]
    simpa [Series.E] using (e.conv u).sum_le_tsum {j} (fun i _ => e.nn_mass u i)
  have tail : Series.E e.w u - e.lowEnergy C u ≤
      (Series.E e.w U - e.lowEnergy C U) * r := by
    have sum (v : ℝ) := (e.conv v).hasSum.tendsto_sum_nat.sub_const (e.lowEnergy C v)
    refine le_of_tendsto_of_tendsto (sum u) ((sum U).mul_const r) ?_
    filter_upwards [eventually_ge_atTop (C+1)] with N hN
    change (∑ i ∈ range N, Series.mass e.w u i) - e.lowEnergy C u ≤
      ((∑ i ∈ range N, Series.mass e.w U i) - e.lowEnergy C U) * r
    unfold lowEnergy
    rw [← sum_sdiff_eq_sub (range_mono hN), ← sum_sdiff_eq_sub (range_mono hN), sum_mul]
    refine sum_le_sum fun i hi => ?_
    have hi' := (mem_sdiff.mp hi).2
    have hji : (j:ℝ) ≤ i := by
      simp only [mem_range] at hi'
      exact_mod_cast (show j ≤ i by omega)
    rw [eq i]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr
      (mul_le_mul_of_nonpos_right (by linarith) (sub_nonpos.mpr hu))) (e.nn_mass U i)
  have hh := mul_lt_mul_of_pos_right
    (show 4*(Series.E e.w U - e.lowEnergy C U) < b * Series.mass e.w U j by linarith) hr
  rw [high, show 1 - e.lowEnergy C u / Series.E e.w u =
    (Series.E e.w u - e.lowEnergy C u) / Series.E e.w u by
      rw [sub_div, div_self (e.pos u).ne'], ← mul_div_assoc, div_lt_iff₀ (e.pos u)]
  linarith only [tail, hh, mul_le_mul_of_nonneg_left he hb.le]

lemma choose_limits {K s : ℝ} (hK : 0 < K) (hs : 0 < s) :
    ∃ L : ℕ, ∃ b : ℝ, 0 < L ∧ 0 < b ∧
      ((L:ℝ)*b + 1/(L:ℝ)^2) * K^2 < 2*s^2 := by
  obtain ⟨L,hL⟩ := exists_nat_gt (K/s)
  have hpos : 0 < (L:ℝ) := (div_pos hK hs).trans hL
  have h := (div_lt_iff₀ hs).mp hL
  refine ⟨L,1/(L:ℝ)^3,by exact_mod_cast hpos,by positivity,?_⟩
  have hsq := pow_lt_pow_left₀ h hK.le (by decide : 2 ≠ 0)
  field_simp
  nlinarith only [hsq]
end Erdos517.CutTransport.Energy


namespace Erdos517.CutTransport.Fabry
variable {n : ℕ → ℕ} {a : ℕ → ℂ} {f : ℂ → ℂ}
    (hn : HasFabryGaps n) (ha : ∀ k, a k ≠ 0)
    (hf : ∀ x, HasSum (fun k => a k * x ^ n k) (f x))

/-- Every large cross-cut overlap in a hypothetical counterexample lives
at radii escaping to infinity but below every positive power of the cut. -/
theorem overlap_window (z : ℂ) (fin : {x | f x = z}.Finite) (U : ℝ)
    {p b : ℝ} (hp : 0 < p) (hb : 0 < b) :
    ∀ᶠ C : ℕ in atTop, ∀ d : ℕ, C < d → ∀ u : ℝ,
      b < (energy hn ha hf z).A C d u ^ 2 → U < u ∧ exp (p*u) < C := by
  let e := energy hn ha hf z
  obtain ⟨V,hV⟩ := eventually_atTop.mp (low_escape hn ha hf z fin hp)
  filter_upwards [e.inward (max U (max V (4/b/p))) hb] with C hi d hd u hu
  have hs := e.large_forces_split hd u
  have hr : max U (max V (4/b/p)) < u := by
    by_contra! h
    exact (hu.trans_le hs.2).not_ge (hi u h).le
  obtain ⟨hu₁,hu₂⟩ := max_lt_iff.mp hr
  obtain ⟨hv,hbig⟩ := max_lt_iff.mp hu₂
  refine ⟨hu₁, ?_⟩
  by_contra! hc
  have he := hV u hv.le C hc
  have hfour : 4 < exp (exp (p*u)) * b := by
    have h := (div_lt_iff₀ hp).mp hbig
    apply (div_lt_iff₀ hb).mp
    linarith [Real.add_one_le_exp (p*u), Real.add_one_le_exp (exp (p*u))]
  have hratio := (lt_div_iff₀ (e.pos u)).mp
    (show b < 4 * e.lowEnergy C u / Series.E e.w u by
      rw [mul_div_assoc]; exact hu.trans_le hs.1)
  have hlow : 0 ≤ e.lowEnergy C u := sum_nonneg fun _ _ => e.nn_mass u _
  change exp (exp (p*u)) * e.lowEnergy C u < Series.E e.w u at he
  linarith only [hratio, mul_lt_mul_of_pos_left he hb, mul_le_mul_of_nonneg_right hfour.le hlow]

/-- Necessary conditions for a pressure test, with a fixed harmonic cap
and amplitude floor chosen before the radius window. No existence claim. -/
theorem witness_window (z : ℂ) (fin : {x | f x = z}.Finite) {K η h : ℝ}
    (hK : 0 < K) (hgap : 0 < (1-η)/K - 2*h) :
    ∃ L : ℕ, ∃ b : ℝ, 0 < b ∧ ∀ U : ℝ, ∀ p : ℝ, 0 < p →
      ∀ᶠ C : ℕ in atTop, ∀ q : ℕ, (energy hn ha hf z).Test C q K η h →
        ∃ u : ℝ, U < u ∧ exp (p*u) < C ∧ (energy hn ha hf z).high C u ≤ h ∧
          ∃ l : ℕ, 1 ≤ l ∧ l ≤ L ∧ b < (energy hn ha hf z).A C (l*q) u ^ 2 := by
  have hs : 0 < 1-η-2*h*K := by
    have := (lt_div_iff₀ hK).mp (show 2*h < (1-η)/K by linarith)
    linarith
  obtain ⟨L,b,hL,hb,hb'⟩ := Energy.choose_limits hK hs
  refine ⟨L,b,hb,?_⟩
  intro U p hp
  filter_upwards [overlap_window hn ha hf z fin U hp hb] with C hw q ht
  obtain ⟨u,hu,l,hl,hl',ha'⟩ :=
    (energy hn ha hf z).bounded_witness hK hs hL hb hb' ht
  have hd : C < l*q := ht.1.trans_le (by simpa using Nat.mul_le_mul_right q hl)
  exact ⟨u,(hw _ hd u ha').1,(hw _ hd u ha').2,hu,l,hl,hl',ha'⟩

end Erdos517.CutTransport.Fabry
