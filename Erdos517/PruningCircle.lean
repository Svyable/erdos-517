module
public import Erdos517.MaximumTerm
public import Erdos517.LevelSelection
public section
noncomputable section
open Real Filter Finset
namespace Erdos517.Significant

lemma geometric_factor {h U : ℝ} (hp : 0 < h) (_up : 1 ≤ U) (hu : 2 ≤ U*h) :
    (1-exp (-h))⁻¹ ≤ exp U := by
  have b := add_one_le_exp h
  have p := exp_pos h
  have q := exp_pos U
  have a : 1 + h ≤ exp U * h := by nlinarith [add_one_le_exp U]
  rw [exp_neg, inv_le_iff_one_le_mul₀ (sub_pos.mpr (inv_lt_one_of_one_lt₀ (one_lt_exp_iff.mpr hp)))]
  rw [show 1 - (exp h)⁻¹ = (exp h - 1)/exp h by field_simp, ← mul_div_assoc, le_div_iff₀ p]
  nlinarith [mul_le_mul_of_nonneg_left (show h ≤ exp h - 1 by linarith) (show 0 ≤ exp U - 1 by linarith [add_one_le_exp U])]

lemma room_estimate {h U W : ℝ} (hp : 0 < h) (hh : h ≤ 1)
    (up : 1 ≤ U) (hu : 2 ≤ U*h) (wu : W ≤ U) :
    exp (-(100*U/h)) * (1-exp (-h))⁻¹ <
    exp (-(2*(3*U) + W*(exp h+1))/(exp h-1)) := by
  refine (mul_le_mul_of_nonneg_left (geometric_factor hp up hu) (exp_pos _).le).trans_lt ?_
  rw [← exp_add, exp_lt_exp, neg_div]
  have den : h ≤ exp h - 1 := by linarith [add_one_le_exp h]
  have v : (2*(3*U)+W*(exp h+1))/(exp h-1) ≤ 8*U/h + U := by
    rw [div_le_iff₀ (by linarith : 0 < exp h - 1)]
    have a := mul_le_mul_of_nonneg_left den (by positivity : 0 ≤ 8*U/h)
    rw [div_mul_cancel₀ _ hp.ne'] at a
    nlinarith [mul_le_mul_of_nonneg_right wu (by positivity : 0 ≤ exp h + 1)]
  have l : U ≤ U/h := (le_div_iff₀ hp).mpr (by nlinarith)
  rw [mul_div_assoc] at v
  rw [show 100*U/h = 100*(U/h) by ring]
  linarith

lemma boundary_estimate {P g : ℂ → ℂ} {a : ℕ → ℂ}
    (hf : ∀ z, HasSum (fun j => a j * z^j) (P z * Complex.exp (g z)))
    {t h U : ℝ} (hp : 0 < h) (up : 1 ≤ U) (hu : 2 ≤ U*h)
    (bound : ∀ j : ℕ, ‖a j‖ * exp ((t+2*h)*j) ≤ exp (2*U))
    (lo : ∀ z : ℂ, exp t ≤ ‖z‖ → 1 ≤ ‖P z‖)
    (z : ℂ) (hz : ‖z‖ = exp h) : (g (exp t * z)).re ≤ 3*U := by
  let w := (exp t : ℂ)*z
  have eq : ‖w‖ = exp (t+h) := by simp [w, hz, exp_add]
  have pl := lo w (by rw [eq, exp_le_exp]; linarith)
  apply exp_le_exp.mp
  rw [← Complex.norm_exp]
  refine (le_mul_of_one_le_left (norm_nonneg _) pl).trans ?_
  rw [← norm_mul]
  refine le_trans ((hf w).norm_le_of_bounded ((hasSum_geometric_of_lt_one
    (exp_pos _).le (exp_lt_one_iff.mpr (neg_neg_of_pos hp))).mul_left (exp (2*U))) ?_) ?_
  · intro j
    rw [norm_mul, norm_pow, eq, ← exp_nat_mul, ← exp_nat_mul]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (bound j) (exp_pos _).le)
    rw [mul_assoc, ← exp_add, show (t+2*h)*j+j*(-h) = j*(t+h) by ring]
  · refine (mul_le_mul_of_nonneg_left (geometric_factor hp up hu) (exp_pos _).le).trans ?_
    rw [← exp_add, exp_le_exp]; linarith

lemma log_two : 1/2 ≤ log 2 ∧ log 2 ≤ 1 := by
  have a := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
  have b := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2⁻¹)
  rw [log_inv] at b
  constructor <;> linarith

lemma size_window {m : ℕ} {U h : ℝ}
    (big : 128 ≤ log m) (hp : 0 < h) (up : 0 < U)
    (inv : 1 ≤ h * (32 * log m ^ 2)) (cap : U/h ≤ m * log m)
    (hh : h ≤ 1) (le : m*h ≤ U) :
    let N := ⌈102*U/h/h⌉₊
    m ≤ N ∧ log N ≤ log m + 40 * weight m := by
  intro N
  have mp : (0:ℝ) < m := by by_contra! e; have z := le_antisymm e (Nat.cast_nonneg _); rw [z, log_zero] at big; linarith
  have m1 : (1:ℝ) ≤ m := by exact_mod_cast (show 0 < m by exact_mod_cast mp)
  have l1 : 1 ≤ log m := by linarith
  have lp : 0 < log m := by linarith
  have nn : 0 ≤ 102*U/h/h := by positivity
  have base : (m:ℝ) ≤ U/h := (le_div_iff₀ hp).mpr le
  have a : (N:ℝ) ≤ m*(log m)^5 := by
    have v := (Nat.ceil_lt_add_one nn).le
    have u : 102*U/h/h ≤ 3264 * (m:ℝ) * log m ^ 3 := by
      rw [show 102*U/h/h = 102*(U/h)*(1/h) by ring]
      have d : 1/h ≤ 32*(log m)^2 := (div_le_iff₀ hp).mpr (by linarith)
      refine (mul_le_mul (mul_le_mul_of_nonneg_left cap (by norm_num : (0:ℝ) ≤ 102)) d
        (by positivity) (by positivity)).trans ?_
      exact le_of_eq (by ring)
    have e : 1 ≤ (m:ℝ)*log m^3 := one_le_mul_of_one_le_of_one_le m1 (one_le_pow₀ l1)
    have w := mul_le_mul_of_nonneg_left (show 3265 ≤ log m ^ 2 by nlinarith)
      (show 0 ≤ (m:ℝ)*log m^3 by linarith)
    unfold N; linarith
  have ml : (m:ℝ) ≤ N := by
    exact base.trans (le_trans (by rw [show 102*U/h/h = (U/h)*(102/h) by ring]
                                   exact le_mul_of_one_le_right (by positivity) ((one_le_div hp).mpr (by linarith)))
      (Nat.le_ceil _))
  refine ⟨by exact_mod_cast ml, ?_⟩
  have v := log_le_log (mp.trans_le ml) a
  rw [log_mul mp.ne' (by positivity : log m ^ 5 ≠ 0), log_pow] at v
  have p : 1 ≤ weight m := le_max_left _ _
  have w : log (log m) ≤ weight m := le_max_right _ _
  norm_num at v
  linarith

lemma make_circle {a : ℕ → ℂ} {P g : ℂ → ℂ} {ε h U : ℝ}
    (hf : ∀ z, HasSum (fun j => a j * z^j) (P z * Complex.exp (g z)))
    (T : Level a U) (up : 1 ≤ U) (gp : ‖g 0‖ ≤ U/4)
    (hp : 0 < h) (hh : h ≤ 1) (hu : 2 ≤ U*h)
    (big : 512 ≤ log T.m) (inv : 1 ≤ h*(32*log T.m^2))
    (cap : U/h ≤ T.m * log T.m)
    (low : 100*(U/h) ≤ (ε * log T.m - T.t - h) * T.m)
    (le : T.m*h ≤ U)
    (bound : ∀ j : ℕ, ‖a j‖ * exp ((T.t+2*h)*j) ≤ exp (2*U))
    (lo : ∀ z : ℂ, exp T.t ≤ ‖z‖ → 1 ≤ ‖P z‖)
    (ub : ∀ z : ℂ, ‖z‖ = exp T.t → ‖P z‖ + 1 ≤ exp (U/4)) :
    ∃ c : Circle a P g ε, c.m = T.m ∧ log c.N ≤ log c.m + 40*weight c.m ∧
      U/c.m ≤ 4*((log ‖a c.m‖ + c.m*c.t - (c.B + (g 0).re))/c.m - 2/log c.m^3) := by
  have mp : (0:ℝ) < T.m := by exact_mod_cast T.pos
  have lp : 0 < log T.m := by linarith
  obtain ⟨mn,win⟩ := size_window (by linarith : 128 ≤ log T.m) hp (by linarith) inv cap hh le
  have high : 100*U/h + 2*U ≤ h * (⌈102*U/h/h⌉₊:ℝ) := by
    have l : U ≤ U/h := (le_div_iff₀ hp).mpr (by nlinarith)
    have e := (div_le_iff₀ hp).mp (Nat.le_ceil (102*U/h/h))
    conv at e => lhs; rw [mul_div_assoc]
    rw [mul_div_assoc]; linarith
  have mp3 : 3 ≤ T.m := by
    exact_mod_cast (show (3:ℝ) ≤ T.m by linarith [log_le_sub_one_of_pos mp])
  refine ⟨⟨T.t,h,100*U/h,2*U,3*U,U/4,T.m,_,hp,mp3,T.nz,mn,bound,
    by rwa [mul_div_assoc],by positivity,high,by positivity,
    boundary_estimate hf hp up hu bound lo,?_,room_estimate hp hh up hu (by linarith)⟩,rfl,win,?_⟩
  · intro z hz
    have e : ‖(exp T.t : ℂ)*z‖ = exp T.t := by simp [hz]
    exact ⟨lo _ e.ge, ub _ e⟩
  · change U/T.m ≤ 4*((log ‖a T.m‖ + T.m*T.t - (U/4 + (g 0).re))/T.m - 2/log T.m^3)
    rw [T.att]
    have b := (Complex.re_le_norm (g 0)).trans gp
    have x : 8 ≤ h * log T.m ^ 3 := by
      nlinarith [mul_le_mul_of_nonneg_left big (show 0 ≤ h*log T.m^2 by positivity)]
    have y := mul_le_mul_of_nonneg_left x mp.le
    have z := mul_le_mul_of_nonneg_right le (pow_nonneg lp.le 3)
    field_simp
    linarith [mul_le_mul_of_nonneg_right b (pow_nonneg lp.le 3)]

#print axioms make_circle
end Erdos517.Significant
