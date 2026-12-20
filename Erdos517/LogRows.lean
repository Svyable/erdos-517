module
public import Erdos517.Identity
public import Erdos517.Biernacki
public section

open Finset Erdos517.Polya
open scoped ContDiff
namespace Erdos517.LogRows
noncomputable section

def Rows (a b : ℕ → ℂ) : Prop :=
  ∀ k : ℕ, (k+1 : ℂ)*a (k+1) = ∑ j ∈ range (k+1), b j * a (k-j)

def solution (a : ℕ → ℂ) (k : ℕ) : ℂ :=
  ((k+1 : ℂ)*a (k+1) -
    ∑ j ∈ (range k).attach, solution a j.val * a (k-j.val)) / a 0
termination_by k
decreasing_by exact mem_range.mp j.property

lemma solves {a : ℕ → ℂ} (h : a 0 ≠ 0) : Rows a (solution a) := by
  intro k
  rw [sum_range_succ, Nat.sub_self, solution.eq_1 a k, div_mul_cancel₀ _ h,
    Finset.sum_attach (range k) (fun j => solution a j * a (k-j))]
  ring

/-- One common formal logarithmic derivative exists even for infinitely
many overlapping rectangles, with arbitrary signs and missing rows. -/
theorem simultaneous {a : ℕ → ℂ} (h : a 0 ≠ 0) : ∃! b, Rows a b := by
  refine ⟨solution a,solves h,?_⟩
  intro b hb
  funext k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    have e := (hb k).symm.trans (solves h k)
    rw [sum_range_succ,sum_range_succ,Nat.sub_self] at e
    have u : ∑ j ∈ range k, b j*a (k-j) = ∑ j ∈ range k, solution a j*a (k-j) :=
      sum_congr rfl fun j hj => by rw [ih j (mem_range.mp hj)]
    rw [u] at e
    exact mul_right_cancel₀ h (add_left_cancel e)

lemma product {u v : ℂ → ℂ} (hu : Differentiable ℂ u) (hv : Differentiable ℂ v) (k : ℕ) :
    taylorCoeff (u*v) k = ∑ i ∈ range (k+1), taylorCoeff u i*taylorCoeff v (k-i) := by
  have us : ContDiff ℂ ∞ u := hu.contDiff
  have vs : ContDiff ℂ ∞ v := hv.contDiff
  have k0 : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos k).ne'
  apply mul_left_cancel₀ k0
  rw [← iteratedDeriv_eq_taylorCoeff,iteratedDeriv_mul
    (contDiffAt_of_smooth us k 0) (contDiffAt_of_smooth vs k 0),mul_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [iteratedDeriv_eq_taylorCoeff,iteratedDeriv_eq_taylorCoeff]
  have e : (k.choose i : ℂ) * i.factorial * (k-i).factorial = k.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial (Nat.le_of_lt_succ (mem_range.mp hi))
  rw [← e]
  ring

lemma rows_iff {F B : ℂ → ℂ} (hF : Differentiable ℂ F) (hB : Differentiable ℂ B) :
    Rows (taylorCoeff F) (taylorCoeff B) ↔ deriv F = B*F := by
  have hd : Differentiable ℂ (deriv F) := fun z => (hF.analyticAt z).deriv.differentiableAt
  have d (k : ℕ) : taylorCoeff (deriv F) k = (k+1:ℂ)*taylorCoeff F (k+1) := by
    have p : (k.factorial:ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos k).ne'
    apply mul_left_cancel₀ p
    rw [← iteratedDeriv_eq_taylorCoeff, ← iteratedDeriv_succ',iteratedDeriv_eq_taylorCoeff,Nat.factorial_succ]
    push_cast
    ring
  constructor
  · intro h
    have eq : taylorCoeff (deriv F) = taylorCoeff (B*F) := funext fun k =>
      (d k).trans ((h k).trans (product hB hF k).symm)
    funext z
    have s := hasSum_taylorCoeff hd z
    rw [eq] at s
    exact s.unique (hasSum_taylorCoeff (hB.mul hF) z)
  · intro e k
    rw [← d, e, product hB hF]

/-- The extra requirement on the unique formal solution is convergence on
every disk. This is also sufficient, by the integrating factor. -/
theorem zero_free_iff {F : ℂ → ℂ} (hF : Differentiable ℂ F) (h0 : F 0 ≠ 0) :
    (∀ z, F z ≠ 0) ↔ ∀ z : ℂ, Summable (fun j => solution (taylorCoeff F) j * z^j) := by
  have nz : taylorCoeff F 0 ≠ 0 := by simpa [taylorCoeff] using h0
  have hd : Differentiable ℂ (deriv F) := fun z => (hF.analyticAt z).deriv.differentiableAt
  constructor
  · intro no z
    let B := fun z => deriv F z / F z
    have hB : Differentiable ℂ B := hd.div hF no
    have h : Rows (taylorCoeff F) (taylorCoeff B) :=
      (rows_iff hF hB).mpr (funext fun z => (div_mul_cancel₀ _ (no z)).symm)
    rw [(simultaneous nz).unique (solves nz) h]
    exact (hasSum_taylorCoeff hB z).summable
  · intro s
    let B := fun z : ℂ => ∑' j, solution (taylorCoeff F) j * z^j
    have hb : ∀ z, HasSum (fun j => solution (taylorCoeff F) j * z^j) (B z) := fun z => (s z).hasSum
    have hB := differentiable_of_hasSum hb
    have e : deriv F = B*F := (rows_iff hF hB).mp (by
      rw [← show solution (taylorCoeff F) = taylorCoeff B from funext (taylorCoeff_eq_of_hasSum hB hb)]
      exact solves nz)
    obtain ⟨G,_,hG⟩ := hB.isExactOn_univ.with_val_at 0 (0:ℂ)
    let H := fun z => F z * Complex.exp (-G z)
    have d (z) : HasDerivAt H 0 z := by
      have t := (hF z).hasDerivAt.mul ((hG z (Set.mem_univ z)).neg.cexp)
      convert t using 1
      rw [e,Pi.mul_apply]
      ring
    have dv : Differentiable ℂ H := fun z => (d z).differentiableAt
    intro z hz
    have u := is_const_of_deriv_eq_zero dv (fun x => (d x).deriv) z 0
    exact (mul_ne_zero h0 (Complex.exp_ne_zero _)) (u.symm.trans (by simp [H,hz]))

#print axioms simultaneous

open Polynomial in
/-- A finite divisor may be removed before testing the single formal
solution. The convolution and convergence tests involve all degrees. -/
theorem finite_iff {F : ℂ → ℂ} (hF : Differentiable ℂ F) (ne : ∃ z, F z ≠ 0) :
    {z | F z = 0}.Finite ↔ ∃ (P : ℂ[X]) (u : ℕ → ℂ), u 0 ≠ 0 ∧
      (∀ z : ℂ, Summable (fun j => u j*z^j)) ∧
      (∀ k, taylorCoeff F k = ∑ i ∈ range (k+1), P.coeff i*u (k-i)) ∧
      (∀ z : ℂ, Summable (fun j => solution u j*z^j)) := by
  have conv (P : ℂ[X]) {H : ℂ → ℂ} (hd : Differentiable ℂ H) (k : ℕ) :
      taylorCoeff (fun z => P.eval z * H z) k =
        ∑ i ∈ range (k+1), P.coeff i*taylorCoeff H (k-i) := by
    have hP : Differentiable ℂ (fun z => P.eval z) := fun z => (P.hasDerivAt z).differentiableAt
    refine (product hP hd k).trans (sum_congr rfl fun i _ => ?_)
    have p : (i.factorial:ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos i).ne'
    simp only [taylorCoeff,iteratedDeriv_eval_zero,inv_mul_cancel_left₀ p]
  constructor
  · intro fin
    obtain ⟨P,g,hg,_,eq⟩ := exists_poly_mul_exp hF ne fin
    let H := fun z => Complex.exp (g z)
    have hd : Differentiable ℂ H := hg.cexp
    have hn : ∀ z, H z ≠ 0 := fun _ => Complex.exp_ne_zero _
    refine ⟨P,taylorCoeff H,by simpa [taylorCoeff] using hn 0,
      fun z => (hasSum_taylorCoeff hd z).summable,?_,(zero_free_iff hd (hn 0)).mp hn⟩
    rw [funext eq]
    exact conv P hd
  · rintro ⟨P,u,nz,s,h,b⟩
    let H := fun z : ℂ => ∑' j, u j*z^j
    have hs : ∀ z, HasSum (fun j => u j*z^j) (H z) := fun z => (s z).hasSum
    have hd := differentiable_of_hasSum hs
    have eq : u = taylorCoeff H := funext (taylorCoeff_eq_of_hasSum hd hs)
    rw [eq] at nz h b
    have no := (zero_free_iff hd (by simpa [taylorCoeff] using nz)).mpr b
    have e : F = fun z => P.eval z * H z := by
      have he : taylorCoeff F = taylorCoeff (fun z => P.eval z * H z) :=
        funext fun k => (h k).trans (conv P hd k).symm
      funext z
      have t := hasSum_taylorCoeff hF z
      rw [he] at t
      exact t.unique (hasSum_taylorCoeff (show Differentiable ℂ (fun z => P.eval z * H z) from
        fun x => (P.hasDerivAt x).differentiableAt.mul (hd x)) z)
    have pn : P ≠ 0 := by
      obtain ⟨z,hz⟩ := ne
      intro p
      exact hz (by rw [e,p];simp)
    refine (Polynomial.finite_setOfPred_isRoot pn).subset ?_
    intro z hz
    change F z = 0 at hz
    rw [e] at hz
    exact (mul_eq_zero.mp hz).resolve_right (no z)

#print axioms finite_iff
#print axioms zero_free_iff
end
end Erdos517.LogRows
