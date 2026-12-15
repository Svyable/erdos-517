/-
Erdős #517 — anti-decay is satisfiable by an entire coefficient
sequence, and its exact price is growth (research, internal).

Status: the unrestricted Fabry statement is NOT proved; the
main statement remains open and untouched. Fejér proved
(#26/#28), barrier + main ⟺ divergent case (#29), support-only
killed (#30), decay-only killed (#31), limsup killed (#32),
block killed / liminf-ratio threshold pinned (#33/#34),
finite-fiber gap conditional (#35), liminf dichotomy +
cumulative-break-or-anti-decay (#36, merged d24e9ce).

Residual after #36: a finite-fiber model `F = P e^g` with
cumulative ratio `≤ ρ ψ j` (`ψ = log log`, `ρ` near 1) before
every large `j` forces, at every such `j`, an anti-decay
log-derivative coefficient
  `‖h n‖ ≥ (‖h 0‖/j) exp (-ρ ψ j * n)`,  `n = b j - b i ≤ b j`.
Two routes were open: kill this by entireness of `h`
(coefficient decay), or exhibit such an `h`. This packet
settles the first route negatively and prices the second:

1. `antidecay_satisfiable` [Lean]: for any `ψ → ∞`, the
   coefficient sequence `c n = exp (-n ψ n)` is entire in the
   root-test sense (`∀ R, ∀ᶠ n, c n ≤ exp (-R n)`, i.e.
   `limsup (c n)^(1/n) = 0`) AND meets the anti-decay lower
   bound whenever `ψ n ≤ Λ`. With `ψ n = log log (n+16) / 2`
   and `n ≤ b j` (so `ψ n ≤ ρ ψ j` for every `ρ ≥ 1` at large
   `j`; unscaled `log log` fails this at moderate `j` since
   `ψ (b j) / ψ j → 1` only slowly — checker boundary),
   the #36 anti-decay condition is therefore satisfiable by
   an entire `h` coefficient-wise. [killed] Any argument
   using only "h entire ⇒ coefficients decay" against the
   `liminf ratio = 1` model. The equation at all `j`
   simultaneously, not coefficient existence, is the content.

2. `growth_of_antidecay` [Lean]: the price. An anti-decay
   coefficient plus a Cauchy bound `‖h n‖ r^n ≤ M` forces
   `M ≥ (‖h 0‖/j) exp (n (log r - Λ))`. At `Λ = ρ ψ j`,
   `r = (log n)^2` (so `log r = 2 ψ n`-scale) this is
   `log M ≥ (2-ρ) n ψ n - log j + O(1)` along the forced
   differences `n → ∞`: quantitatively, a `liminf ratio ≤ 1`
   finite-fiber owner forces `log log M_h(r) ≥ (1-o(1)) √r`
   along a sequence `r → ∞` (instantiation [proved-written]
   in the note; the Lean core is the exact inequality).
   Contrapositive flip: any owner whose log-derivative has
   `log log M_h(r) = o(√r)` — in particular finite order —
   cannot sit on the `= 1` side; its cumulative ratio breaks
   every level `ρ ψ j`, `ρ > 1`, at arbitrarily large `j`,
   which is the per-owner uniform `liminf ratio > 1` input
   #36 §2 needs (modulo the section lower bound there).

3. `owner_break_or_growth` [Lean]: the dichotomy quantified
   per finite-fiber owner `w` (each value taken finitely
   often gives its own `h_w` and coefficient equation; the
   equation/alternative is a named hypothesis exactly as in
   #36, not derived here): for every owner, either cumulative
   break before `j`, or the growth lower bound at radius `r`.
   Owners cannot share the price: the bound is per-owner,
   with that owner's `‖h_w 0‖` and Cauchy bound `M_w`.

Not proved: `liminf ratio > 1` for arbitrary (infinite-order)
owners, the section lower bound, impossibility of the
anti-decay model with the full equation, and the main
statement. No Palomar/upstream/external submission; the
Fejér Palomar click (PR #27, snapshot 7d36643) is Sven's and
is not touched here.
-/
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace AntiDecayGrowth517

open Filter

/-- **Anti-decay is satisfiable entire.** For `ψ → ∞`, the
coefficients `c n = exp (-n ψ n)` decay faster than every
exponential (root-test entire: `∀ R, ∀ᶠ n, c n ≤ exp (-R n)`)
yet meet the anti-decay lower bound `exp (-Λ n) ≤ c n`
whenever `ψ n ≤ Λ`. So coefficient decay of an entire `h`
alone cannot kill the #36 `liminf ratio = 1` model. -/
theorem antidecay_satisfiable {ψ : ℕ → ℝ}
    (hψ : Tendsto ψ atTop atTop) :
    (∀ R : ℝ, ∀ᶠ n : ℕ in atTop,
      Real.exp (-((n : ℝ) * ψ n)) ≤ Real.exp (-R * n))
    ∧ (∀ {Λ : ℝ} {n : ℕ}, ψ n ≤ Λ →
      Real.exp (-Λ * n) ≤ Real.exp (-((n : ℝ) * ψ n))) := by
  constructor
  · intro R
    have h := hψ.eventually_ge_atTop R
    filter_upwards [h] with n hn
    apply Real.exp_le_exp.mpr
    have hn0 : (0 : ℝ) ≤ n := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hn hn0]
  · intro Λ n hn
    apply Real.exp_le_exp.mpr
    have hn0 : (0 : ℝ) ≤ n := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hn hn0]

/-- **Growth price of one anti-decay coefficient.** If
`‖h n‖ ≥ (‖h 0‖/j) exp (-Λ n)` (#36 anti-decay) and the
Cauchy bound `‖h n‖ * r^n ≤ M` holds at radius `r > 0`, then
`M ≥ (‖h 0‖/j) exp (n (log r - Λ))`. Choosing `log r > Λ`
makes the forced growth exponential in `n`. -/
theorem growth_of_antidecay {h : ℕ → ℂ} {Λ M r : ℝ} {j n : ℕ}
    (hr : 0 < r)
    (hanti : (‖h 0‖ / j) * Real.exp (-Λ * n) ≤ ‖h n‖)
    (hcauchy : ‖h n‖ * r ^ n ≤ M) :
    (‖h 0‖ / j) * Real.exp ((n : ℝ) * (Real.log r - Λ)) ≤ M := by
  have hrpow : r ^ n = Real.exp ((n : ℝ) * Real.log r) := by
    rw [Real.exp_nat_mul, Real.exp_log hr]
  have hfactor : Real.exp ((n : ℝ) * (Real.log r - Λ))
      = Real.exp (-Λ * n) * r ^ n := by
    rw [hrpow, ← Real.exp_add]
    congr 1
    ring
  have hnn : (0 : ℝ) ≤ r ^ n := by positivity
  calc (‖h 0‖ / j) * Real.exp ((n : ℝ) * (Real.log r - Λ))
      = ((‖h 0‖ / j) * Real.exp (-Λ * n)) * r ^ n := by
        rw [hfactor]; ring
    _ ≤ ‖h n‖ * r ^ n :=
        mul_le_mul_of_nonneg_right hanti hnn
    _ ≤ M := hcauchy

/-- **Per-owner dichotomy.** For each finite-fiber owner `w`
with log-derivative coefficients `h w`, Cauchy bound `M w`
at radius `r`, and the #36 alternative at index `j`
(cumulative break, or an anti-decay coefficient on a support
difference `n = b j - b i`), either the cumulative ratio
breaks before `j` or that owner's growth bound
`M w ≥ (‖h w 0‖/j) exp (n (log r - Λ))` holds for some
difference `n`. The price is per-owner: no sharing between
owners, and an owner with sub-`exp(exp(√r))`-scale growth
cannot take the anti-decay branch at large `j` with
`Λ = ρ ψ j`, `log r = 2 ψ n`-scale (note §3). -/
theorem owner_break_or_growth {W : Type} {h : W → ℕ → ℂ}
    {a : ℕ → ℂ} {b : ℕ → ℕ} {M : W → ℝ} {Λ r : ℝ} {j : ℕ}
    (hr : 0 < r) (w : W)
    (halt : (∃ i, i < j ∧ ‖a j‖
        < Real.exp (-Λ * ((b j - b i : ℕ) : ℝ)) * ‖a i‖)
      ∨ (∃ i, i < j ∧ (‖h w 0‖ / j)
        * Real.exp (-Λ * ((b j - b i : ℕ) : ℝ))
        ≤ ‖h w (b j - b i)‖))
    (hcauchy : ∀ n : ℕ, ‖h w n‖ * r ^ n ≤ M w) :
    (∃ i, i < j ∧ ‖a j‖
        < Real.exp (-Λ * ((b j - b i : ℕ) : ℝ)) * ‖a i‖)
    ∨ (∃ i, i < j ∧ (‖h w 0‖ / j)
        * Real.exp (((b j - b i : ℕ) : ℝ) * (Real.log r - Λ))
        ≤ M w) := by
  rcases halt with hbreak | ⟨i, hij, hanti⟩
  · exact Or.inl hbreak
  · exact Or.inr ⟨i, hij,
      growth_of_antidecay hr hanti (hcauchy (b j - b i))⟩

/-- **Uniform-in-j growth on the `= 1` side.** If at every
`j ≥ J` the cumulative ratio stays `≤ Λ j` (so #36 forces
anti-decay, taken as hypothesis `hanti` in the exact form
#36 produces) and the Cauchy bound holds at radius `r j`,
then the growth lower bound holds at every `j ≥ J` for some
support difference `n j = b j - b (i j)`. With
`Λ j = ρ ψ j` and `log (r j) = 2 ψ (n j)` this is the
quantitative infinite-order price in the note. -/
theorem growth_at_each_j {h : ℕ → ℂ} {b : ℕ → ℕ}
    {Λ r M : ℕ → ℝ} {J : ℕ}
    (hr : ∀ j, J ≤ j → 0 < r j)
    (hanti : ∀ j, J ≤ j → ∃ i, i < j ∧ (‖h 0‖ / j)
      * Real.exp (-Λ j * ((b j - b i : ℕ) : ℝ))
      ≤ ‖h (b j - b i)‖)
    (hcauchy : ∀ j, J ≤ j → ∀ n : ℕ, ‖h n‖ * (r j) ^ n ≤ M j) :
    ∀ j, J ≤ j → ∃ i, i < j ∧ (‖h 0‖ / j)
      * Real.exp (((b j - b i : ℕ) : ℝ) * (Real.log (r j) - Λ j))
      ≤ M j := by
  intro j hj
  obtain ⟨i, hij, hanti'⟩ := hanti j hj
  exact ⟨i, hij,
    growth_of_antidecay (hr j hj) hanti' (hcauchy j hj (b j - b i))⟩

end AntiDecayGrowth517

#print axioms AntiDecayGrowth517.antidecay_satisfiable
#print axioms AntiDecayGrowth517.growth_of_antidecay
#print axioms AntiDecayGrowth517.owner_break_or_growth
#print axioms AntiDecayGrowth517.growth_at_each_j
