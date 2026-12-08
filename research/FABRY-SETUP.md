# Erdős 517 — Fabry gaps, unconditional: attack setup

**Status: SETUP ONLY (2026-12-08). No proof is claimed here. The main problem is
genuinely open in the literature; this document is the plan, not the result.**

## 1. The exact statement

From Formal Conjectures (`FormalConjectures/ErdosProblems/517.lean`, fetched 2026-12-08),
`@[category research open, question, AMS 30]`, proof left open there:

> Let `f(z) = ∑ aₖ z^{nₖ}` be an entire function with every `aₖ ≠ 0` and
> `nₖ / k → ∞`. Does `f` assume every complex value infinitely often?

In Lean (`Erdos517.erdos_517`):

```lean
theorem erdos_517 : ∀ {f : ℂ → ℂ} {n : ℕ → ℕ} (hn : HasFabryGaps n)
    {a : ℕ → ℂ} (ha : ∀ k, a k ≠ 0) (hf : ∀ z, HasSum (fun k => a k * z ^ n k) (f z)) (z : ℂ),
    {x : ℂ | f x = z}.Infinite
```

with `HasFabryGaps n := StrictMono n ∧ Tendsto (fun k => n k / (k : ℝ)) atTop atTop`
(copied from `FormalConjecturesForMathlib/Analysis/HasGaps.lean`, Apache-2.0).

**Terminology correction — read this before anything else.** The gap condition in the
problem is `nₖ / k → ∞` (density zero). This *is* the classical Fabry gap theorem's
condition (Fabry 1896: the circle of convergence is a natural boundary iff
`limsup k/nₖ = 0`). It is **not** the ratio condition `n_{k+1}/n_k → ∞`, which is
strictly stronger and is *not* what the problem asks. The gap hierarchy, weakest last:

- **Fejér gaps:** `∑ 1/nₖ < ∞` (strongest; implies Fabry — proved as
  `HasFejerGaps.hasFabryGaps` in fc's `HasGaps.lean`).
- **Fabry gaps:** `nₖ/k → ∞` (the problem's condition).
- **Unbounded differences:** `limsup (n_{k+1} − nₖ) = ∞` (weakest; implied by Fabry
  gaps, since bounded differences would give `nₖ ≤ n₀ + Dk`).

**"Unconditionally"** means: the final theorem in ZFC, no RH/GRH or any other hypothesis.
GRH may guide the search; the proof must not depend on it. (In fact GRH has no visible
route into this problem at all — see §4.)

**Statement-match verdict.** The repo's `HasFabryGaps` is byte-identical to fc's
definition (verified against `HasGaps.lean` firsthand, 2026-12-08). But the main
`erdos_517` is **not stated anywhere in this repo** — `Challenge.lean` states only the
finite-order variant. Step 0 (§6) is to add the main statement verbatim as a Challenge
entry with its proof intentionally left open (the repo's Challenge convention).

## 2. Literature verdict: GENUINELY OPEN

This is a research program, not a formalization exercise. A full solution would be a
publishable result in classical complex analysis. Evidence, all checked firsthand
2026-12-08:

- **erdosproblems.com/517**: open; "A conjecture of Fejér and Pólya"; 0 proof expositions,
  0 proof claims; last edited 2025-12-29.
- **Formal Conjectures**: `research open, question`; the Fejér variant is `research
  solved` but left unproved there.
- **erdosproblemaday.com/report/517** (working report, July 2026): exact-phrase and subject
  searches found **no primary source claiming the full `nₖ/k → ∞` conclusion**. It calls
  this a reported literature miss, not a proof of nonexistence — the honest form of the
  claim.
- **SciNet / TheoremDB**: both list the problem as open / "a complete solution is still
  needed"; "unclaimed territory".
- **The board (all 1221 Erdős problems, 2026-12-07)**: #517 OPEN, partial analysis.

### The known partial results (the frontier)

| Result | Hypotheses (beyond `aₖ ≠ 0`, entire) | Conclusion |
|---|---|---|
| Fejér [Fe08] | `∑ 1/nₖ < ∞` | every value at least once |
| Biernacki [Bi28] | `∑ 1/nₖ < ∞` | every value **infinitely often** |
| Pólya [Po29] | finite order + `limsup (n_{k+1}−nₖ) = ∞` | every value infinitely often |
| **This repo (2026)** | finite order + Fabry gaps (in fact only unbounded differences) | every value infinitely often |

Adjacent literature that does **not** close the problem:

- **Murai 1983** (*The deficiency of entire functions with Fejér gaps*, Ann. Inst.
  Fourier 33(3), 39–58): a Fejér-gap function has no finite deficient value. In §5 he
  constructs a **Fabry-gap entire function with deficiency `δ(0) = 1`**. Deficiency 1
  does **not** mean finitely many zeros, so this is neither a proof nor a counterexample
  — but see §3: it kills the naive Nevanlinna-deficiency route.
- **Erdős–Macintyre 1951/53** (*Integral functions with gap power series*, Proc.
  Edinburgh Math. Soc. (2) 10, 62–70) and **Fenton 1978** (*The minimum modulus of gap
  power series*): sharp min-modulus / max-term estimates for gap series, with
  counterexamples showing the gap hypotheses are best possible. This is the
  minimum-modulus line (neighbour 516: Fuchs 1963, formalized by plby), not value
  distribution.
- **Macintyre 1952** (asymptotic paths), **Edrei 1957** (gap and density theorems),
  **Anderson–Binmore 1968/70** (necessary and sufficient gap conditions for unboundedness
  on `ℝ⁺`, best possible): the gap-condition technology around the problem. None of them
  proves infinite multiplicity of every value under Fabry gaps.
- **Fabry 1896 / Pólya 1929, 1942**: the gap theorems themselves (natural boundary,
  density of singularities). They concern analytic continuation, not value distribution.

## 3. Where the finite-order proof breaks — the crux

The repo's Pólya proof (see `Erdos517/Main.lean`, `Factor.lean`, `Order.lean`,
`Recurrence.lean`) factors through three steps. Suppose `f − w` had only finitely many
zeros. Then:

1. **Factorization (HAVE).** `f − w = P · e^Q` with `P` a nonzero polynomial and `Q`
   entire (`Factor.lean`: `exists_poly_mul_exp`, from `exists_exp_eq` for zero-free
   entire functions). This step uses no order hypothesis.
2. **Q is a polynomial (HAVE — finite order only).** Finite order forces `Re Q` to grow
   at most polynomially, and then `Q` is a polynomial (`Order.lean`:
   `exists_poly_of_re_le`). **This is the step that breaks without finite order.** For
   infinite-order `f`, `Q` may be transcendental, and nothing in the current proof rules
   that out.
3. **ODE recurrence (HAVE).** With `Q` polynomial, `f` satisfies a first-order linear
   ODE with polynomial coefficients; its coefficient recurrence (`Recurrence.lean`,
   `CoeffIdentity`, `eq_zero_of_window`) rules out arbitrarily long runs of zero Taylor
   coefficients followed by a nonzero one, contradicting unbounded gaps.

So the **open crux** — the one lemma the whole program turns on — is:

> **Crux (gap rigidity for exponentials).** If `P · e^Q + w` has Fabry gaps
> (`nₖ/k → ∞`) with all coefficients nonzero, then `Q` is a polynomial.
> (Equivalently: a Fabry-gap series cannot be `P · e^Q + w` with `Q` transcendental.)

Status of the crux: **unknown**. It is not in the literature as far as the searches
above reach, and it is exactly where the research lives. Two warnings about routes
that look promising but are blocked:

- **Nevanlinna / deficiency route — blocked in its naive form.** If `f − w` had finitely
  many zeros, its counting function is `O(log r)` while `T(r) → ∞`, so `δ(w) = 1`.
  Proving `δ(w) < 1` for all `w` would close the problem — but Murai's Fabry-gap
  function with `δ(0) = 1` shows that statement is **false**. The deficiency route can
  only work with a finer quantitative lower bound on the counting function, not with
  `δ < 1`. Do not burn time on "prove no deficient values" — it proves something false.
- **Quantifier warning.** The hard quantifier is "for *every* choice of coefficients".
  Existence of good coefficient choices is easy (the July 2026 working report constructs,
  for any exponent sequence, positive coefficients making an infinite-order entire
  function that takes every value infinitely often). A proof must rule out a *bad*
  coefficient choice; a construction of a good one proves nothing.

## 4. Asset inventory — what each asset concretely contributes

| Asset | Concrete contribution to Fabry gaps |
|---|---|
| **This repo (finite-order case, Pólya 1929)** | The full three-step skeleton (§3) with steps 1 and 3 already formalized: `Factor.lean` (`exists_poly_mul_exp`), `Coeff.lean` (power-series ↔ entire, Taylor coefficients of lacunary series), `Recurrence.lean` (ODE coefficient recurrence), `Identity.lean` (iterated derivatives). The only missing step is the crux. Also `Main.infinite_preimage` needs only unbounded differences — the weakest gap input the proof consumes. |
| **514 / 516 entire-function machinery** | 514: proof *patterns* for lacunary entire functions (power-series coefficient manipulation, `HasSum` handling, Taylor extraction) and the CI/packaging pipeline — no lemma 517 consumes directly; the 𝔡 menu is irrelevant here. 516: Fuchs 1963 (formalized by plby) is the closest adjacent theorem — min-modulus ratio `limsup = 1` for the *same* class (Fabry gaps, finite order) — and its proof is the template for the analysis style; Kövari 1965 gives the infinite-order variant under `nₖ > k(log k)^{2+c}`, i.e. the gap/growth tradeoff map. |
| **GRH archive (guide only)** | **Nothing mathematically.** No number theory enters the statement, and no GRH-conditional argument is visible. Listed only to prevent a wasted detour: do not route this problem through GRH. |
| **erdos-855 (Schoenfeld bounds)** | **Nothing directly.** Prime-counting bounds do not touch entire functions. Methodological parallel only (replacing a hypothesis by an explicit unconditional bound). Do not cite it as an asset for 517. |
| **formal-papers-2026** | Infrastructure template only (PaperLib-based formalization pipeline). No Fabry-relevant content identified; its ~3,973 entries were **not** searched for Nevanlinna/Fabry content — a cheap follow-up (`gh search code` for Fabry/Nevanlinna in that repo) before claiming anything. |
| **Mathlib (v4.35.0-rc2, as pinned)** | See §5. Jensen formula, First Main Theorem, counting/proximity functions exist; Second Main Theorem is a **stub**; Wiman–Valiron is **entirely absent**; no entire-function order API; no lacunary/Fabry API. |

## 5. Mathlib gaps, ranked by criticality

Checked firsthand against the Mathlib checkout pinned by this repo (2026-12-08).

**P0 — blocks a route entirely:**

- **Wiman–Valiron theory: entirely absent.** No file, no definition. The W–V route
  (maximum-term / central-index analysis, the classical tool for gap series — see Hayman
  1974, *The local growth of power series: a survey of the Wiman–Valiron method*) cannot
  start without building it. This is the largest formalization lift on the board, but
  also the most reusable.
- **Second Main Theorem: stub only.** `Mathlib/Analysis/Complex/ValueDistribution/
  SecondMainTheorem.lean` says "This file will, in the future, establish the second main
  theorem" and proves only the pointwise separation lemma; the full proof lives outside
  Mathlib. Deficiency theory is absent. (First Main Theorem, characteristic function,
  log-counting and proximity functions *do* exist in `ValueDistribution/`.)
- **No lacunary / Fabry API.** No `Fabry`, no `Lacunary` anywhere in Mathlib. The
  definitions (`HasFabryGaps`, `HasFejerGaps`) come from fc's `HasGaps.lean`, not Mathlib.

**P1 — must be built ad hoc (as this repo already does):**

- **No order/type API for entire functions.** Finite order is defined ad hoc in this
  repo (`‖f z‖ ≤ C exp(‖z‖^ρ)`); fc's `516.lean` has its own `OfFiniteOrder`. Any
  growth-conditioned intermediate theorem needs its own order definitions.
- **No Hadamard factorization for entire functions.** (`Hadamard.lean` is the
  three-lines theorem.) The repo's `Factor.lean` covers the finite-zero case
  (`f = P·e^Q`); the general canonical-product machinery is not in Mathlib.

**Present and usable:**

- **Jensen formula** (`Analysis/Complex/JensenFormula.lean`): circle averages of
  `log‖f‖`, counting functions (`countingFunction_finsum_eq_finsum_add`,
  `MeromorphicOn.circleAverage_log_norm`).
- **Value distribution, first main theorem + Cartan** (`ValueDistribution/
  FirstMainTheorem.lean`, `Cartan.lean`, `CharacteristicFunction.lean`,
  `LogCounting/`, `Proximity/`).
- **Canonical factors / finite Blaschke products on the disk**
  (`CanonicalDecomposition.lean`): disk machinery, marginal for entire functions.
- **Power-series / Taylor / differentiability infrastructure**, already used by
  `Coeff.lean` and `Identity.lean`.

## 6. Attack decomposition, first steps, critical path

### Decomposition (lemma level)

- **L0 (setup).** State main `erdos_517` in `Challenge.lean`, verbatim from fc, proof
  intentionally left open; update `formalization.yaml` scope to record the open target.
- **L1 (warm-up, shippable).** Formalize **Biernacki 1928** (Fejér variant,
  `∑ 1/nₖ < ∞` ⇒ every value infinitely often). This is the known-true theorem on the
  route: it builds the Rouché / dominant-term machinery and, crucially, shows exactly
  where `∑ 1/nₖ < ∞` is used — the point at which the Fabry case must find a weaker
  input. Shippable on its own as a first-machine-checked proof (N2).
- **L2 (research).** The crux (§3): gap rigidity for exponentials, or a counterexample
  direction. Approaches, in order of concreteness: (a) direct coefficient analysis of
  `e^Q` under Fabry gaps — what do long zero-runs in `P·e^Q + w` force on `Q`'s Taylor
  coefficients?; (b) Wiman–Valiron for lacunary series (needs the P0 Mathlib build);
  (c) a quantitative counting-function lower bound (needs the SMT stub filled, and must
  dodge the Murai obstruction — it cannot go through `δ < 1`).
- **L3 (fallback, shippable).** If L2 resists: the strongest *growth-conditioned*
  intermediate theorem — extend the finite-order result to infinite order under a
  maximum-term / gap tradeoff, in the Erdős–Macintyre / Fenton / Kövari spirit
  (e.g. Fabry gaps + a condition on `μ(r)` or on the lower order). This is a real
  theorem shape with literature precedent, not a consolation label.
- **L4 (assembly).** L2 + the existing steps 1 and 3 ⇒ `erdos_517`; package
  Palomar-ready (formalization.yaml + comparator) — submit click stays Sven's.

### First three concrete steps

1. **L0**: add the main statement to `Challenge.lean` (verbatim fc, proof left open)
   and record the open target in `formalization.yaml`. Half a day; unblocks everything
   else being stated against the right target.
2. **L1**: Biernacki 1928 formalization. Read the paper (via later expositions if the
   1928 French original is hard to source), extract the Rouché/dominant-term skeleton,
   formalize against the repo's existing `Coeff`/`Factor` machinery. This is the
   highest-certainty shippable milestone.
3. **L2 scoping**: a one-week research spike on the crux — coefficient analysis of
   `e^Q` under Fabry gaps on paper, before any Lean. Deliverable is a written verdict:
   the crux is (i) provable by route (a)/(b)/(c), (ii) false (counterexample shape), or
   (iii) still open after the spike — with the fallback L3 then becoming the target.

### Critical path

```
L0 (state the target) → L1 (Biernacki: build the analysis machinery, learn where
Fejér is used) → L2 spike (crux: gap rigidity for exponentials) → L4 (assembly)
                                          ↘ if L2 resists → L3 (growth-conditioned
                                             intermediate theorem, shippable)
```

The Wiman–Valiron Mathlib build (P0) is a parallel lane that L2(b) needs but L1 and
L2(a) do not — do not start it before the L2 spike says which route is live.

## 7. Difficulty assessment (honest)

This is a genuine open problem in classical complex analysis, open since Erdős recorded
it in 1961 as a Fejér–Pólya conjecture. The most likely outcomes, in order:

1. **Biernacki formalization (L1)** — high confidence, shippable, N2 (first
   machine-checked proof of a known theorem).
2. **A growth-conditioned intermediate theorem (L3)** — medium confidence, shippable,
   genuine (if modest) new mathematics.
3. **The full conjecture (L4)** — research, no promise. It would be a publishable
   breakthrough; the crux (§3) is the entire difficulty, and it has resisted the field
   since 1961.

Do not promise (3) on any timeline. The setup's job is to make (1) and (2) routine and
to give (3) its sharpest possible formulation.

## Sources (all read firsthand 2026-12-08)

- fc `517.lean`, `516.lean`, `HasGaps.lean` (raw GitHub, google-deepmind/formal-conjectures).
- erdosproblems.com/517; erdosproblemaday.com/report/517 (July 2026 working report);
  board of 1221 Erdős problems (2026-12-07); SciNet 517 page; TheoremDB P100661.
- Murai 1983, Ann. Inst. Fourier 33(3), 39–58 (via the July 2026 report's firsthand
  check); Erdős–Macintyre, Proc. Edinburgh Math. Soc. (2) 10 (1953), 62–70; Fenton 1978,
  ibid. 21, 49–54; Macintyre 1952, Proc. London Math. Soc. (3) 2, 286–296; Edrei 1957;
  Anderson–Binmore 1968/70; Hayman 1974 (Wiman–Valiron survey); Fuchs 1963 (516);
  Kövari 1965 (516 infinite-order variant); Fabry 1896; Pólya 1929 (Math. Z. 29,
  549–640) and 1942.
- Mathlib checkout pinned by this repo (v4.35.0-rc2): `Analysis/Complex/JensenFormula.lean`,
  `Analysis/Complex/ValueDistribution/*`, `Analysis/Complex/CanonicalDecomposition.lean`,
  `Analysis/Complex/Hadamard.lean`.
- This repo: `Challenge.lean`, `Solution.lean`, `Erdos517/*.lean`, `NOTES.md`,
  `formalization.yaml` (commit `f18edb5`).
