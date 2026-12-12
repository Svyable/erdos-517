# Large-modulus Fourier collision wall for Erdős #517

**Label:** WRITTEN finite theorem + COMPUTATIONAL regressions; not Lean-certified, not a solution, not a historical novelty claim.

## Pins, scan, specification

- Formal-conjectures main AGENTS.md blob `0e9ed03d43828254182649b4f99e02c3832305dd`; target `FormalConjectures/ErdosProblems/517.lean` blob `41f277cb76d31a525d257cbb79e27149207ec11a`. Exact target: a transcendental entire series with nonzero coefficients and strictly increasing exponents satisfying n_k/k -> infinity assumes every complex value infinitely often.
- Research base `Svyable/erdos-517` main `d24e9cef225b06b53eb17676804358a07226b9b7`. Screened nine open PR descriptions and read PR #13's exact patch. PR #13 concerns Fejér energy of *reciprocal roots*, not the Taylor coefficient residue-projection identities treated here. PR #37 (draft) constructs sparse doubling cascades inside a zero-free entire function, with intervening dense repairs. No outside literature, Jordan monitoring, or Palomar lookup.
- Backward skeleton: finite fiber -> f-w=P exp G -> exclude zero **upper** Taylor-support density. Specific bounded attack: can root-of-unity projection second moments over moduli q~N force coefficient density, without probabilistic independence? The next missing lemma must couple spectral information to analytic zero-freeness across *all* cutoffs.

## Theorem (first-principles finite identity)

Fix N>=1, S subset {0,...,N} of size k, and complex weights a_n for n in S. For each integer q satisfying N/2<q<=N let omega=exp(2 pi i/q) and A_q(t)=sum_(n in S) a_n omega^(tn) for t=0,...,q-1. Then

    (1/q) sum_(t=0)^(q-1) |A_q(t)|²
      = sum_(n in S)|a_n|²
        + 2 Re sum_(n,n+q in S) a_(n+q) conjugate(a_n).       (1)

Call q exceptional if two elements of S differ by exactly q. Summing collision multiplicities over N/2<q<=N gives precisely the number of unordered pairs of S at distance >N/2. Consequently at most binom(k,2) of the ceil(N/2) tested moduli are exceptional. At every other modulus (1) is *exactly* the position- and phase-blind squared norm.

For indicator weights a_n=1 and occupancy c_q(r)=#{n in S:n≡r (mod q)},

    sum_(r=0)^(q-1) (c_q(r)-k/q)²
      = k-k²/q+2 #{ {n,m} subset S : |m-n|=q }.             (2)

In particular the fraction of exceptional q is bounded by

    binom(k,2)/(N-floor(N/2)) = O(k²/N).

For a sequence with k=o(sqrt N), this fraction vanishes. No independence, residue-return bound, or phase genericity has been used.

### Proof and boundary

Expand |A_q(t)|², interchange finite sums, and use (1/q)sum_t omega^(t(n-m))=1 if q divides n-m and 0 otherwise. Since |n-m|<=N<2q, divisibility is equivalent to n=m or |n-m|=q. Separating diagonal and two orientations of the off-diagonal yields (1). Every unordered pair at distance >N/2 determines exactly one q, proving the exceptional bound. For indicator weights, (1) equals sum_r c_q(r)²=k+2C(q); expand the centered square to obtain (2). q=N/2 must be excluded, because separation 2q could then occur.

## Precise obstruction and non-transfer ledger

This does NOT imply a lower bound for k. In fact, for k=o(sqrt N), nearly every q~N has a completely generic Fourier second moment even for an arbitrary sparse polynomial, independently of zero-freeness. Therefore any route treating the small exceptional-modulus set or the occupancy variance alone as a density rebound is falsified.

A stronger entire-function adversary follows **only at WRITTEN status** from draft PR #37. Its stage-j first remote exponent N_j is freely chosen after repair degree M_j and cascade length K_j. Strengthening that choice to

    N_j > j^4 (M_j+K_j+3)^2

preserves its earlier strict annulus inequalities and ensures for every intermediate cutoff t in [N_j,2^K_j N_j] that (#support through t)²/t<j^(-4). Thus its zero-free entire construction (whose **upper** Taylor-support density is 1 because of repair blocks) has asymptotically generic large-modulus Fourier energy simultaneously throughout arbitrarily long doubling runs. This inherits PR #37's written, non-kernel status and is **not** a counterexample to Erdős #517.

The inspected source is a proof-plan bridge only, not a transfer of proof status. Positive upper density for all genuine P exp G with zero upper support density remains unproved. A useful next flip would use the actual zF'/F moments or reflected root information together with cross-cutoff coefficient constraints, beyond this null support-only second moment.

## Checks / replay

```sh
python research/large-modulus-fourier-wall/large_modulus_moments.py
# PASS: 1266 exact support/weighted Parseval-proxy tests; lacunary exceptional moduli=130, wide pairs=130
```

The deterministic integer and Gaussian-integer tests include N=1 and q=N, odd thresholds, full and singleton support, signed and complex perturbation pairs, and a remote spike against a low coefficient block at N=2^19. They test the exact finite algebraic equalities, not an unrestricted analytic theorem. No Lean/Lake executable was present in the local execution environment; `lake --wfail`, `#print axioms`, and exact-head CI were not run. Zero new Lean theorem declarations; no admissions or altered source statements. No external outreach/submission.
