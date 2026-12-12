# Large-modulus Fourier collision wall for Erdős #517

**Label:** WRITTEN finite theorem + COMPUTATIONAL regressions; not Lean-certified, not a solution, not a historical novelty claim.

## Pins, scan, specification

- Formal-conjectures main AGENTS.md blob `0e9ed03d43828254182649b4f99e02c3832305dd`; target `FormalConjectures/ErdosProblems/517.lean` blob `41f277cb76d31a525d257cbb79e27149207ec11a`. Exact target: a transcendental entire series with nonzero coefficients and strictly increasing exponents satisfying n_k/k -> infinity assumes every complex value infinitely often.
- Research base `Svyable/erdos-517` main `d24e9cef225b06b53eb17676804358a07226b9b7`. Screened nine open PR descriptions and read PR #13's exact patch. PR #13 concerns Fejér energy of *reciprocal roots*, not the Taylor coefficient residue-projection identities treated here. PR #37 (merged research note, written status) constructs sparse doubling cascades inside a zero-free entire function, with intervening dense repairs. No outside literature, Jordan monitoring, or Palomar lookup.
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

## Sharp bipartite transport and density-zero null (stronger result)

Let k_- be the number of supported indices n with 2n<N, and k_+ the
number with 2n>N. The middle coefficient, if N is even, belongs to neither
side. Put M=ceil(N/2), E=sum |a_n|^2>0 and E_q=(1/q)sum_t |A_q(t)|^2.
Every pair at distance q>N/2 necessarily joins the two strict half-intervals.
Therefore the exact collision decomposition is

    E_q-E=2 Re sum_(n in S_-, m in S_+, m-n=q) a_m conjugate(a_n).

The sum of absolute defects over the entire modulus interval obeys

    D := sum_(q>N/2)^N |E_q-E|
       <= 2 (sum_(S_-)|a_n|)(sum_(S_+)|a_m|)
       <= 2 sqrt(k_- k_+) sqrt(E_- E_+)
       <= sqrt(k_- k_+) E
       <= (k/2) E.                                            (3)

The first bound is the triangle inequality applied *after* exact
roots-of-unity orthogonality; every wide pair is counted once, with no
independence hypothesis. The second is Cauchy-Schwarz on each half, and
the third is 2 sqrt(E_- E_+) <= E_-+E_+ <= E. Divide by M E:

    (1/M) sum_(q>N/2)^N |E_q/E-1|
       <= sqrt(k_- k_+)/M <= k/(2M) <= k/N.                    (4)

The exceptional-modulus count strengthens in parallel to

    #{q>N/2:E_q can have a collision} <= k_- k_+ <= floor(k²/4).  (5)

The word "can" is support-based: if weights cancel inside a residue class,
E_q-E may still be zero. The count refers to actual support collisions,
not necessarily nonzero energy defects.

**Sharpness in both senses.** For integers a,b>=1 let N=2ab, place indices
L={0,...,a-1} and H={N-aj:0<=j<b}, each with coefficient 1. Every pair
(i,N-aj) has distinct difference N-aj-i, and these differences fill
{ab+1,...,2ab} exactly. Thus every M=ab tested modulus collides once,
E=a+b, E_q=E+2, and D=2ab. Choosing a=b=s yields k=2s,
N=2s² and equality in (3), (4), (5). In particular the o(sqrt N)
hypothesis for the *fraction of collision-free moduli* in the earlier
result is order-sharp: k proportional to sqrt N can make **every** q
exceptional. Yet averaged relative energy still tends to its baseline.

**Asymptotic consequence.** For *any* coefficients, including wildly
varying magnitudes and phases, if k(N)/N->0 then

    (1/M)sum_(q>N/2)^N |E_q/E-1| -> 0.

Fabry support implies k(N)=o(N). Indeed for any constant C>0, eventually
n_j>=C j; if n_j<=N then j<=N/C, up to a finite initial count. Thus even
for a hypothetical finite-fiber entire function, the unweighted
average of these normalized coefficient Fourier energies is forced
to be asymptotically generic. This is a **no-go for density rebound
from that averaged energy statistic alone**, not a no-go for methods
that couple coefficients with logarithmic-derivative moments, annular
root transport, or radii/cutoffs. It does not give a Fabry counterexample,
and it does not replace positive upper density by lower density.

The original bound on the *fraction of collision-free moduli* requires
k=o(sqrt N); equation (4) needs only k=o(N) because it controls the
magnitude of the average defect, not the existence of collisions.
These distinct conclusions must not be conflated.

### Reproduction and certification boundary

    python3 research/large-modulus-fourier-wall/weighted_moment_wall.py
    # PASS 1190 exact Gaussian-integer tests; sharp equality at 20 balanced designs

The added tests check the exact bipartite identity and squared sharp
bound without floating-point approximations, including N=1, q=N,
even-midpoint exclusions, dense/sparse supports, complex weights,
perturbation pairs, and a= b=1..20 equality certificates. This is
a written finite proof with computational regression, not a kernel-certified
Lean theorem or an analytic resolution of the main conjecture. Exact-head
CI status must be checked independently after each commit.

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
