# Exact wall: arbitrarily long sparse doubling cascades
2026-12-11. WRITTEN theorem and exact rational regression, not a Lean-certified result, resolution, or historical priority claim.

## Scan and pinned spec
Canonical formal-conjectures main cf60de791cff8b8c2fb55d4d0c1f30359bb52047, AGENTS.md blob 0e9ed03d43828254182649b4f99e02c3832305dd, exact source statement FormalConjectures/ErdosProblems/517.lean blob 41f277cb76d31a525d257cbb79e27149207ec11a. Its full target is: for strictly increasing n with n_k/k -> infinity, nonzero a_k and a series sum at every complex z, every complex fiber is infinite. Research base erdos-517 d24e9cef225b06b53eb17676804358a07226b9b7. Read main RECIPROCAL-REFLECTION-DEFECT.md, ADJACENT-GAP-DENSITY.md, BOREL-RESIDUE-RIGIDITY.md, coefficient-tail-obstruction/PROOF.md and barrier-517/BARRIER-517.md; screened eight open PR descriptions including #13, #18. The closest prior construction is RECIPROCAL-REFLECTION-DEFECT.md section 2: isolated sparse thin-annulus sections. The present wall imposes every member of a consecutive dyadic cascade of arbitrary length and every cutoff between them, and explicitly forces dense repair subsequences. No outside search, literature or Palomar duplicate check under the campaign restriction; no claim of novelty beyond the inspected scope. This is not a Palomar target.

Backward skeleton for the main target: finite fiber -> P exp G -> exclude zero upper Taylor-support density for every nonpolynomial P exp G. A potential sufficient bridge would force a density rebound from a finite run of thin-annulus sections. Test the uniform finite-horizon version before trying to certify it. Our construction falsifies the claim that there is a uniform finite doubling horizon ruling out sparse concentration, even with fixed first logarithmic coefficient. It does not falsify eventual density rebound or full-support sparsity rigidity.

## Theorem (written)
Given integers K_j >= 0 (unbounded allowed), epsilon_j in (0,1/4) and eta_j > 0 tending to zero, there exist a zero-free transcendental entire F=exp G with F(0)=F'(0)=1, increasing integers N_j, and radii R_j tending to infinity, such that:
1. Each exact Taylor section T_(2^k N_j), 0 <= k <= K_j, has degree 2^k N_j, all of its roots in R_j(1-epsilon_j)<|z|<R_j(1+epsilon_j), and between these sections the only new supported indices are the dyadic degrees themselves.
2. For every integer cutoff t in [N_j,2^K_j N_j], #supp(F) intersect [0,t] / t <= eta_j.
3. The upper natural density of the Taylor support is 1.

In particular one can prescribe arbitrarily long runs in a single function; exact nestedness, full annular concentration, a nonzero fixed first logarithmic coefficient, and sparsity at every intermediate cutoff in these runs are simultaneously possible. This theorem concerns P=1, sufficient to falsify any putative universal finite-fiber obstruction that includes P=1.

## Proof
Start with G_0(z)=z, B_0=1, R_0=1. Inductively G_(j-1) is a polynomial of degree <=B_(j-1), G_(j-1)(0)=0, and its jet through B_(j-1) is locked. Write H=exp G_(j-1). Fix R=R_j>max(4j,2R_(j-1)), r=R(1-epsilon_j)>2j, s=R(1+epsilon_j), m=min_{|z|<=r}|H(z)|>0, delta=2^(-j-5).

Choose M>B_(j-1) sufficiently large that the Taylor polynomial of H through M differs from H by less than delta*m/2 uniformly on |z|<=r, and (M-B_(j-1))/(M+1)>1-2^(-j). This follows from entire Taylor convergence. Make each zero coefficient in indices B_(j-1)+1,...,M nonzero by adding a positive real coefficient of size delta*m/[4(M+1) max(1,r)^t] at index t. The aggregate perturbation is at most delta*m/4 on the disk. Call the resulting polynomial A. It agrees with H through B_(j-1), has all coefficients in that repair block nonzero, and |A-H|<delta*m on the disk. There is no constraint on later coefficients.

Let u=r/R<1 and x=s/R>1, and C=max_{|z|=s}|A(z)|. Choose an integer N>M so large that
    u^N/(1-u)<delta*m,
    x^N>4 max(1,C),
    (M+2)/N<=eta_j.
All are possible regardless of K=K_j. Set d_k=2^k N and B_j=d_K. For each k define
    T_k(z)=A(z)+sum_{i=0}^k (z/R)^(d_i).
On |z|<=r, the total added terms are bounded by u^N/(1-u) (distinct positive integer exponents). Thus |T_k/H-1|<2delta. The strict inequality implies no zeros on or inside r. On |z|=s, divide by the magnitude x^d_k of the leading monomial. The A contribution is <=C/x^N<1/4, and the earlier monomial contribution is <=sum_{h>=1} x^(-hN)=1/(x^N-1)<1/3 since every exponent difference is a distinct positive multiple of N. By Rouche all d_k zeros are inside s. All lie strictly outside r, so the full annular assertion holds simultaneously. This estimate is uniform in K.

For t in [d_k,d_(k+1)) (and the last endpoint), the support count is at most M+1+(k+1). Since k+1<=2^k, division by t>=2^k N gives at most (M+2)/N. No intermediate coefficient between the displayed monomials is required. At the repair cutoff M, density is at least (M-B_(j-1))/(M+1)>1-2^(-j), using denominator M+1 for natural density.

On |z|<=r take L=G_(j-1)+log(1+(T_K/H-1)) with the power series logarithm at 1. The correction is analytic on a neighborhood of this disk and bounded by 4delta there, by summing its convergent series. Take G_j to be the Taylor truncation of L through B_j. The correction vanishes through B_(j-1): T_K and H have identical jets there, division by the unit H preserves this, and the log series preserves the order of vanishing. Formal exponentiation then gives exp G_j = T_K modulo z^(B_j+1). As G_(j-1) has degree <= B_(j-1), Cauchy bounds give sup_{|z|<=j}|G_j-G_(j-1)| <=4delta/(1-j/r)<=8delta. The sum over j converges. Consequently G_j converges uniformly on every compact disk to an entire G. Every locked jet is preserved in the limit (Cauchy coefficient formula), so F=exp G has exactly all the stated sections and repair blocks. The initial jet fixes F(0)=F'(0)=1. The infinitely many supported d_K imply transcendence. The repair blocks force upper density 1, and the sparse runs force lower density 0. This completes the written proof.

## Bridge / reflect
The source construction of isolated sparse sections supplies the local logarithm repair plan, not proof status. Crossed here in writing: shared inner radius, uniform outer dominance across all dyadic truncations, exact finite-jet preservation, and compact convergence. No new mathematical dependency is assumed. The infinite upper density is enforced, not inferred from cofinal sparsity. This is not a counterexample to the full conjecture, nor to a function-dependent eventual rebound bound. A bound depending on the specific function, location, or history may evade this wall. R_j is chosen freely and constant within a cascade; the construction does not meet a hypothesis of strict radius growth within each run. No theorem about such growth is falsified. No finite certificate substitutes for the analytic compact convergence step.

## Exact rational regression
Run with Python 3; no floating point. The following exact script was executed locally. Output: 21 dyadic prefix certificates passed; perturbation pair, K=0, null and boundary checks passed. It verifies explicit sufficient inner/outer inequalities for a single finite stage with H=exp z (e^(-3)>1/27 via e<3), not the infinite theorem. The perturbation pair adds a small nonzero coefficient between two dyadic degrees and checks that the annulus inequalities survive; it is not a new sparsity assertion. The null control 1+z^n satisfies outer dominance but all roots have modulus 1, so inner control cannot be dropped.

```python
from fractions import Fraction as Q
from math import factorial

r, R, s, M, n = 3, 4, 5, 20, 128
u, x = Q(r,R), Q(s,R)
tail = Q(r**(M+1), factorial(M+1)) / (1-Q(r,M+2))
inner = u**n/(1-u)
Aouter = sum(Q(s**j,factorial(j)) for j in range(M+1))
assert tail + inner < Q(1,27)
assert x**n > 4*Aouter and x**n > 4
checks=0
for K in (0,1,2,5,8):
    ds=[n*2**k for k in range(K+1)]
    for k,d in enumerate(ds):
        lower = Aouter/x**d + sum(x**(h-d) for h in ds[:k])
        assert lower < 1
        assert Q(M+2+k,d) <= Q(M+2,n)
        perturb = Q(1,2**20)
        assert tail+inner+perturb*u**(n+1) < Q(1,27)
        if k:
            assert lower+perturb*x**(n+1-d) < 1
        checks+=1
assert 1 < s**n and r > 1
assert Q(M+2,1) > 1
print(f'{checks} dyadic prefix certificates passed; perturbation pair, K=0, null and boundary checks passed')
```

## Certification and next flip
No local Lean or Lake executable; no kernel replay, axiom audit or exact-head CI receipt for this written argument. No Lean changes, solved-status changes, submission, or auto-merge. Rank next: (1) force cumulative density rebound using all scales and quantitative repair cost, not a finite window; (2) determine whether a joint radius-growth and support-budget inequality can enforce such a cost; (3) formalize the finite geometric-series and exact logarithmic-jet bridge when toolchain is available. The decisive unresolved gap remains positive upper support density for every nonpolynomial P exp G.
