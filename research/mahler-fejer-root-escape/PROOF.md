# Sparse Mahler elimination: Fejér gaps, Taylor-root escape, and local growth

Research note, 2026-12-08. Written proofs only; not a Lean receipt or a claim of novelty. The unrestricted Erdős #517 remains open. The Fejér-gap conclusion is classical (Fejér/Biernacki); the contribution here is a compact proof route and quantitative necessary conditions for finite fibers.

References: [problem and historical attributions](https://www.erdosproblems.com/517); [Murai, 1983](https://doi.org/10.5802/aif.930) (stronger deficiency theorem under Fejér gaps); [Dobrowolski–Smyth, sparse Mahler coefficient bounds](https://arxiv.org/abs/1606.04376); [Mahler derivative inequality, discussion](https://doi.org/10.1112/blms/bdp104). These are not an exhaustive priority search.

## 1. Two elimination estimates

Write M(Q) for multiplicative Mahler measure on the unit circle and E for the finite support of a nonzero complex polynomial Q. The classical derivative inequality is M(Q') <= deg(Q) M(Q). Mahler measure is unchanged by multiplication by a monomial, and by reversal of a polynomial at its degree.

If n=max E>m in E, then T_n Q=Q-z Q'/n has measure at most M(Q): it is the reversal, at degree n-1, of the derivative of the reversal of Q divided by n. (Reversal at an upper bound on degree also preserves measure.) The coefficient at index j is multiplied by 1-j/n. The top term vanishes, and all others survive. Repeating until m is the top exponent gives

    M(Q) >= |b_m| prod_{j in E, j>m} (1-m/j).                 (1)

Also, for k=|E|,

    |b_m| <= 2^(k-1) M(Q).                                   (2)

Indeed, divide out the lowest monomial z^l, with n the highest index, so the degree is n-l. Eliminating the top by the preceding operator preserves the fraction (n-m)/(n-l) of the target coefficient. Eliminating the bottom by the normalized derivative preserves the fraction (m-l)/(n-l), shifting the target index by one in the shifted polynomial. At least one fraction is >=1/2. Choose that operation, reducing the number of terms by exactly one while not increasing measure. Induction proves (2). The stronger known bound of Dobrowolski–Smyth is not needed.

## 2. Growth-independent Taylor-root escape bound

Let F(z)=sum b_j z^j be transcendental entire, s its order of vanishing at 0, E its positive coefficient support, S(N)=sum_{j in E,j<=N} 1/j, and P_N its Taylor truncation. Fix integers D>=s and m>D with b_m nonzero. For N>=m, let R_{D+1}(N) be the (D+1)-st smallest root modulus of P_N, counting multiplicity. There is a constant C(F,D,m)>0, independent of N, such that

    R_{D+1}(N) <= C(F,D,m) exp(m S(N)/(m-D)).                 (3)

Proof: choose delta in (0,1) small enough that sum_{j>s}|b_j| delta^(j-s)<|b_s|. Every truncation with N>=s has exactly s roots at 0 and no other roots in |z|<=delta, by the triangle inequality after dividing by z^s. Put r=R_{D+1}(N). If r<=1 the claim is automatic with C>=1. Otherwise the root formula (or Jensen's formula) gives

    log M(P_N(r z))
      = log |b_s| + s log r
          + sum_{alpha != 0, |alpha|<r} log(r/|alpha|)
      <= D log r + log|b_s| + (D-s) log(1/delta).

Roots on the boundary contribute zero, and strictly fewer than D+1 roots lie inside. On the other hand, (1) gives

    log M(P_N(r z)) >= log|b_m| + m log r - m S(N) - C_m,

where C_m is finite: the sum over all integers j>m of [-log(1-m/j)-m/j] converges by the O_m(j^-2) tail. Combining gives (3).

If S(N) diverges, taking the limsup of log(max(1,R_{D+1}(N)))/S(N) in (3), then letting the supported m tend to infinity, gives a bound <=1 for every fixed D. If S(N) is bounded, (3) bounds all fixed root quantiles uniformly in N.

## 3. Fejér variant: complete classical written proof

If S(infinity)<infinity and F has only D zeros counted with multiplicity, choose a radius r strictly larger than all their moduli and the uniform bound in (3). Uniform convergence of Taylor truncations on |z|=r and nonvanishing of F on the circle imply, by Rouché, that P_N has exactly D zeros in the disk for all sufficiently large N. But (3) puts its (D+1)-st root strictly inside that disk, contradiction. Apply this to F=f-w for arbitrary w; subtracting w changes no positive coefficient and hence does not change S. This proves infinitely many distinct preimages, since zeros of a nonzero entire function have finite multiplicities.

This proof uses neither finite order nor factorization of F. It is a candidate route to formalizing the Fejér variant, not a new discovery of that classical theorem.

## 4. Quantitative obstruction with a moving truncation

Now suppose F has only D zeros counted with multiplicity, so F=P exp g, P monic of degree D and g entire. Set L(t)=log max_{|z|=t}|F(z)|. Then L(t)/log t tends to infinity, by Cauchy's estimate at each fixed nonzero Taylor coefficient of arbitrarily high degree.

Fix lambda>1, let R=lambda r and rho=sqrt(lambda) r. On |z|=R, eventually |P(z)|>=1, so Re g<=L(R) on the closed disk by the maximum principle. Harnack applied to L(R)-Re g (or add an arbitrarily small positive constant) gives, for |z|=rho,

    Re g(z) >= -(K-1)L(R) + K Re g(0),
    K=(R+rho)/(R-rho)=(sqrt(lambda)+1)/(sqrt(lambda)-1).

For large r also |P(z)|>=1 there. Thus min_{|z|=rho}|F(z)| >= exp(-(K-1)L(R)+K Re g(0)). The Cauchy tail estimate is

    sup_{|z|=rho}|F(z)-P_N(z)|
       <= exp(L(R)) (rho/R)^(N+1)/(1-rho/R).

Take N=ceil(C_lambda L(R)) with C_lambda=(K+1)/log(R/rho), a positive constant depending only on lambda. The tail divided by the minimum modulus tends to zero; in particular it is <1/2 for all sufficiently large r. Hence

    log M(P_N(rho z)) = D log rho + Re g(0) + O(1).          (4)

Here the circular mean of log |P| is exactly D log rho outside all its roots and the mean of Re g is Re g(0). The bounded error follows from the uniform relative approximation (and in fact tends to zero). This also ensures P_N has exactly D roots inside |z|=rho.

Using (1) and (4) at any fixed supported m>D yields

    (m-D) log rho <= m S(N) + O_{F,m}(1).

Let m tend to infinity after the liminf in r. Since log rho/log r tends to 1,

    liminf_{r->infinity} S(ceil(C_lambda L(lambda r)))/log r >= 1.   (5)

For lambda=4, one can take the smaller constant 4: K=3 and log(R/rho)=log 2, so instead use rho=r, R=4r, K=5/3 and 4 log 4>K. The same proof works. The displayed general C_lambda deliberately leaves slack.

## 5. Additional frontier: rapid variation, not merely infinite lower order

Let A(N)=# {j<=N : b_j != 0}, counting also the constant if present. Applying (2) to P_N(rho z) and using (4), its largest coefficient is at most 2^(A(N)-1) exp(D log rho+O(1)). At radius r<rho the geometric series bounds the polynomial by this largest coefficient divided by 1-r/rho. The tail at radius r is at most the tail bound at rho, which tends to zero since C_lambda log(R/rho)=K+1>1. Therefore

    L(r) <= (A(ceil(C_lambda L(lambda r)))-1) log 2
                    + D log r + O_{F,lambda}(1).           (6)

For Fabry gaps A(N)=o(N), while log r=o(L(lambda r)). Consequently every hypothetical finite-fiber Fabry-gap counterexample must obey, for every fixed lambda>1,

    L(r)/L(lambda r) -> 0.                                 (7)

Equivalently log maximum modulus is rapidly varying. This excludes any candidate with a cofinal sequence of radii on which the ratio L(lambda r)/L(r) is bounded for even one lambda>1, including irregular infinite-lower-order candidates with such subsequences. The same conclusion holds for f rather than F because |M_f(t)-M_F(t)|<=|w| and L(t) tends to infinity. It is strictly stronger as a growth requirement than infinite lower order alone: a positive convex function of log r can have infinite lower order while exhibiting long linear intervals on which its ratio over a fixed log-radius increment tends to one. No assertion is made that this latter example has Fabry support or a finite fiber.

Equations (5) and (6) give different support-dependent bounds on candidate growth. Neither rules out arbitrarily rapidly growing entire functions; the coefficients are unconstrained in size beyond entirety. No full solution follows.

## 6. Formalization and adversarial checks

* Existing Mathlib documentation: https://leanprover-community.github.io/mathlib4_docs/Mathlib/Analysis/Polynomial/MahlerMeasure.html. Check the repository pin, not just the latest docs. The derivative inequality and circle-mean bridge need explicit inventory; do not introduce them as axioms.
* A possible proof of the derivative inequality: normalize the factored polynomial to Mahler measure one using factors z-a for |a|<=1 and 1-bz for |b|<=1, up to a unit scalar. The derivative's log Mahler measure is subharmonic in each b parameter by integration of log modulus; apply the maximum principle one parameter at a time. On the boundary all roots lie in the unit disk; Gauss–Lucas places the derivative roots there too and its leading coefficient has modulus deg Q. Handle identically zero derivative and logarithmic singularities explicitly (e.g. regularized subharmonic integrals). This is a proof blueprint, not yet a checked Lean proof.
* Next exact targets: reversal/derivative contract; finite support induction (1) and (2); root formula at scale r including roots at the origin and on the boundary; Taylor uniform convergence and Rouché; then Harnack and (5)–(7).
* Regression example: F=e^(z^p), positive integer p, has S(N)=(1/p) H_floor(N/p), where H_k is the harmonic sum. L(4r)=(4r)^p, so (5) at scale 4 gives asymptotic equality, showing that the leading constant 1 in the general (non-Fabry) obstruction cannot be increased. Its support has positive density and (7) is not asserted.
* Do not substitute deficiency-one exclusion for finite valence. Murai's Fabry-gap deficiency-one example prevents that stronger strategy.
* Known results and written derivations are not claims of novelty or independent peer review. No Lean build was run for this note. The next bottleneck for the unrestricted case is to rule out (or construct) a zero-density-support P exp g with rapidly varying L and divergent reciprocal support satisfying (5) and (6).
