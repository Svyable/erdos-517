# A coefficient-tail obstruction to finite fibers

2026-12-08. Written mathematical research, not a kernel-checked theorem or a priority claim. This builds on the [sparse Mahler root-escape proof](../mahler-fejer-root-escape/PROOF.md). It avoids growth order, maximum modulus, Harnack, and factorization of the entire function. The aim is a directly testable inequality coupling the coefficient decay envelope and the reciprocal support.

## 1. Setup and theorem

Let F(z)=sum b_j z^j be transcendental entire. Write E={j>=0:b_j!=0}, s=min E, P_N=sum_{j<=N} b_j z^j and

    S(N)=sum_{j in E, 0<j<=N} 1/j,
    sigma(N)=inf_{j in E, j>N} (-log|b_j|)/j.

Entirety implies sigma(N)->infinity. Suppose F has at most D zeros counted with multiplicity. In particular D>=s. For every fixed supported m>D there is a finite constant C(F,D,m) such that, for every sufficiently large integer N,

    sigma(N) <= (m/(m-D)) S(N) + C(F,D,m).                 (A)

Consequently S(N)->infinity and

    limsup sigma(N)/S(N) <= 1.                             (B)

Thus any transcendental entire f with limsup sigma_f(N)/S_f(N)>1 takes every finite value infinitely often (interpret bounded positive S via sigma->infinity). Subtracting a value changes neither envelope nor positive support once N>=0. The coefficient test includes the Fejer case, but does not require reciprocal summability. This is a necessary condition for counterexamples, not a sufficient one.

## 2. Radial minimum lemma

For any nonzero complex polynomial P(z)=b_s z^s prod_{i=1}^{d-s}(1-z/alpha_i) with alpha_i!=0 and any R>0, some radius r in [R,2R] satisfies

    min_{|z|=r} |P(z)| >= |b_s| R^s exp(-C0 (d-s)),        (C)
    C0=2+log 4.

Proof: put t=r/R and u_i=|alpha_i|/R. For |z|=Rt the reverse triangle inequality gives |1-z/alpha_i|>=|1-t/u_i|. If u_i<=1/2, the latter is >=1; if u_i>=4 it is >=1/2. Otherwise u_i<4, and

    max(0,-log|1-t/u_i|) <= log 4 + max(0,-log|t-u_i|).

The integral of the last maximum over t in [1,2] is at most the integral over [u_i-1,u_i+1], namely 2. The singularities are integrable. Integrating and summing over i, the average of the sum of negative logs is at most C0(d-s). Some t away from every singularity attains at most this bound (the constant-sum case is immediate; otherwise the integrable sum cannot be strictly greater almost everywhere). The product bound and r>=R give (C). The monomial case is immediate.

This is a deliberately coarse bound, linear in the degree and independent of root separation or coefficients.

## 3. Root quantile and Rouché: proof of (A)

From the earlier root-escape theorem, for each fixed supported m>D and N>=m,

    R_{D+1}(P_N) <= C1 exp(a S(N)),   a=m/(m-D),

where C1>0 depends only on F,D,m. Choose R=2 max(1,C1) exp(a S(N)). Then every circle with radius in [R,2R] contains at least D+1 zeros of P_N strictly inside. Let d=deg P_N<=N and choose the radius from (C). Since R>=2,

    min_{|z|=r}|P_N(z)| >= |b_s| exp(-C0 N).

For all j>N with b_j!=0, |b_j|<=exp(-sigma(N) j). If sigma(N)>=log(2R)+C0+2, the uniform tail bound on |z|=r<=2R is

    |F(z)-P_N(z)|
       <= sum_{j>N} exp(-(C0+2)j)
       = exp(-(C0+2)(N+1))/(1-exp(-(C0+2))).

For sufficiently large N this is strictly less than the displayed lower bound on |P_N|. Rouché then gives at least D+1 zeros of F in the disk, contradicting the hypothesis. Thus sigma(N)<log(2R)+C0+2 for sufficiently large N. This is (A), with explicit additive constant log(4 max(1,C1))+C0+2. If S is bounded, (A) contradicts sigma->infinity. Otherwise divide by S(N), take limsup and then let m tend to infinity through the support. This proves (B).

## 4. Finite-cutoff certificate and refinement

The fixed-m root escape proof in the preceding note actually gives a finite bound before expanding logarithms. Choose delta in (0,1) such that sum_{j>s}|b_j|delta^(j-s)<|b_s|; it certifies no nonzero roots of any Taylor truncation in |z|<=delta. For N>=m>D>=s set

    B_m(N)=|b_m| prod_{j in E, m<j<=N}(1-m/j),
    H=|b_s| delta^(-(D-s)),
    Q(N)=max(1, min_{m in E, D<m<=N} (H/B_m(N))^(1/(m-D))).

Then R_{D+1}(P_N)<=Q(N): apply the sparse Mahler lower bound at the root quantile and the Jensen upper bound H r^D if r>1. The case r<=1 is automatic. Choose R=2Q(N). If J=min(E intersect (N,infinity)) is the next supported index and h=sigma(N)-log(2R)>0, the tail is bounded by exp(-hJ)/(1-exp(-h)). Therefore the strictly checkable inequality

    exp(-hJ)/(1-exp(-h)) < |b_s| R^s exp(-C0 (d-s))        (D)

certifies at least D+1 zeros of F inside radius 2R=4Q(N). This uses only the prefix coefficients, an inner-root exclusion certificate, and a certified global tail envelope. Numerical finite-jet evidence without a tail envelope does not certify zeros of F.

The estimate improves when the next exponent J is much larger than d. For instance it suffices to take h>=1+(C0(d-s)+max(0,log(2/|b_s|)))/J, since R>=1, 1/(1-e^-1)<2 and the strict inequality follows. This is an exact-prefix, non-asymptotic refinement of (A).

## 5. Sharpness, useful territory and the remaining obstruction

For F=exp(z^p) with positive integer p, b_{pj}=1/j!, so S(N)=H_floor(N/p)/p and sigma(N)=log((floor(N/p)+1)!)/(p(floor(N/p)+1)). The sequence log(j!)/j increases, since it is the average of increasing log k. Stirling or elementary integral bounds give sigma(N)/S(N)->1. Thus the constant in (B) is sharp for general transcendental entire functions with finite zero set. This example is not Fabry.

On any infinite support with divergent reciprocal sum, taking b_j=exp(-2j S(j)) on positive supported j produces an entire series with sigma(N)>=2S(N). Every value is attained infinitely often by the criterion, even if the support has Fabry gaps. For comparison b_j=exp(-j sqrt(S(j))) is also entire and can satisfy (B): on successive cutoffs N in the divergent case, S(J)<=S(N)+1/J and sigma(N)=sqrt(S(J)), so sigma(N)/S(N)->0. Hence Fabry support and entirety alone do not contradict (B). The unresolved task is to exploit actual complex cancellations from F'/F being meromorphic with only finitely many poles, not simply to strengthen a support-only estimate.

The finite-prefix certificate and (A) are derived from the earlier Mahler inequality, not independent of that inequality. No claim that this criterion is incomparable with all existing growth-dependent criteria; a literature and implication audit remains necessary.

## 6. External proof status and verification boundary

[Conjectures.io receipt, December 7, 2026](https://conjectures.io/results/aadf8628-bd7f-4665-b75b-91f841128c5c) displays a claimed full Lean verification by Jordan, with the unrestricted target, standard permitted axioms and no independent NanoDa run. [Independent claim tracker](https://isitsolved.com/claims/3843) reports no independent checks as of this inspection. The actual submitted proof source was not available in the public receipt inspected here; this note does not assert reproduction or refutation of that result.

Background: [Murai, 1983](https://doi.org/10.5802/aif.930), including the classical Fejer/Biernacki result and the Fabry deficiency-one construction. The reciprocal root estimate is related to classical sparse polynomial zero bounds, so priority is not asserted. All arguments here are written, not Lean-checked. Next: formalize radial minimum via integrability of log distance (or find a simpler constructive separation bound), and combine with the existing ranked Mahler and Hankel reductions.
