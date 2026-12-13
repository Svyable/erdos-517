# Confluent repair filtering at multiple section roots

**WRITTEN supporting inequality and exact finite-jet obstruction; unrestricted #517 remains open.** 2026-12-13.

## Scan, specification and gaps

Canonical AGENTS.md main blob 0e9ed03d43828254182649b4f99e02c3832305dd; exact FormalConjectures/ErdosProblems/517.lean main blob 41f277cb76d31a525d257cbb79e27149207ec11a; own main 5cf834053745f20239324e5d5ca9f10b33d66ce3. Read the canonical standard, exact statement, README, adjacent-gap note, all 74 PR titles, and relevant PR descriptions (#11, #38, #44–45, #46–52, #54–64, #70–74), particularly #74's full proof at 2db8da692281ad95c0f8bdaf21ed6bd30f2e09f0. No external search or GRH assumptions.

Apex: for strictly increasing natural n with n_k/k→∞, every a_k≠0 and HasSum (a_k z^(n_k)) (f z) at every complex z, every complex fiber is infinite. Existing written reduction: subtract a finite-fiber value and divide out the zero at 0, normalize F(0)=1, and factor the remaining finitely many zeros as P with P(0)=1. The quotient has an entire logarithm G with G(0)=0 by integrating its logarithmic derivative. The transformed F is nonpolynomial with zero upper Taylor support density, since only a finite edit and fixed translation of support were made. Conversely such an F=P exp G is a counterexample at 0, enumerating its infinite support. No new kernel certification of this reduction.

Backward gaps: (1) global positive upper support density for every such F; (2) control of actual repair costs between nested sections; (3) whether a multiple section root can force multiple actual repairs rather than merely one large point sample. #74 shows that large local coherence can arise from arbitrary root multiplicity and a fixed entire function with dense recovery blocks. We attack (3) using all vanishing Euler derivatives at one root; unlike #54/#56's point-sample budgets and #11's infinite projectors, this is a finite filter of degree strictly below multiplicity, with a true tail bound using actual supported repair degrees.

## 1. Confluent filter

Let F(z)=sum a_n z^n=P(z) exp G(z), T=sum_{n<=d} a_n z^n its degree-d section, and alpha≠0 a root of T of multiplicity m≥1 with P(alpha)≠0. Put r=|alpha|. Choose M≥d and J={j:d<j≤M, a_j≠0}, p=|J|, sigma=sum_{j in J}1/j. Assume p<m. The empty product is one and empty sum zero. Define D=z d/dz and

    Q(X)=prod_{j in J}(1-X/j)=sum_{k=0}^p (-1)^k e_k X^k,

where e_k is the elementary symmetric sum of the reciprocals of J. Euler differentiation up to order p is a combination of ordinary derivatives of order ≤p with polynomial coefficients, by induction using the product rule. Hence Q(D)T(alpha)=0. Moreover Q(j)=0 at each actual repair index. Termwise differentiation is justified by absolute locally uniform convergence of the entire series, even after multiplication by a fixed polynomial in n. Therefore

    Q(D)F(alpha)=sum_{n>M} a_n alpha^n Q(n).                   (1)

This removes ALL actual repairs up to M, without assuming any of them is small, independent, or has a favorable phase. It spends one vanishing derivative per repair index.

For delta>0 suppose |F(alpha exp t)/F(alpha)|≤C on |t|≤delta, where C≥1. Cauchy's integral formula in the t variable yields

    |D^k F(alpha)/F(alpha)|≤C k! delta^(-k).

Indeed differentiating with respect to t repeatedly gives D^k. In the expansion of sigma^k, all ordered k-tuples of distinct indices contribute k!e_k, while repeated tuples contribute nonnegatively. Thus k! e_k≤sigma^k. With x=sigma/delta, if (2C+1)x≤1, then x<1 and

    |Q(D)F(alpha)/F(alpha)-1|
       ≤ C sum_{k=1}^p x^k ≤ C x/(1-x) ≤ 1/2.                (2)

In particular |Q(D)F(alpha)|≥|F(alpha)|/2. For p=0 this holds without local growth conditioning and is equality with |F(alpha)|.

For R>r set E_R=sum_{n>M}|a_n|² R^(2n) and

    B_R=sum_{n>M, a_n≠0}|Q(n)|² (r/R)^(2n).

Both are finite (geometric domination for the polynomial Q). Cauchy–Schwarz on (1), first on finite sums and then by absolute convergence, gives the **true tail energy budget**

    |F(alpha)|² ≤ 4 E_R B_R.                                  (3)

If the tail is empty, (1) and (2) contradict F(alpha)≠0. For n>M,

    |Q(n)|=prod_{j in J}(n/j-1) ≤ (n/(d+1))^p.

Let b=(r/R)^2 (1+1/(M+1))^(2p). Whenever b<1, comparison of successive terms gives

    B_R ≤ ((M+1)/(d+1))^(2p) (r/R)^(2(M+1)) /(1-b).

This is a rigorous infinite-tail estimate, not a finite-jet criterion for entire control.

## 2. Two-circle growth-versus-repair dichotomy

Write D_P=deg P (distinct from the Euler operator D). Suppose all roots beta of P have |beta|≤r/2, and define

    M_F(2r)=max_{|z|=2r}|F(z)|,
    m_P(2r)=min_{|z|=2r}|P(z)|,
    A=log(M_F(2r)/m_P(2r)).

Then Re G≤A on |z|=2r and its mean is G(0)=0, so A≥0. The nonnegative function A-Re G has mean A; taking its Fourier coefficient at each k≥1 gives |g_k|(2r)^k≤2A. Hence |G(alpha)|≤2A, and for |z|≤3r/2,

    |DG(z)|≤2A sum_{k≥1} k(3/4)^k=24A.

For |t|≤1/4, z=alpha exp t has 2r/3≤|z|≤3r/2: exp(1/4)≤4/3 by comparing exponential and geometric series. Each root of P contributes z/(z-beta) to DP/P, of magnitude ≤4 on this annulus. Thus |DF/F(z)|≤24A+4D_P. There are no zeros of F in this annulus. Integration along s↦alpha exp(st), 0≤s≤1, gives the exact normalized ratio as exp of the integral of t DF/F; its magnitude is ≤exp(|t|(24A+4D_P)). This follows by differentiating the ratio along the path.

Assume sigma≤1/20. For p>0 choose delta=5sigma≤1/4. If

    sigma (240A+40D_P)≤1,                                     (4)

then delta(24A+4D_P)≤1/2, so C=2 is admissible (exp(1/2)<2 by the strict geometric-series comparison). Now x=1/5 and (2C+1)x=1. For p=0 the filter applies directly. Assume also p≤(M+1)/4. By the Cauchy coefficient estimate at radius 2r, (1)–(2) imply

    |F(alpha)|/2 ≤ M_F(2r) sum_{n>M} |Q(n)| 2^(-n)
                ≤ 3 M_F(2r) ((M+1)/(d+1))^p 2^(-(M+1)).

Indeed the ratio of consecutive terms of (n/(d+1))^p 2^(-n) is (1+1/n)^p/2≤2/3 for n≥M+1: binomial coefficients are at most p^k, so (1+1/n)^p≤1/(1-p/n)≤4/3. Summing the geometric majorant gives factor 3. Also |F(alpha)|≥|P(alpha)| exp(-2A) and m_P(2r)/|P(alpha)|≤5^D_P by factoring P and bounding root distances above by 5r/2 on the outer circle and below by r/2 at alpha. Thus whenever sigma≤1/20 and p≤(M+1)/4, at least one of

    p≥m,
    sigma(240A+40D_P)>1,
    3A+D_P log 5 ≥ (M+1)log 2 - p log((M+1)/(d+1)) - log 6      (5)

holds. For p=0 the second alternative cannot hold. For one hypothetical globally Fabry-sparse F and M/d bounded with d→∞, p=o(d) and sigma≤p/(d+1)=o(1). Thus a deficient repair count p<m requires either a genuine inverse-reciprocal-sum growth charge or a linear-in-M growth charge. But A may grow arbitrarily fast with moving r, and no bound comparing A to m or sigma at an appropriate root has been proved. This is not a density rebound.

## 3. Exact obstruction to support-only filtering

For every polynomial T with T(0)=1 and a root at 1 of multiplicity m>p≥1, choose any p distinct repair indices J above deg T and arbitrary nonzero repair coefficients c_j. Choose M≥max J and S=T+sum_{j in J} c_j z^j. Let G0 be the degree-M Taylor truncation of the formal log S at zero. Then exp G0 agrees with S through M, by the formal exp/log identity or the recurrences below. Fix j0 in J. Add p logarithmic monomials at n_i=M+i, 1≤i≤p, choosing coefficients so that

    DG(1)=j0,   D^kG(1)=0 (2≤k≤p).

The linear system has rows n_i^k (1≤k≤p). Factoring n_i from each column gives the ordinary Vandermonde matrix, invertible because a polynomial of degree <p vanishing at all p distinct n_i is zero. Thus the correction exists, preserves the degree-M Taylor jet, and leaves G polynomial and F=exp G genuinely entire and zero-free. It gives

    F(exp t)/F(1)=exp(j0 t)+O(t^(p+1)).

Consequently D^kF(1)/F(1)=j0^k for k≤p, and Q(D)F(1)/F(1)=Q(j0)=0 exactly. Arbitrarily long blank windows before and after the repairs are possible by choosing indices and M. No positive lower bound on the filtered value based only on multiplicity, repair support and locked coefficients can replace local conditioning in (2). This varies F; no assertion of Fabry gaps or counterexample to #517. Nonconstant polynomial G is within the already handled finite-order case.

The regression derives log coefficients from h_n=n s_n-sum_{i=1}^n s_i h_(n-i), h_0=0, g_n=h_n/n. It reconstructs exponential jets by n a_n=sum_{k=1}^n k g_k a_(n-k), solves the correction by exact rational elimination and verifies the Taylor lock and normalized Euler derivatives.

## 4. Verification and residual

Executed exact BigInt rational regression in tool runtime: {"fixtures":108,"elementary":360,"annihilation":720,"cauchy":84,"tail":3348,"lockedJets":1597,"eulerJets":336,"sharpWall":84}. Includes empty J, Euler annihilation, elementary-symmetric bounds, scalar majorants, geometric comparisons, locked jets and exact zero filtered values. Tests are not an unrestricted proof. Lean candidates isolate scalar inequalities only; local lean/lake absent. Pinned Lean v4.35.0-rc2, Mathlib 065356127b1dc0016f66b7283ce0ce2c4055aa55. Dedicated exact-head CI uses warnings as errors and named transitive axiom audit. No kernel certification before CI success.

Residual: on one fixed globally zero-density finite-fiber candidate, extract multiple section-root constraints with actual repair count p<m and joint bound on reciprocal repair mass times local logarithmic growth, or replace the filter with one spending fewer vanishing derivatives per repair. Current bound m≤number of section terms−1 does not ensure p<m; global Fabry density gives no rate controlling sigma A. Do not infer either from local blank windows. Reflection, exact Euler-character cancellation and deterministic Cauchy–Schwarz transport cross as methods only. No GRH hypotheses, external search, submission, merge or solved-status change.
