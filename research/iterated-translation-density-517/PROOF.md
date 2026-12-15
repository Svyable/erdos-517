# Near-threshold imaginary translation and iterated disk transport

2026-12-13. **WRITTEN supporting theorem, not a resolution of unrestricted Erdős 517.** The analytic proof below is not kernel-certified.

## Specification and dependency ledger

Read canonical Svyable/formal-conjectures main AGENTS.md blob 0e9ed03d43828254182649b4f99e02c3832305dd and exact FormalConjectures/ErdosProblems/517.lean main blob 41f277cb76d31a525d257cbb79e27149207ec11a before proof work. Scanned own PR inventory through #91, read #91's full proof at d30e462483906fd07a74fb0da81d9d7cc733659f; dedicated exact-head CI 49180617639 and ordinary CI 49180617613 both completed successfully (finite declarations only). Base main a2bccde5e47c13dd6e01292c54613df8a19fee38. No outside mathematical sources, GRH assumptions or external claimant monitoring.

Apex unchanged: for strictly increasing natural n_k with n_k/k tending to infinity, all a_k nonzero, and HasSum (a_k z^(n_k)) (f z) for all complex z, every complex fiber is infinite. Existing written reduction: subtract the exceptional value, remove initial power, normalize constant, factor the finitely many zeros into P, and integrate the entire logarithmic derivative of the remaining zero-free factor. Exclude nonpolynomial entire F=P exp G with zero upper Taylor-support density; conversely such F falsifies the apex at zero. No new kernel certification of that reduction.

Backwards gaps ranked: (1) rule out globally zero-density Taylor support for one fixed finite-fiber F; (2) convert actual logarithmic-derivative behavior into a density rebound without a bound on the order of G; (3) improve the support-sensitive operator estimate and transport its defect through full disks, rather than at only one center. Attack (3). #91 estimates the translation defect at disk radius at least 4 eta. Its bound is obtained using the sum of the two total slopes in a mixed product. This note proves a near-threshold estimate at radius (1+epsilon) eta, for arbitrary fixed epsilon>0, by splitting the Laplace integral at an explicit cutoff. The defect then iterates at every translated center of the same entire K. For zero-free disks a second, harmonic amplification retains the vanishing first logarithmic derivative. The improvement is quantitative, not a claim that the qualitative superlogarithmic-curvature obstruction was absent from #91 (it already follows by using arbitrarily small fixed disks there). The remaining gap is a global upper bound on these defects or a different contradiction from F=P exp G.

## 1. Exact shifted product, explicit cutoff

Let F be nonzero entire, S its actual Taylor support in the nonnegative integers, A(x)=#{n in S:n<=x}, rho=limsup A(x)/x. For z0!=0 with F(z0)!=0 and lambda=c+i b, y=|b|>0, sgn=b/y, define the entire function
    K(v)=F(z0 exp v)/F(z0) exp(-lambda v).
For each n in S set
    alpha_n=2y/(y^2+(n-c)^2),
    beta_n=1/(y^2+(n-c)^2),
    sigma=sum alpha_n,
    eta=sup_(t>=y) sum_(n in S) 2t/(t^2+(n-c)^2),
    W(s)=product_(n in S)(1+alpha_n s+beta_n s^2).
The products converge locally uniformly by summability of 1/(y^2+(n-c)^2), with finite initial exceptions. E.g. bound the omitted product increment by exp(sum of omitted absolute deviations)-1. Their Taylor coefficients are nonnegative by convergence of the finite products and Cauchy's formula. Here beta_n=alpha_n/(2y), alpha_n<=2/y, and 0<sigma<=eta. Write q(xi)=W(-i sgn xi). Each factor is the normalized shifted quadratic (1-(ib+xi)^2/(n-c)^2)/(1+y^2/(n-c)^2) if n!=c, with the limiting squared factor (ib+xi)^2/(ib)^2 for n=c. Thus q(n-c-ib)=0 for every n in S.

For real s>=0, log W(s)=integral_0^s sigma_c(y+x) dx<=eta s, where sigma_c(t)=sum 2t/(t^2+(n-c)^2); the same holds for every subproduct by nonnegativity of the logarithmic derivatives. The derivative series is locally uniformly convergent for t>0. For any rho'>rho choose B such that A(x)<=rho' x+B for x>=0. Tonelli with A_c(t)=#{n in S:|n-c|<=t}<=A(t+|c|) gives
    sigma_c(t)=integral_0^infinity 4ts A_c(s)/(t^2+s^2)^2 ds
              <=pi rho'+2(rho' |c|+B)/t,
    eta<=pi rho'+2(rho' |c|+B)/y.                            (1)
The integrals of 4ts^2/(t^2+s^2)^2 and 4ts/(t^2+s^2)^2 are pi and 2/t, by s=t tan(theta) and s^2+t^2 substitutions. For infinite S, y sigma->infinity along every sequence y->infinity with |c|<=C y: each fixed supported n contributes at least 2/(1+(C+1)^2) to y sigma eventually, and take arbitrarily many distinct fixed n. No uniform return bound is used.

For a power series h write |h|_*(s)=sum |h_j| s^j. This obeys triangle and convolution inequalities. For p_n=1+alpha_n s+beta_n s^2, cancellation through the linear term and j!>=2(j-2)! imply
    |p_n-exp(alpha_n s)|_*(s)
      <= (beta_n+alpha_n^2/2)s^2 exp(alpha_n s).
Instead of bounding the mixed products by exp((eta+sigma)s) as in #91, observe that p_n(s)<=exp(alpha_n s+beta_n s^2) for s>=0. In the factorwise telescoping difference, all factors use disjoint n, so the sum of their linear slopes is at most sigma and the sum of their quadratic slopes is at most sigma/(2y). Also sum (beta_n+alpha_n^2/2)<=3sigma/(2y). Hence
    |W-exp(sigma s)|_*(s)
      <= (3sigma/(2y)) s^2 exp(sigma s+sigma s^2/(2y)).       (2)
The inequality first holds for finite subsets. Their coefficients and the exponential coefficients converge, so pass to the limit in each finite output coefficient sum, then use monotone summation. For large s the simpler bound
    |W-exp(sigma s)|_*(s)<=W(s)+exp(sigma s)<=2 exp(eta s)      (3)
holds. These are deterministic bounds, not probabilistic or independence estimates.

Fix 0<epsilon<=1 and delta=(1+epsilon) eta. Define the factorial-weighted difference norm
    N_delta=sum_(j>=0) |q_j-(-i sgn sigma)^j/j!| j! delta^(-j)
            =integral_0^infinity exp(-t)
                 |W-exp(sigma s)|_*(t/delta) dt.
The equality follows by nonnegative termwise integration and integral exp(-t)t^j dt=j!. Split at t0=delta epsilon y. On 0<=s=t/delta<=epsilon y, the exponent in (2) is at most (1+epsilon/2)eta s. Integrating its quadratic bound over the full positive ray gives a contribution at most
    (3sigma/(y delta^2)) [1-(1+epsilon/2)eta/delta]^(-3)
      =24(1+epsilon) sigma/(epsilon^3 y eta^2)
      <=48/(epsilon^3 y eta).
For t>=t0, integrating (3) gives at most
    [2(1+epsilon)/epsilon] exp(-epsilon^2 y eta)
      <=4/(epsilon^3 y eta)
using exp(x)>=x for x>0. Therefore
    N_delta <= 52/(epsilon^3 y eta).                         (4)
The estimate holds even if the right side exceeds one. It also holds with any upper bound eta_hat>=eta used in place of eta throughout delta and the right sides (sigma<=eta_hat). This is a near-threshold result: any fixed epsilon>0 can be used, at cost epsilon^(-3); no assertion is made at delta=eta. The defect order 1/(y eta) is sharp up to constants for fixed epsilon on finite support: if every distance |n-c| is >=2y, the quadratic coefficient of W-exp(sigma s) is sum beta_n-(1/2)sum alpha_n^2>=sigma/(4y), so N_delta>=sigma/(2y delta^2). A singleton at distance 2y has eta=1/(2y) and sigma=2/(5y), comparable. This is an operator-scale fixture, not a claim about finite-fiber sparse transcendental functions.

## 2. Full-disk defect transport (no zero-free assumption)

For delta>eta the factorial-weighted norm of q itself is <=delta/(delta-eta), by log W<=eta s and the same Laplace identity. Cauchy's derivative estimate therefore defines the absolutely convergent functional q(D) on any entire germ with this disk norm. Apply to normalized finite Taylor sections of F(z0 exp v): each exponential monomial has eigenvalue q(n-c-ib)=0. By local uniform convergence and continuity of the functional, q(D)K(w)=0 at EVERY complex w, not just zero. The comparison exponential operator evaluates K(w-i sgn sigma) by the Taylor series. Consequently
    |K(w-i sgn sigma)| <= N_delta max_(|v-w|<=delta)|K(v)|.
With w=v+i sgn sigma and h=(2+epsilon)eta>=delta+sigma, this implies
    |K(v)| <= N_delta max_(|u-v|<=h)|K(u)|                    (5)
at every v, for the same entire K and the same fixed parameters. This transport is not an assertion that the actual logarithmic slope at every new center equals lambda: the normalized K and its annihilator remain fixed.

Let M_K(R)=max_(|v|<=R)|K(v)|, including M_K(0)=1. Equation (5) gives M_K(R)<=N_delta M_K(R+h). Iterate at m=floor(R/h) to obtain
    log M_K(R) >= m log(epsilon^3 y eta/52)                  (6)
when epsilon^3 y eta>52 (the lower bound is vacuous if m=0). This is a genuine amplification across disks rather than a one-center defect estimate; it requires neither zero-free F nor local logarithm. For general R and any center the corresponding relative inequality follows by the same argument with nested disks centered there. It controls actual entire values, not Taylor jets.

In particular, on a sequence of germs with fixed R>0, y->infinity, |c|<=C y and infinite support, if rho=0 then eta->0 by (1) and y eta->infinity. For fixed epsilon, (6) gives log M_K(R)/log y->infinity. Indeed for eta>=y^(-1/2), log(epsilon^3 y eta/52)>= (1/3) log y eventually and m->infinity; otherwise m grows at least as a positive constant times sqrt(y), and the logarithm tends to infinity. Thus a finite H=limsup log M_K(R)/log y precludes eta->0 even on a subsequence. Put e0=liminf eta>0 (finite by (1)); along a sequence tending to e0, the log factor divided by log y tends to one. Use floor(R/h)>=R/h-1 in (6) to obtain
    e0>=R/((2+epsilon)(1+H)).
Let epsilon decrease to zero; (1) with rho' decreasing to rho yields
    rho >= R/[2(pi+2C)(1+H)].                               (7)
Here H>=0 because M_K>=1. The bound is unconditional for any entire F satisfying the germ hypotheses and infinite support; no finite-fiber assumption is needed. Its application to #517 still needs such germs with finite H. The sequence may have arbitrary real centers satisfying |c|<=C y and the slopes need not be actual derivatives.

## 3. Zero-free logarithmic amplification and stronger density floor

Suppose the closed disk |v|<=R is zero-free for K, and lambda is the actual logarithmic derivative at z0. Then K=exp J there with J(0)=J'(0)=0 (integrate K'/K). Put T=log M_K(R)>=0. If T=0, Re J<=0 and Re J(0)=0, so harmonic mean forces J constant on the disk; then K identically 1 by analyticity, inconsistent with nonreal lambda and the annihilator q(0)=1. Hence T>0.

The holomorphic map p=J/(2T-J) is well-defined on the disk and |p|<=1 since Re J<=T. It has a double zero at 0. For completeness, apply the maximum principle to p(v)/v^2 on each circle r<R to obtain |p(v)|<=(|v|/R)^2 by letting r tend to R. Inverting J=2T p/(1+p), for |v|<=r<R, yields
    -2T (r/R)^2/(1-(r/R)^2) <= Re J(v)
       <= 2T (r/R)^2/(1+(r/R)^2).                           (8)
Indeed the image of |p|<=a<1 under p/(1+p) is the disk of center -a^2/(1-a^2) and radius a/(1-a^2), by squaring |J/(2T-J)|<=a.

For delta=(1+epsilon)eta<R and x=delta/R, sigma<=delta. Use the original one-center translation inequality, not the radial iteration, and (8):
    log(1/N_delta) <= log(max_(|v|<=delta)|K(v)|/|K(-i sgn sigma)|)
        <= 2T [(delta/R)^2/(1+(delta/R)^2)
                +(sigma/R)^2/(1-(sigma/R)^2)]
        <= 4T x^2/(1-x^4).
Combining with (4) gives the explicit harmonic amplification
    T >= (1-x^4)/(4x^2) log(epsilon^3 y eta/52)              (9)
whenever x<1 and the log is positive. The quadratic amplification here uses the actual slope (vanishing first log derivative), not merely K(0)=1. It is stronger than (6) when eta/R tends to zero. This inequality is in terms of an actual fixed-disk log maximum; it does not require an a priori bound on local curvature.

On a sequence of zero-free disks of fixed R with actual slopes, y->infinity and |c|<=Cy, assume H=limsup T/log y<infinity. By (7)'s argument e0=liminf eta>0; along a sequence with eta tending to e0, if x0=(1+epsilon)e0/R>=1 the lower bound below is automatic. Otherwise (9) gives 4H x0^2>=1-x0^4. Solving the quadratic in x0^2 gives
    e0 >= R/[(1+epsilon) sqrt(sqrt(4H^2+1)+2H)].
Let epsilon decrease to zero and use (1):
    rho >= R/[(pi+2C) sqrt(sqrt(4H^2+1)+2H)].                (10)
For H=0 this gives R/(pi+2C); for large H it has scale R/(2(pi+2C)sqrt(H)), versus order 1/H in (7). If |c|/y tends to zero, take C arbitrarily small. Upper density only; no lower-density conclusion.

The new defect bound also sharpens #91's adaptive curvature inequality: if M_delta is the sup of |J''| on delta, then twice integrating along segments gives |J(v)|<=M_delta |v|^2/2. Therefore
    M_delta >= [2/(delta^2+sigma^2)] log(epsilon^3 y eta/52)
       >= [2/(((1+epsilon)^2+1)eta^2)] log(epsilon^3 y eta/52) (11)
when the log is positive. With epsilon fixed this applies at radius (1+epsilon)eta, instead of 4eta. For y eta->infinity its leading constant can be taken arbitrarily close to 1 by choosing epsilon small before the limit, versus 2/17 in #91's displayed 4eta estimate. No uniform limit in epsilon at finite y eta is claimed. For fixed R and L=limsup M_R/log y finite, use (11) along eta->e0 when delta<R, and otherwise e0>=R/(1+epsilon); sending epsilon down to zero yields rho>=min(R,1/sqrt(L))/(pi+2C), with 1/sqrt(0)=infinity. This compares directly with the earlier curvature premise, but remains a necessary growth condition. The qualitative statement M_R/log y->infinity under sparsity could already be derived from #91 by shrinking a fixed disk; the new information is the near-threshold scale, explicit constants, and transport of the actual normalized function.

## 4. Adversarial walls and scope

For the genuine zero-free infinite-order control F(z)=exp(exp z-1), lambda=z exp z at the center. On fixed R, J''(0)=(1+z)lambda. By (8) or the Fourier coefficient of the nonnegative harmonic function T-Re J, |J''(0)|<=4T/R^2. If y->infinity and |c|<=Cy, then |z|->infinity and T/log y->infinity. Thus (10) does not automatically apply to finite fibers, even infinite order. Its Taylor support is dense because all coefficients of exp(sum_(n>=1) z^n/n!) are positive.

A same-function stress test with long exact blank windows and arbitrary H>0 can be constructed without external approximation. Fix R=1/32 and a>0. There is a zero-free F=exp G, F(0)=F'(0)=1, with supported cutoffs d_k and blank windows (d_k,(k+2)d_k], and exterior z_k->infinity such that the actual slopes obey c_k=O(1), b_k=k+O(1), and T_k/log b_k->a. This tests (10) for an arbitrarily large finite exponent, not just a bounded normalized germ error. It necessarily has upper density at least R/[pi sqrt(sqrt(4a^2+1)+2a)] while its lower density is zero. It is not a Fabry counterexample.

Construction: start G_0=z, R_0=1. At stage k choose a supported d_k greater than the previous lock M_(k-1), arbitrarily large (exp of the preceding nonconstant polynomial cannot be polynomial, by its zero-free property). On |z|<=2R_(k-1) its degree-d section T_d converges uniformly and its ratio to exp G_(k-1) tends uniformly to 1. The power series log of that ratio is arbitrarily small there, and starts above d. Truncate through M_k=(k+2)d. By Cauchy's estimate its sup on R_(k-1) is at most twice the sup of the untruncated log on 2R_(k-1). Choose d so this is <=2^(-k-11). Adding this polynomial to G_(k-1) gives g with exp g agreeing with T_d through M_k. This locks the exact blank window and all preceding jets.

Choose z_k>8R_(k-1) and on |t-1|<=1/8 approximate i k log t + (a log k/R^2)(log t)^2 -g(z_k t) by a polynomial p to error 1/128 using convergent Taylor series at 1. For integer N define B_N(t)=sum_(j=N)^(2N-1) binom(2N-1,j)t^j(1-t)^(2N-1-j). It starts at degree N and B_N(t)+B_N(1-t)=1 by binomial expansion. Its modulus on |t|<=1/8 is <=(9/16)^N (bound binomial sum by 4^N and the two powers by 8^(-N) and (9/8)^N); hence |1-B_N| has the same bound on |t-1|<=1/8. Fix p and choose N>M_k so |B_N p|<=2^(-k-11) on the inner disk and |(B_N-1)p|<=1/128 on the exterior disk. Define G_k=g+B_N(z/z_k)p(z/z_k), and R_k>=2 z_k. It preserves locked jets and total changes on the old disk are <=2^(-k-10). Compact convergence gives entire G, with all locks preserved by Cauchy convergence. Each exterior disk approximation error remains <=1/32 after later increments. For |v|<=1/16, |exp v-1|<=1/15<1/8, so
    G(z_k exp v)=i k v+(a log k/R^2)v^2+e_k(v), |e_k(v)|<=1/32.
Cauchy's derivative bound gives e'_k(0)=O(1). Subtracting the actual value and linear term, the log of K is (a log k/R^2)v^2+O(1) uniformly on |v|<=R; its maximum real part is a log k+O(1) (attained to O(1) at v=R). This proves the claimed T ratio and actual slopes. Apply (10), and the support fraction at M_k is at most (d_k+1)/(M_k+1)->0. The construction illustrates a density rebound but gives no bound on its first cutoff. It is not claimed that earlier curvature estimates on smaller disks could not also detect this example.

## 5. Certification and residual

Exact rational regression compares the actual factorial-weighted difference norm for finite W (including its infinite exponential comparison tail, summed geometrically) with (4), using the sum of individual slope maxima as a rigorous eta_hat. It also verifies the scalar cutoff algebra and finite multiplicative iteration. Four Lean finite-core candidates isolate the cutoff charge, iteration, curvature scale, and the algebraic squared-density consequence. Local command -v lean/lake returned no paths; dedicated exact-head warnings-as-errors and named transitive standard-axiom audit required. Infinite product, harmonic and compact-convergence arguments remain written only. No external search, submission, merge, or priority claim.

Residual: for one globally sparse finite-fiber F, show that a sequence of actual nonreal slopes with y->infinity and bounded c/y has bounded T/log y on a fixed log disk (or derive a contradiction from (9)/(11) even if T/log y diverges). Availability of such slopes is already proved in writing in #90/#91, not their bounded nonlinear defect. The exact necessary constraints now involve the full disk growth, not finite-jet curvature alone. To couple to Hankel/nested-section pressure, a further inequality bounding actual logarithmic jet amplification in terms of the same support cutoffs is still required. No proof of this bridge is assumed.
