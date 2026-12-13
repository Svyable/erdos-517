# Imaginary-slope annihilator and a direct upper-density floor

**WRITTEN supporting theorem, constructive obstruction and residual gap. Unrestricted Erdős 517 remains open.** 2026-12-13.

## Scan / specification / backwards gaps

Canonical Svyable/formal-conjectures AGENTS.md main blob 0e9ed03d43828254182649b4f99e02c3832305dd and exact FormalConjectures/ErdosProblems/517.lean main blob 41f277cb76d31a525d257cbb79e27149207ec11a read before research. Scanned own PR inventory through #89 (rechecked before creating the isolated branch). #89 exact head d7e4e0791eea81842a019e1bed7f83aaceed6f9e, dedicated CI 49174531610 and ordinary CI 49174531548 completed successfully; these certify finite declarations, not its analytic proof. #11 and #89 use entire Euler symbols for exact coefficient recovery; #88 and #89 derive radial growth constraints. This round shifts an annihilator to a complex, rather than supported real, slope and uses exact phase alignment there to obtain a lower bound on actual upper support density. No external sources or GRH premise.

Apex (unchanged): strictly increasing natural n_k with n_k/k tending to infinity, all a_k nonzero and HasSum (a_k z^(n_k)) (f z) for every complex z imply every complex fiber infinite. Existing written reduction: subtract a finite-fiber value, remove the initial monomial, normalize the constant, factor the remaining finite zero set into a polynomial P and integrate the logarithmic derivative of the zero-free quotient. Exclude nonpolynomial F=P exp G with zero upper Taylor-support density. Conversely such F is a counterexample at zero. The reduction is not newly kernel-certified here.

Ranked gaps: (1) global positive upper density of every nonpolynomial finite-fiber F; (2) extract a density-forcing local behavior from the actual logarithm of one such F; (3) derive a quantitative density implication from a phase-sensitive germ without coefficient tail or growth conditioning. Attack (3), then test (2) from both sides. The result is an unconditional analytic implication for arbitrary entire F, not a new resolution of the apex. The finite Lean core isolates the phase algebra and scalar implication; the infinite analysis is written only.

## 1. Exact imaginary-slope density inequality

Let F be a nonzero entire function with Taylor support S subset of nonnegative integers. No finite-zero or density hypothesis is needed here. Write A(x)=#{n in S:n<=x} for x>=0 and rho=limsup_(x->infinity) A(x)/x (unchanged if integer cutoffs are used). Fix z0!=0 with F(z0)!=0, real c, real b!=0, y=|b|, and delta>0. Define the entire local normalized function
    K(v)=F(z0 exp v)/F(z0) * exp(-(c+i b)v),
    E=max_(|v|<=delta)|K(v)-1|.
In particular K(0)=1. The slope need not be the actual derivative of the logarithm.

Let e=1 if c is a supported integer and 0 otherwise. For m ranging over the multiset {|n-c|: n in S,n!=c} put
    Q_c(xi)=xi^(2e) product_m (1-xi^2/m^2),
    V_c(t)=t^(2e) product_m (1+t^2/m^2).
Products converge locally uniformly for each fixed c, since the inverse squared distances are summable (for n>2|c|+2 use |n-c|>=n/2); finite exceptional distances are nonzero. For example uniform convergence of products follows by bounding the omitted absolute product difference by exp(sum of absolute omitted factors)-1. The products define entire functions and Q_c(n-c)=0 for every n in S, including n=c when present. At y>0 the real product V_c(y) is strictly positive.

Define the shifted logarithmic slope bound
    sigma_c(t)= V_c'(t)/V_c(t)
              = sum_(n in S) 2t/(t^2+(n-c)^2),  t>0,
    eta_c(y)=sup_(t>=y) sigma_c(t).
The term n=c, if present, is precisely 2/t. The formula follows by termwise differentiation of log of the positive product, using uniform convergence on compact positive t intervals of the derivative series. Its finiteness and an explicit global upper bound follow below.

Put q(xi)=Q_c(i b+xi)/Q_c(i b)=sum_(j>=0) q_j xi^j. The coefficients of V_c(y+t)/V_c(y) as a power series in t are nonnegative: finite products have this property after shifting by positive y, and local uniform convergence gives convergence of each coefficient by Cauchy's formula. The identities
    Q_c(i(y+t))=(-1)^e V_c(y+t)
and, for negative b, the same identity with -i in place of i, show that these nonnegative coefficients are exactly |q_j|. In particular q_0=1. This exact phase alignment is specific to the imaginary shift; it does not assume independent phases of the Taylor coefficients of F.

If eta=eta_c(y)<delta, integration of sigma on [y,y+s/delta] yields V_c(y+s/delta)/V_c(y)<=exp(eta s/delta). The factorial-weighted norm of the shifted operator is thus
    C=sum_(j>=0) |q_j| j! delta^(-j)
      = integral_0^infinity exp(-s) V_c(y+s/delta)/V_c(y) ds
      <= delta/(delta-eta).                                   (1)
Equality with the integral follows by nonnegative termwise integration and integral exp(-s)s^j ds=j!, the latter by integration by parts.

The infinite-order operator q(D), D=d/dv, evaluated at 0 is absolutely convergent on every entire germ with the disk norm at radius delta by Cauchy's derivative estimate. It is continuous for uniform convergence on that disk, with norm at most C. The Taylor sections of F(z0 exp v) converge locally uniformly in v. On each corresponding exponential monomial of K the operator has eigenvalue q(n-c-i b)=Q_c(n-c)/Q_c(i b)=0, by the absolute convergence of the symbol series. Apply continuity to the finite sums to obtain q(D)K(0)=0 on the actual entire series. Since q(D)1=1, the constant term of K-1 is zero and hence
    1=|q(D)(K-1)(0)| <= E (C-1) <= E eta/(delta-eta).          (2)
Subtracting the constant operator term is important: it gives delta<=eta(1+E), not merely eta>=delta(1-E). If eta>=delta this inequality is immediate because E>=0. We have proved the exact phase-sensitive inequality
    delta/(1+E) <= eta_c(y).                                  (3)

Now put A_c(s)=#{n in S: |n-c|<=s}, including distance zero. By Tonelli, integrate each positive summand from its distance to infinity:
    sigma_c(t)=integral_0^infinity 4ts A_c(s)/(t^2+s^2)^2 ds.
For any rho'>rho there is a finite B>=0 with A(x)<=rho' x+B for every x>=0. Therefore A_c(s)<=rho'(s+|c|)+B. Integrating gives
    sigma_c(t)<= pi rho'+2(rho'|c|+B)/t,
    eta_c(y)<=pi rho'+2(rho'|c|+B)/y.                         (4)
The two elementary integrals are obtained by s=t tan theta, 0<=theta<pi/2, and by substituting t^2+s^2, respectively. These include the zero-distance case. They also prove finiteness of eta. For a fully finite-cutoff profile, define epsilon(y)=sup_(x>=y) A(x)/x. Then A(x)<=epsilon(y)(x+y) for every x>=0, using monotonicity for x<y. Combining (3)-(4) with that bound gives
    epsilon(y) >= delta/[(1+E)(pi+2+2|c|/y)].                 (5)
This is a quantitative charge at some subsequent scale (or arbitrarily close to the supremum); it is not a comparable-cutoff claim.

For a sequence of germs with fixed delta>0, uniform E<=E0<infinity, |b|->infinity and |c|<=C0 |b|, (3)-(4) imply
    rho >= delta/[(1+E0)(pi+2 C0)].                           (6)
Let rho' decrease to rho after taking the sequence limit. If |c|/|b|->0, use (4) directly for the sharper denominator pi(1+E0). Thus a single function with such germs necessarily has positive upper Taylor-support density. This conclusion is cardinality-based, not a surrogate involving coefficient mass, and requires neither finite-fiber factorization nor bounded growth. It does not assert that all finite-fiber functions exhibit those germs.

## 2. Consequence for actual logarithmic curvature; phase availability

For F=P exp G and a disk in log coordinate avoiding zeros, choose the actual complex slope lambda=L(z0)=z0 F'(z0)/F(z0)=c+i b. On the disk write R(v)=log(F(z0 exp v)/F(z0))-lambda v using its holomorphic logarithm normalized to zero at the origin. Then R(0)=R'(0)=0 and K=exp R. Define
    M_delta=sup_(|v|<=delta)| (d/dv)^2 log F(z0 exp v) |.
Integration along the straight segment yields |R(v)|<=delta^2 M_delta/2, so E<=exp(delta^2 M_delta/2)-1. Formula (3) implies
    M_delta >= (2/delta^2) log(delta/eta_c(y))               (7)
when eta_c(y)>0 (as it is for nonzero F). A negative bound is vacuous. In particular with delta=sqrt(euler_e)*eta_c(y), if this disk is zero-free, M_delta >=1/(euler_e*eta_c(y)^2). If S has upper density zero and |c|=O(y), then (4) implies eta_c(y)->0 as y->infinity. Any fixed-radius logarithmic disk with bounded curvature on such a phase sequence is ruled out by (6)-(7). The supremum is a disk supremum, not a pointwise second-derivative lower bound.

For a finite-fiber candidate with transcendental G, large imaginary slopes with bounded real part actually exist. Fix real c, Y>0 and a radius R beyond all zeros of P. If the holomorphic L(z)=zP'(z)/P(z)+zG'(z) on |z|>R missed the ray {c+i(Y+t):t>=0}, the function
    h(z)=sqrt(i(L(z)-(c+iY)))
could be defined there with the principal square root on the plane cut along the nonpositive real axis (use the ordinary principal logarithm and exponentiate half of it). Its real part is positive. The holomorphic map (h-1)/(h+1) is then bounded in modulus by one. In coordinate 1/z it extends holomorphically at 0 by the removable singularity theorem (the negative Laurent coefficients vanish by boundedness and Cauchy's formula). Solving for h gives a meromorphic germ at infinity; the denominator is not identically zero since the original map has modulus strictly less than one. Squaring gives L meromorphic at infinity. Subtract the rational zP'/P and conclude zG' is entire with at most polynomial growth at infinity, hence polynomial by Cauchy's coefficient estimates. This contradicts transcendental G. Thus for every R,Y such a ray value is attained outside R. Taking R,Y->infinity gives actual slopes with fixed c and positive imaginary parts tending to infinity on one F. This does NOT give bounded local curvature or flatness; for polynomial G the already treated finite-order lane suffices. The unresolved analytic extraction is now explicitly about local nonlinear behavior, not existence of the imaginary slopes.

## 3. Counterexample-side construction with density recovery in one function

We show the density criterion can force recovery on a genuine same-function adversarial construction, even when arbitrarily long blank windows are imposed exactly.

There exists one zero-free entire F=exp G, F(0)=F'(0)=1, increasing supported cutoffs d_k<M_k<d_(k+1) with M_k/d_k=k+2 and no nonzero coefficient in (d_k,M_k], and exterior positive points alpha_k->infinity, such that
    max_(|v|<=1/16)|F(alpha_k exp v)/F(alpha_k) exp(-i k v)-1|<=1/4.
In particular its lower support density is zero, but its upper support density is at least 1/(20 pi) by (6). This is not a Fabry counterexample. It is an explicit obstruction to trying to construct one while retaining flat imaginary-slope germs at a fixed log scale.

First the polynomial localization device: for N>=1 put
    B_N(t)=sum_(j=N)^(2N-1) binom(2N-1,j) t^j(1-t)^(2N-1-j).
It vanishes to order >=N at zero and B_N(t)+B_N(1-t)=1 by the binomial theorem and complementary indices. On |t|<=1/8,
    |B_N(t)| <= 4^N (1/8)^N (9/8)^N = (9/16)^N.
Thus |B_N-1| has the same bound on |t-1|<=1/8. Multiplying a fixed polynomial by B_N permits arbitrarily small changes on the inner disk, while approximating the polynomial on the exterior disk and preserving any fixed initial Taylor jet. No Runge or external approximation theorem is used.

Start G_0(z)=z, M_0=1, R_0=1. At stage k let G_prev be the preceding polynomial. Keep all coefficients of its exponential through M_prev, and require the total change in G at stage k to be <=epsilon_k=2^(-k-10) on |z|<=R_prev. Choose a supported d>M_prev as large as needed. Such d are unbounded: the exponential is nonconstant, zero-free, and cannot be a polynomial by the fundamental theorem of algebra. Its Taylor section T_d converges uniformly on |z|<=2R_prev to exp G_prev. The latter has a positive minimum on the disk, so for large d the ratio T_d/exp G_prev is uniformly close to one. The power series log(1+w) then defines a holomorphic correction there, uniformly arbitrarily small as d increases, starting at degree >=d+1. Put M=(k+2)d. Truncate the correction through degree M to H. By the Cauchy coefficient bound on the larger disk, its norm on R_prev is at most twice the sup norm of the log correction, independently of M. Choose d so this is <=epsilon_k/2. The exponential of g=G_prev+H agrees with T_d through degree M by the formal exp/log identity (or compare analytic series of the ratio and its truncated logarithm). This locks the entire blank window, retains the actual nonzero degree-d coefficient, and leaves the previous Taylor lock unchanged.

Choose alpha_k>8R_prev and put t=z/alpha_k. On |t-1|<=1/8 the analytic function i k log t - g(alpha_k t) is uniformly approximated to error <=1/128 by a polynomial p(t): use the convergent Taylor series of log t at t=1, subtracting the fixed polynomial. Fix that polynomial. Choose N>M so large that |B_N p|<=epsilon_k/2 on |t|<=1/8 and |(B_N-1)p|<=1/128 on |t-1|<=1/8. The preceding geometric bound and finite sup norms ensure this. Define G_k=g+B_N(z/alpha_k)p(z/alpha_k). Its added phase correction vanishes to order >M, so all locked Taylor coefficients remain exact. On the exterior disk,
    |G_k(alpha_k t)-i k log t|<=1/64.
On |z|<=R_prev the total stage change is <=epsilon_k. Set d_k=d, M_k=M, R_k>=2 alpha_k (increasing). Thus every exterior approximation disk is contained in R_k.

The increments sum uniformly on each compact disk, giving an entire limit G (use Cauchy's integral formula for uniform convergence of derivatives on smaller disks). Every future stage starts above the preceding Taylor lock, so all locked jets of exp G remain exact by Cauchy convergence. The total later change on the kth exterior disk is <=sum_(j>k) epsilon_j<=1/1024. Consequently
    |G(alpha_k t)-i k log t|<=1/32  on |t-1|<=1/8.
For |v|<=1/16, |exp v-1|<=exp(1/16)-1<=1/15<1/8 by comparison with the geometric series. The principal log(exp v) is v there. Subtracting the value at t=1 gives |G(alpha_k exp v)-G(alpha_k)-i k v|<=1/16. Exponentiation gives the normalized error <=1/15<1/4. F is zero-free, F(0)=F'(0)=1 by preservation of the first jet, and its support fraction at M_k is at most (d_k+1)/(M_k+1)->0. Formula (6) with c=0, delta=1/16, E0=1/4 gives upper density >=1/(20 pi). This proves a quantitative density rebound somewhere at later cutoffs, not a bound on its first location.

## 4. Sharp obstruction to automatic extraction of flat germs

The entire zero-free infinite-order function F(z)=exp(exp z-1) does not admit the flat-germ hypothesis of (6) for ANY fixed delta>0 and finite E0 with |Im lambda|->infinity, even allowing arbitrary real part. To prove it, put
    R(v)=exp(z0 exp v)-exp(z0)-lambda v.
Then K=exp R and R(0)=0. If |K-1|<=E0 on |v|<=delta, then Re R<=log(1+E0). The nonnegative harmonic function log(1+E0)-Re R has mean log(1+E0) on that circle (R(0)=0). Its Fourier coefficient at positive integer k has modulus |R^(k)(0)| delta^k/(2 k!), by the Taylor series and circle orthogonality; it is at most the mean. Thus
    |z0 exp z0-lambda|=|R'(0)|<=2 log(1+E0)/delta,
    |(1+z0)z0 exp z0|=|R''(0)|<=4 log(1+E0)/delta^2.
The first bound with |Im lambda|->infinity forces |z0 exp z0|->infinity and hence |z0|->infinity; the second is then impossible. Infinite order follows from log max_(|z|=r)|F(z)|=exp(r)-1, obtained by the triangle inequality with equality at real r. The function is not a Fabry counterexample (it is dense: the formal series exp(sum_(n>=1) z^n/n!) has every coefficient positive). It rigorously kills automatic extraction of bounded-flatness germs from finite fibers and even infinite order alone. This does not falsify extraction using the global zero-density assumption. A hypothetical sparse finite-fiber F must avoid bounded-flatness disks and satisfy (7) along the available phase sequence; no contradiction from this fact alone is known.

## 5. Certification and residual

Finite algebraic regressions check exact imaginary-shift phase alignment, centered annihilation, the factorial-weighted finite operator norm and scalar density implication, and the polynomial localization identity/complex-rational bounds. Finite Lean candidates cover phase-factor/product alignment and the scalar charge/density implications. Neither the infinite products nor the analytic limit/curvature and density theorem are yet kernel-certified. Local lean and lake absent (command -v returned no path); dedicated warning-as-error and named transitive standard-axiom audit required.

Residual (highest leverage): for one hypothetical globally zero-upper-density F=P exp G, either extract uniformly bounded error on fixed complex log disks at the available imaginary slopes (which would directly contradict (6)), or derive a different density rebound from the unbounded nonlinear curvature required by (7). The infinite-order control in section 4 shows why merely finding imaginary slopes cannot complete this step. The construction in section 3 rules out the corresponding bounded-flatness strategy for producing a sparse counterexample, while preserving arbitrary sparse windows exactly. Neither a full solution, certified analytic reduction, GRH premise, external search, publication, merge nor priority claim is made.
