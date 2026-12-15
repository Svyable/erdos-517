# Imaginary translation defect and logarithmically growing curvature

2026-12-13. **WRITTEN supporting theorem and constructive stress test. Unrestricted Erdős 517 remains open.** Analytic proof is not kernel-certified.

## Specification and dependency ledger

Read canonical Svyable/formal-conjectures main AGENTS.md blob 0e9ed03d43828254182649b4f99e02c3832305dd and exact FormalConjectures/ErdosProblems/517.lean main blob 41f277cb76d31a525d257cbb79e27149207ec11a first. Scanned own PR inventory through #90 (rechecked before branch creation), including #6/#44-48/#62/#70-75/#88-90. #90 proof blob c52ddbe19a16fbdb0827c7a01a2fe5bd8ab04b01 at head fccd7a0c816b5abde7f95deddaa48fa0b6169931; dedicated CI 49177451511 and ordinary CI 49177451408 both succeeded, certifying its finite Lean declarations only. No external sources or GRH premise.

Apex: strictly increasing n_k with n_k/k -> infinity, nonzero a_k and HasSum (a_k z^(n_k)) (f z) at every complex z imply every complex fiber infinite. Existing written exact reduction: subtract a finite-fiber value, remove the initial monomial and normalize, factor the finite zeros into P and integrate the logarithmic derivative of the zero-free quotient. Exclude every nonpolynomial entire F=P exp G with zero upper Taylor-support density; conversely such F falsifies the apex at zero. No new formal certification of the reduction.

Backwards gaps: (1) positive upper density of every finite-fiber candidate; (2) obtain a density-forcing germ from one such F, including rapidly curved phases; (3) replace #90's bounded-flatness hypothesis by a genuinely weaker condition. Attack (3) by subtracting an exact imaginary translation instead of the identity operator. The second-order product remainder gains a factor 1/y at imaginary slope y, even when the germ error is unbounded. This is a direct strengthening of #90's density criterion for growing curvature, not a resolution of (2). The relevant existing definitions and proof of exact annihilation are rederived below.

## 1. Full-support annihilator and exact shifted product

Let F be a nonzero entire function with actual support S in the nonnegative integers, A(x)=#{n in S:n<=x}, rho=limsup A(x)/x. Fix z0!=0, F(z0)!=0, real c,b with b!=0, y=|b| and sgn=b/y. Put
    K(v)=F(z0 exp v)/F(z0) exp(-(c+i b)v).
As in #90, define e=1 if c belongs to S and 0 otherwise, and
    Q_c(xi)=xi^(2e) product_(n in S,n!=c)(1-xi^2/(n-c)^2),
    V_c(t)=t^(2e) product_(n in S,n!=c)(1+t^2/(n-c)^2).
Both entire products converge locally uniformly by summability of the inverse squared distances (there are only finitely many close distances). This follows, e.g., by bounding omitted product increments by exp(sum absolute omitted factors)-1. Q_c(n-c)=0 for every n in S, and Q_c(ib) is nonzero. Define
    sigma_c(t)=sum_(n in S) 2t/(t^2+(n-c)^2), t>0,
    sigma=sigma_c(y)>0, eta=sup_(t>=y) sigma_c(t).
Each term, including n=c, is the logarithmic derivative of the corresponding positive factor of V_c. The derivative series converges uniformly on compact positive t intervals. Put
    alpha_n=2y/(y^2+(n-c)^2),
    beta_n=1/(y^2+(n-c)^2),
    W(s)=V_c(y+s)/V_c(y).
The following exact product includes the n=c factor, if present:
    W(s)=product_(n in S)(1+alpha_n s+beta_n s^2).             (1)
Its Taylor coefficients are nonnegative, by finite products and coefficient convergence on compact complex disks. We have sum alpha_n=sigma, sum beta_n=sigma/(2y), alpha_n<=2/y. For real t>=0, log W(t)=integral_0^t sigma_c(y+x) dx<=eta t. The same upper bound holds for every subproduct, since each logarithmic derivative is nonnegative.

For q(xi)=Q_c(ib+xi)/Q_c(ib) the exact identity
    q(xi)=W(-i sgn xi)
holds, by substituting into each quadratic factor (including the squared center factor). Thus the absolute Taylor coefficients of q equal those of W.

We use the following upper bound on eta, rederived from support counting. For any rho'>rho choose finite B>=0 such that A(x)<=rho' x+B for every x>=0. With A_c(t)=#{n in S:|n-c|<=t}, Tonelli gives
    sigma_c(u)=integral_0^infinity 4ut A_c(t)/(u^2+t^2)^2 dt
               <=pi rho'+2(rho'|c|+B)/u.                     (2)
Indeed A_c(t)<=A(|c|+t), the integral of 4ut^2/(u^2+t^2)^2 is pi (substitute t=u tan theta), and that of 4ut/(u^2+t^2)^2 is 2/u. Therefore eta is finite and bounded by the right side at u=y.

## 2. Factorwise defect from translation

For a power series h, let |h|_*(s)=sum_j |h_j| s^j for s>=0, where h_j are its coefficients. This coefficient majorant obeys the triangle inequality and is submultiplicative by convolution. For each factor p_n=1+alpha_n s+beta_n s^2,
    |p_n-exp(alpha_n s)|_*(s)
       <= (beta_n+alpha_n^2/2) s^2 exp(alpha_n s).            (3)
The constant and linear coefficients cancel exactly. The remaining exponential series satisfies sum_(j>=2) (alpha_n s)^j/j! <= (alpha_n s)^2 exp(alpha_n s)/2 by j!>=2(j-2)!.

For a finite subset of factors, telescope the difference between its product and exp((sum alpha_n)s), changing one factor at a time. Each term's remaining factors consist of a subproduct of p and exponentials for disjoint other factors. Including the exponential in (3), their majorant is <=exp((eta+sigma)s), since each subproduct is bounded by exp(eta s), and the sum of all its exponential slopes is <=sigma. Sum (3), use
    sum_n (beta_n+alpha_n^2/2)
          <=sigma/(2y)+(2/y)sigma/2=3sigma/(2y).
This gives the same bound for all finite subproducts. Their coefficients, and the coefficients of their corresponding exp, converge to the full ones by compact convergence. For any finite number of output coefficients pass to the limit; then let that number tend to infinity by nonnegative summation. Hence
    |W-exp(sigma s)|_*(s)
       <= (3sigma/(2y)) s^2 exp((eta+sigma)s)   (s>=0).       (4)
This is a joint deterministic estimate, not a statistical independence or truncation assumption.

For delta>eta+sigma, the factorial-weighted absolute norm of the shifted-symbol difference from exp(-i sgn sigma xi) is
    N_delta=sum_j |q_j-(-i sgn sigma)^j/j!| j! delta^(-j)
       =integral_0^infinity exp(-t)
          |W-exp(sigma s)|_*(t/delta) dt
       <= (3sigma/(y delta^2))(1-(eta+sigma)/delta)^(-3).    (5)
The exact integral identity uses Tonelli and integral exp(-t)t^j dt=j! by integration by parts. For the last inequality integrate the quadratic majorant; the integral of t^2 exp(-a t) is 2/a^3. In particular for delta>=4 eta,
    N_delta <=24 sigma/(y delta^2).                           (6)

For completeness, q(D)K(0)=0 on the actual full entire function, not a finite jet. Indeed the factorial-weighted norm of q at delta is integral exp(-t) W(t/delta) dt <=delta/(delta-eta), finite when delta>eta. Cauchy's derivative estimate thus defines an absolutely convergent bounded functional on the disk sup norm. Apply to the finite Taylor sections of F(z0 exp v) after normalization; each mode exp((n-c-ib)v) is killed because q(n-c-ib)=0. Pass to the locally uniform entire-series limit. The exponential operator exp(-i sgn sigma D) equals evaluation at -i sgn sigma by the ordinary Taylor series; this point is inside the disk delta. Cauchy's estimate applied to their difference with (5) gives
    |K(-i sgn sigma)| <= N_delta max_(|v|<=delta)|K(v)|.     (7)
This is the new translation defect. Compared to #90's comparison with the constant 1, no bound on max|K-1| is required. The linear shifted-symbol term is retained exactly, and the remaining operator cost decreases as 1/y.

## 3. Curvature floor and a stronger density conclusion

Suppose the closed disk |v|<=delta is zero-free for F(z0 exp v), and take c+ib to be the actual logarithmic slope z0 F'(z0)/F(z0). Write K=exp R on this disk, with R(0)=R'(0)=0; the holomorphic log exists by integrating K'/K on the disk. Let
    M_delta=max_(|v|<=delta) |(d/dv)^2 log F(z0 exp v)|.
Twice integrating along the segment from zero gives |R(v)|<=M_delta |v|^2/2. In particular
    log(max|K|/|K(-i sgn sigma)|)
             <= M_delta(delta^2+sigma^2)/2.
Combine (6)-(7) for delta>=4eta to obtain
    M_delta >= [2/(delta^2+sigma^2)] log(y delta^2/(24 sigma)).
                                                               (8)
This is a disk supremum, not a pointwise curvature bound. It is valid even if the displayed logarithm is negative.

Consider any sequence of these germs, with fixed delta>0, y->infinity, |c|<=C y for fixed C>=0. Under zero upper support density, (2) implies eta->0, hence sigma->0; delta>=4eta eventually. Using sigma<=delta/4 in (8) gives
    liminf M_delta/log y >= 2/delta^2.                        (9)
In contrast to #90, which requires uniformly bounded normalized germ error, this excludes even logarithmically growing curvature with a sufficiently small constant. More quantitatively, if
    limsup M_delta/log y <=1/delta^2,
then
    rho >= delta/[4(pi+2C)].                                 (10)
To prove (10), suppose rho is strictly smaller. Pick rho'>rho with (pi+2C)rho'<delta/4. By (2) eta<=delta/4 eventually. Then (8), sigma<=delta/4 and log(y delta^2/(24sigma))>=log y+log(delta/6) imply liminf M_delta/log y>=32/(17delta^2), strictly greater than 1/delta^2. Contradiction. If |c|/y->0, for each positive C use (10) eventually, then send C to zero. This is a cardinality lower bound for the actual upper density.

There is also a shrinking-disk improvement. If S is infinite and |c|<=C y with y->infinity, then y sigma->infinity: each fixed n in S contributes at least 2/(1+(C+1)^2) to y sigma for all sufficiently large y, and take arbitrarily many fixed distinct n. Under upper sparsity eta->0, y eta>=y sigma->infinity. Take delta=4eta at exterior points of a finite-fiber candidate; these disks are zero-free eventually as their centers escape and their radii vanish. Formula (8) then gives, eventually,
    M_(4eta) >= (2/(17 eta^2)) log((2/3)y eta).                (11)
Indeed delta^2+sigma^2<=17eta^2 and y delta^2/(24sigma)>=(2/3)y eta; the log on the right is positive eventually. The earlier bound #90 (7) gave only order eta^(-2) at a constant multiple of eta. The diverging log factor in (11) is a genuine asymptotic gain, independent of any density-decay rate or uniform return bound.

For applicability to the finite-fiber frontier, #90's phase-availability proof is independent of the new curvature bound: for transcendental G and F=P exp G, L(z)=zF'/F outside P's zeros attains c+iy at arbitrarily large exterior z,y for fixed real c. Otherwise it misses a vertical ray; taking the square root of i times the ray-shifted L maps to the right half-plane, and the Cayley transform is bounded on the exterior, hence removable at infinity by the Laurent coefficient estimate. Inverting and squaring makes L meromorphic at infinity. Subtract zP'/P; entire zG' then has polynomial growth and is polynomial, a contradiction. Thus (9),(11) apply on actual phase sequences if the hypothesized F is globally sparse. They do not prove that (10)'s upper curvature hypothesis holds.

## 4. Exact-order stress test for the operator bound

The coefficient of s^2 in W-exp(sigma s) equals
    sum beta_n - (1/2)sum alpha_n^2.
For any finite nonempty support whose distances |n-c| are all >=2y, one has alpha_n<=1/(2y), so this coefficient is >=sigma/(4y). Its factorial-weighted contribution to N_delta is >=sigma/(2y delta^2). The scale of the bound (6) is therefore sharp up to a constant on finite-support models. These are operator-level fixtures, not globally sparse finite-fiber transcendental functions. They rule out dropping the 1/y error without using cancellation or a different comparison.

## 5. Same-function construction with unbounded germ error and exact blank windows

The following extension of the localization construction in #90 tests the enlarged criterion rather than repeating its bounded-flatness case. There exists one zero-free entire F=exp G, F(0)=F'(0)=1, with supported d_k and exact blank windows (d_k,M_k], M_k=(k+2)d_k, exterior positive z_k->infinity, and actual logarithmic slopes lambda_k=c_k+i b_k there such that, with delta=1/32,
    c_k=O(1), b_k=k+O(1),
    M_delta <= (log k)/(2 delta^2)+O(1),
    max_(|v|<=delta)|K_k(v)-1| >= c_* k^(1/4)-1
for some c_*>0. Thus the error in #90's criterion is unbounded along these same germs, while (10) proves upper support density >=1/(128 pi). Lower support density is zero because of the exact blank windows. No assertion is made about other germs of this F, or about being a Fabry counterexample.

Construction (first principles): for integer N>=1 set
    B_N(t)=sum_(j=N)^(2N-1) binom(2N-1,j)t^j(1-t)^(2N-1-j).
This polynomial has order >=N at zero and B_N(t)+B_N(1-t)=1 by the binomial theorem. On |t|<=1/8 its modulus is <=(9/16)^N by the triangle inequality, using binomial sum <=4^N, |t|^j<=8^(-N) and |1-t|^(2N-1-j)<=(9/8)^N. On |t-1|<=1/8 the same bound holds for |1-B_N(t)|. This is a two-disk polynomial localization with an exact Taylor lock.

Start G_0=z, R_0=1, M_0=1. At stage k choose a supported d_k>M_(k-1) of exp G_(k-1), arbitrarily large. The nonconstant zero-free entire exponential has infinitely many coefficients (a nonconstant polynomial has a root). Its degree-d section T_d approximates it uniformly on |z|<=2R_(k-1), with relative error tending to zero by the positive minimum of its modulus. The series log(T_d/exp G_(k-1)) is thus holomorphic there for sufficiently large d, uniformly arbitrarily small, and starts at degree d+1. Truncate it through M_k=(k+2)d to H. Cauchy's estimate on 2R_(k-1) bounds the norm of H on R_(k-1) by twice the sup norm of the log correction, uniformly in M_k. Choose d to make this <=epsilon_k/2, epsilon_k=2^(-k-10). Then g=G_(k-1)+H has exponential agreeing with T_d through M_k, so this entire blank interval and the earlier jets are locked.

Choose z_k>8R_(k-1). On |t-1|<=1/8 define
    phi_k(t)=i k log t + A_k (log t)^2,
    A_k=log k/(4 delta^2).
The principal log on the disk has a convergent Taylor series at 1; it and its square have uniformly convergent Taylor sections there. Approximate phi_k(t)-g(z_k t) by a polynomial p to error <=1/128. Fix this polynomial, choose N>M_k so large that |B_N p|<=epsilon_k/2 on |t|<=1/8 and |(B_N-1)p|<=1/128 on |t-1|<=1/8. Let G_k(z)=g(z)+B_N(z/z_k)p(z/z_k). The change on the old disk is <=epsilon_k; the new term starts above M_k. On the exterior disk |z/z_k-1|<=1/8, |G_k(z)-phi_k(z/z_k)|<=1/64. Choose R_k>=2 z_k so this disk is contained in R_k.

All stage increments sum uniformly on compact disks, giving entire G (Cauchy integral formula on smaller disks verifies derivative convergence), and future increments start beyond the current lock. Thus all locked coefficients of exp G agree with those at their locking stage. Subsequent changes on each exterior disk sum to at most 1/1024. On |v|<=1/16, |exp v-1|<=1/15<1/8 and log(exp v)=v, so
    G(z_k exp v)=i k v + A_k v^2 + e_k(v),   |e_k(v)|<=1/32.
Cauchy's estimates from radius 1/16 give uniformly bounded first and second derivatives of e_k on |v|<=delta=1/32 (e.g. use disks of radius 1/64 there). Therefore the actual slope is i k+e'_k(0), and M_delta<=2A_k+O(1). Along v=delta the normalized logarithmic error is
    A_k delta^2 + e_k(delta)-e_k(0)-delta e'_k(0)
         = (log k)/4 + O(1).
Its real part tends to infinity, yielding the stated error lower bound by the reverse triangle inequality. Apply (10) with |c_k|/b_k->0 to get rho>=delta/(4 pi)=1/(128 pi), since limsup M_delta/log b_k<=1/(2delta^2). Meanwhile A(M_k)/(M_k+1)<=(d_k+1)/(M_k+1)->0. All statements concern a single compact-convergent entire function, not a family of finite jets.

The remaining opposite wall is not artificial: F=exp(exp z-1) is zero-free and infinite order. At an actual log slope L=z exp z with |Im L|=y->infinity and bounded real part, |z|->infinity and the log-coordinate second derivative is (1+z)L, whose modulus/log y diverges. This defeats the upper curvature premise even at the center. It has dense support (all coefficients positive), so does not disprove extraction using global Fabry sparsity. Neither this example nor the localized construction is a counterexample to #517.

## 6. Certification and next target

Finite rational replay tests the full factorial-weighted symbol-difference norm for finite supports, including the exact infinite exponential-tail contribution (geometric sum after the polynomial degree), both the sharper and simplified bounds, second-coefficient lower tests, and scalar radius inequalities. The finite Lean candidates isolate the two quadratic charges, radius denominator and squared-radius comparison. No kernel certification of the infinite-product limit, density theorem or entire construction is asserted. Local command -v lean/lake returned no paths. Dedicated exact-head warnings-as-errors and named transitive standard-axiom audit required; see verify.sh. No external literature search, submission, merge or GRH assumption.

Residual highest-leverage gap: either extract a fixed-radius logarithmic disk with curvature below the threshold (9) on one globally sparse finite-fiber phase sequence, or use the stronger necessary (11) to force actual support recovery through the logarithmic-derivative Hankel and nested-section constraints. The mere existence of large imaginary slopes remains insufficient. The gain from retaining the imaginary translation is rigorous, but neither a proof of the apex nor a certified reduction to an established result.
