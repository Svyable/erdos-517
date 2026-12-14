# Fractional angular tilt: global concentration and the zero-tilt boundary layer

**WRITTEN supporting inequalities and a same-function obstruction. Unrestricted Erdős 517 remains open.** No imported analytic result or GRH assumption is a premise.

## Scan, spec, define, backwards ledger

Canonical Svyable/formal-conjectures AGENTS.md main blob 0e9ed03d43828254182649b4f99e02c3832305dd and exact FormalConjectures/ErdosProblems/517.lean main blob 41f277cb76d31a525d257cbb79e27149207ec11a read before proof work. Svyable/erdos-517 has no root AGENTS.md at main (404); the canonical instructions were available. Toolchain main blob acc704ffe6eefbbe8ec09452a276202748aac923 (Lean v4.35.0-rc2). Scanned own PR inventory through #99, read #99's full proof at c6b81e2fc634c020af7e2c79e1cd914be621d8fc and its dedicated exact-head run 49239058604 (success); also read the summaries of #4, #6, #10, #12, #35-39, #47, #59, #62, #64, #68-73, #85, #87-89. Rechecked latest inventory before isolating branch.

Apex: strictly increasing natural n_k, n_k/k -> infinity, every a_k nonzero, HasSum (a_k z^(n_k)) (f z) for every complex z imply every complex fiber infinite. The existing written reduction subtracts a value having a finite fiber and removes its finite zero divisor: F=P exp G, nonpolynomial, with global zero upper Taylor-support density. Conversely such an F would refute the apex at zero. We neither replace upper density by lower density nor newly kernel-certify this reduction.

Ranked gaps: (1) global density contradiction for F=P exp G; (2) transport the unweighted logarithmic/Hankel defect through regions where the Taylor energy is small, and couple across all scales; (3) determine whether the energy-weighted relative-shape defect of #99 or weaker positive fractional tilts can yield persistent radial pressure. This iteration proves a global integrability obstruction to that persistent-pressure route, obtains a support-sensitive density test from a fractional tilt, and identifies the exact zero-tilt boundary layer carrying the winding discrepancy. No external literature, no claimed novelty priority. The orthogonality, covariance, positive marginal and exceptional-set arguments are methodological analogies only.

## 1. The global budget for the #99 spectral-spread lane

Let F(z)=sum a_n z^n be any nonpolynomial entire function. Write t=log r, E(t)=sum |a_n|² exp(2nt), p_n=|a_n|² exp(2nt)/E(t), mu(t)=sum n p_n. Absolute convergence of the series and every termwise derivative on compact t intervals follows by comparison with the energy at a larger radius (a fixed polynomial factor in n is bounded by a constant times an exponential). Thus mu=(log E)'/2 and
    mu'(t)=2 Var_t(n).
In particular mu is strictly increasing and tends to infinity: for any fixed degree cutoff N choose an occupied degree m>N; the energy fraction below or equal to N is O(exp(-2(m-N)t)). Let T be large enough that mu(T)>0.

For each h>=0 define the actual spectral Laplace variance from #99,
    V_h(t)=sum p_n exp(-2hn) - (sum p_n exp(-hn))².
The pairwise variance identity follows by expanding the square:
    V_h=(1/2) sum_(n,m) p_n p_m (exp(-hn)-exp(-hm))².
The derivative of exp(-h x) has magnitude <=h on x>=0. Thus
    V_h(t)<=h² Var_t(n).
In particular for any real S>=0, with NO regular-radius assumption and allowing adaptive h(t) in [0,S/mu(t)],
    integral_T^infinity sup_(0<=h<=S/mu(t)) V_h(t) dt
      <= S²/(2 mu(T)).                                      (1)
The integral of mu'/mu² is 1/mu(T) since mu tends to infinity. Supremum measurability follows from continuity in h and t and restriction to rational normalized steps. For any v>0 the log-radius measure of {t>=T: sup V_h>=v} is at most S²/(2v mu(T)) by integrating the nonnegative function. No independence or finite truncation.

For #99's bounded relative shape defect Q=|F(re^-h exp(i theta))-ell F(r exp(i theta))|²/(|F(r exp(i theta))|²+|F(re^-h exp(i theta))|²), ell=sum p_n exp(-hn), the exact mean under the combined energy measure is V_h/(1+sum p_n exp(-2hn))<=V_h. At points where both values vanish define Q=0; their combined weight is zero. This follows directly by expanding the numerator and integrating exponentials. Thus (1) bounds the total radial occupation of positive weighted shape pressure, including all adaptive mesoscopic inward steps. In particular the positive-spread branch of #99 cannot persist on a set of infinite log-radius measure for ANY entire function, regardless of support density or zeros. This does not invalidate the conditional defect count at a particular radius.

## 2. Fractional angular tilt and exact harmonic Hessian

Now assume F=P exp G and choose t sufficiently large that the entire annulus under consideration lies beyond every zero of P. Let m=deg P, D=z d/dz, L(t,theta)=D F/F at z=exp(t+i theta), U(t,theta)=log|F(exp(t+i theta))|. Write angle averages with normalized measure dtheta/(2 pi). These functions are smooth on each compact exterior annulus; U is harmonic in (t,theta), U_t=Re L and U_theta=-Im L. For example these identities follow locally by differentiating a holomorphic logarithm; all real quantities are periodic even if the logarithm itself has monodromy.

For real p>0 define
    Z_p(t)=<exp(2p U)>, J_p(t)=log Z_p(t)/(2p),
    w_p=exp(2p U)/Z_p, <X>_p=<X w_p>,
    m_p(t)=J_p'(t)=<Re L>_p.
For p=0 define w_0=1, J_0=<U>, m_0=<Re L>. On any compact exterior t interval these weights and derivatives are continuous, including the p=0 limits, by positivity of |F| there and uniform differentiation of the exponential. The identity <Im L>_p=0 for p>0 follows by integrating the angular derivative of exp(2pU); it also holds at p=0 by periodicity of U. In particular m_p=<L>_p as a complex mean. Let
    W_p(t)=<|L-m_p|²>_p.
Differentiating m_p and integrating by parts in the periodic angle yields
    m_p'=<U_tt>_p+2p Var_p(U_t)
        =2p <U_theta²>_p+2p Var_p(U_t)
        =2p W_p.                                            (2)
Indeed U_tt=-U_thetatheta and the boundary term vanishes by periodicity. Therefore every J_p is convex on the exterior logarithmic interval, and m_p is nondecreasing. For p=1, Z_1=E and m_1=mu by Parseval; (2) also gives W_1=Var_t(n). The identity works for all real p>0, without assuming that F^p is single-valued or holomorphic. In the limit p=0 the exact mean is m_0=m: factor P=c product_(alpha)(z-alpha) with roots repeated by multiplicity, expand log|1-alpha/z| in its convergent power series on the exterior, and average. This gives J_0=log|c|+m t+Re G(0). The polynomial case and constant F are excluded from the mu->infinity claim, not from the exterior identities.

## 3. Support-sensitive secant comparison and a density floor

Let K(t)=max_theta |F|²/E(t)>=1. For 0<p<=1, the concavity of x^p and the pointwise inequality x^p>=x M^(p-1) for 0<x<=M give
    E(t) K(t)^(p-1) in the following normalized form:
    K^(p-1) <= < (|F|²/E)^p > <= 1.
Consequently
    J_1(t)-(1-p)log K(t)/(2p) <= J_p(t) <= J_1(t).           (3)
One can derive the upper bound from x^p<=1+p(x-1) by differentiation of the two sides. Thus no external interpolation theorem is needed.

Take T>0 such that [t-T,t+T] is exterior. Apply convexity of J_p to its left and right secants, using (3) only at the central point for the lower bound on J_p, and J_p<=J_1 at the endpoints. Convexity of J_1 then gives
    mu(t-T) - (1-p)log K(t)/(2pT) <= m_p(t)
       <= mu(t+T) + (1-p)log K(t)/(2pT).                    (4)
In particular let d>=1 integer, delta_d=sup_(N>=d-1) A(N)/(N+1), A(N)=#{n<=N:a_n!=0}. Assume actual energy doubling E(t+1/d)<=B E(t). Cauchy-Schwarz on the full absolutely convergent Taylor series yields
    K(t)<= B sum_(n in S) exp(-2n/d) <= 2 B delta_d d.         (5)
For the last step partition into blocks [jd,(j+1)d-1], each containing <=delta_d d(j+1) support indices; exp(-2j)<=4^(-j), and sum_(j>=0)(j+1)4^(-j)=16/9<2. The series is nonnegative and convergent. Thus the upper bound uses actual support even in an infinite tail; K>=1 ensures the right side is >=1.

Define the positive secant violation
    a=max(0, mu(t-T)-m_p(t), m_p(t)-mu(t+T)).
For 0<p<1, (4)-(5) imply the direct quantitative density test
    delta_d >= exp(2pT a/(1-p))/(2 B d).                     (6)
In particular a violation of size (1-p)/(2pT) log d forces delta_d>=1/(2B), so a cofinal sequence of these violations with bounded B forces positive upper Taylor-support density. This is a sufficient test, not an assertion that a finite-fiber candidate must exhibit the violations. The density is the upper envelope delta_d, not the occupied fraction at only one cutoff.

## 4. Uniform fractional concentration off a finite log-radius set

Fix alpha,beta>0 with alpha+beta<1. For sufficiently large t write d(t)=ceil(mu(t)), T(t)=mu(t)^(-alpha). There is a single exceptional set of finite log-radius measure such that for all remaining sufficiently large t
    mu(t-2T)/mu(t)->1, mu(t+2T)/mu(t)->1.                  (7)
Here and below limits are uniform over the stated good set. Proof: choose a real A>1/alpha and levels x_j=j^A. The strictly increasing continuous mu tending to infinity has a unique crossing time tau_j for each sufficiently high level. Remove [tau_j-2 x_(j-1)^(-alpha),tau_j+2 x_(j-1)^(-alpha)] for all those j. Total length <=4 sum_(j) (j-1)^(-A alpha)<infinity by comparison with the integral of x^(-A alpha). If x_j<=mu(t)<x_(j+1), then t-2T and t+2T lie between the adjacent crossings (otherwise t belongs to a removed interval). Ratios of adjacent x_j tend to one; this proves (7). Enlarge the initial cutoff so that the relevant intervals are exterior, 1/d<=T and mu(t+T)<=2d. Integrating (log E)'=2mu gives E(t+1/d)<=exp(4) E(t). Thus (5) with delta_d<=1 implies log K<=log(2 exp(4) d). Substituting in (4), uniformly for mu(t)^(-beta)<=p<=1,
    |m_p(t)/mu(t)-1|
      <= max(|mu(t+T)/mu(t)-1|, |mu(t-T)/mu(t)-1|)
          + log(2 exp(4) d)/(2 mu(t)^(1-alpha-beta))
      ->0.                                                  (8)
This statement is about ONE actual function and a set of radii with finite removed measure, not a selected regular sequence or a finite jet. Sparsity improves the quantitative logarithmic error in (5); (8) itself needs no sparsity. In particular every polynomially small positive tilt p>=mu^-beta, for any beta<1 with alpha chosen accordingly, has the same leading radial logarithmic slope on this good set.

There is also a global integrated bound over the continuum of tilts, not just fixed p. After increasing the initial cutoff, take G_good to be the above good set with mu/2<=m_p<=2mu simultaneously for all p in [mu^-beta,1]. For T0 beyond this cutoff put u=mu(T0)>=1. Then
    integral_(t>=T0, t in G_good) integral_(mu(t)^(-beta))^1
        W_p(t)/mu(t)² dp dt
      <= 4 beta (1+log u)/u.                               (9)
For each fixed p in (0,1], on the integration set we have mu(t)>=max(u,p^(-1/beta)) and m_p>=mu/2. By (2), monotonicity of m_p, and m_p<=2mu on that set,
    integral W_p/mu² dt
        <= 4 integral_(m_p>=max(u,p^(-1/beta))/2) W_p/m_p² dt
        <= 4/[p max(u,p^(-1/beta))].
For the second inequality integrate m_p'/(2p m_p²) over the indicated upper level set in the exterior; if it is empty the bound is automatic, and if m_p has a finite positive limit the integral is smaller. Tonelli applies to the nonnegative measurable integrand, including the varying domain. Split the resulting p integral at p=u^(-beta). Its low part is 4 integral_0^(u^-beta) p^(1/beta-1) dp=4 beta/u. Its high part is (4/u) integral_(u^-beta)^1 dp/p=4 beta log(u)/u. This proves (9) without claiming a pointwise supremum variance estimate over a continuum of p. It is an integrated quantitative simultaneous marginal concentration.

## 5. Winding discrepancy and exact zero-tilt boundary pressure

The unweighted winding slope is m_0=m, whereas (8) says m_(mu^-beta)~mu->infinity on the good set. Thus the transition in slope is confined to a vanishing tilt interval [0,p0], p0=mu^-beta, in the precise sense of these endpoint and uniform-above-layer statements. No monotonicity in p is assumed.

Fix an exterior radius and write A=U_t, Ubar=<U>, H=max U-Ubar>=0. Differentiation of the normalized angular measure in p gives
    partial_p m_p=2 Cov_p(A,U),
    partial_p <U>_p=2 Var_p(U).
By Cauchy-Schwarz in angle and then p,
    (m_p0-m)^2
       <=4 (integral_0^p0 W_p dp)(integral_0^p0 Var_p(U) dp)
       <=2 H integral_0^p0 W_p dp.                          (10)
The second factor is (<U>_p0-Ubar)/2<=H/2; W_p>=Var_p(A). For H=0, U is constant on the circle and the slope discrepancy is zero (w_p=1), so no division by H is used. Otherwise, on sufficiently late good radii with mu>=4m,
    integral_0^(mu^-beta) W_p(t)/mu(t)^2 dp >= 1/(32 H(t)).
This is a lower bound in the complementary, very small tilt layer to the upper bound (9). It does not assert that the radial integral of 1/H diverges.

A separate exact reciprocal-energy inequality at p=1 is useful. Put R(t)=E(t)<|F|^(-2)> (finite on the exterior circle). The angular random variable 1/w_1 has expectation 1 and variance R-1 under w_1. The covariance of L with 1/w_1 is m-mu, by cancellation of w_1. Hence
    (mu-m)^2 <= W_1(t)(R(t)-1),
    integral_T0^infinity 1/(R(t)-1) dt <= 1/[2(mu(T0)-m)]   (11)
whenever mu(T0)>m and T0 is exterior. The latter uses W_1=mu'/2 and integrates. If R=1, the covariance identity forces mu=m, excluded on this interval. This gives a global necessary budget for inverse energy but no upper bound on R. Jensen alone can make R enormous.

Finally the winding-layer constraint has an unweighted logarithmic moment form. For p>0 the elementary mean value estimate
    |exp(2p U)-exp(2p Ubar)| <= 2p exp(2p max U)|U-Ubar|
and Z_p>=exp(2p Ubar) (integrate exp x>=1+x) imply
    |m_p-m| <= 2p exp(2pH) sqrt(Var_0(U_t) Var_0(U)).       (12)
Subtract the constant exponential in the numerator because <U_t-m>=0. There is no assumption of a bounded unweighted log modulus. The moments in (12) are exact Fourier sums of the same logarithmic coefficients. Write G=sum g_n z^n and s_n=sum_(alpha root of P) alpha^n, with repetitions. On the exterior circle
    U-Ubar = Re sum_(n>=1) (g_n r^n - conj(s_n)/(n r^n)) exp(i n theta),
    U_t-m  = Re sum_(n>=1) (n g_n r^n + conj(s_n)/r^n) exp(i n theta).
The series converge absolutely there, by entire convergence for G and geometric convergence for the finitely many roots; derivatives are justified on compact exterior annuli. Parseval, or expanding finite sums and passing to the uniform limit, gives the two variances as one half of the squared l2 norms of the displayed coefficient sequences. On good radii, if H<=C mu^beta with C fixed, (12) at p0=mu^-beta yields
    sqrt(Var_0(U_t) Var_0(U)) >= exp(-2C) mu^(1+beta)/8.
In particular either H> C mu^beta or this logarithmic moment product is large. The alternative is not a contradiction, since both terms can grow for an infinite-order entire function.

These Fourier sums are tied to the exact nested reciprocal-root data, not new independent coefficient variables. If the order of zero of F at 0 is k, divide both F and its Taylor section T_N by z^k, for N>=k. The resulting constant is nonzero. Their logarithmic jets agree through N-k by the local power series for log(1+w) applied to the quotient, which is 1+O(z^(N-k+1)). Factoring the polynomial section and P/z^k and expanding log(1-z/root) near zero yields, for 1<=n<=N-k,
    n g_n = -sum_(beta root of T_N/z^k) beta^(-n)
             +sum_(alpha nonzero root of P) alpha^(-n).
Both multisets include multiplicities. This exact stabilization does not require choosing an enclosing disk for every section or asserting that all section roots escape. It connects (10)-(12) to the actual Hankel/power-sum sequence. The exterior positive root powers s_n and the interior reciprocal powers here play distinct roles.

## 6. Counterexample-side obstruction: cofinal regular cutoffs are NOT the good set

The exceptional-set condition in (8) cannot be dropped in favor of the one-step regular energy doubling used in #99, even with arbitrarily long finite sparse horizons. Reuse the explicit same-function compact construction in #99 PROOF.md section 5 (written, not kernel-certified), and verify the new conclusion directly. At the jth radius R_j that construction uses an integer frequency q_j -> infinity and
    G(z)=g_j(z)+q_j (z/R_j)^q_j + e_j(z) on |z|<=2 R_j,
where ||g_j||_(2R_j)=o(q_j^(3/4)), ||e_j||_(2R_j)=O(2^-j). Here g_j is the preceding polynomial and e_j the combined Taylor-locking and future compact-limit corrections, entire on this disk. Its Taylor coefficients of exp G through each prescribed finite horizon are exactly those of T_L exp(q_j(z/R_j)^q_j): this is proved there by truncating the small holomorphic logarithm of T_L/exp g_j above the old lock, then adding the new monomial and a dense-recovery polynomial beyond the horizon. Each increment is summably small on the previous compact disk; future increments preserve the earlier jets, so the limiting entire exp G is zero-free. The proof there verifies mu(log R_j)~q_j² and E(t_j+1/d_j)/E(t_j)->exp(2), d_j=ceil(mu). Briefly log E(t_j+u)=2q_j exp(q_j u)+O(||g_j||+log q_j+1) for |q_j u|<=1 by integrating exp(2q_j exp(q_j u) cos theta); the lower bound integrates |theta|<=1/sqrt(q_j exp(q_j u)), and convex secants of length q_j^(-5/4) give the actual mean on |u|=O(q_j^-2). Thus regularity belongs to the final function.

Choose any beta in (1/2,1), p_j=mu(t_j)^(-beta). On |z|=R_j, |U|=O(q_j), hence sup_theta |2p_j U|=O(q_j^(1-2beta))->0. The density w_(p_j) tends uniformly to one. Cauchy's estimate on disks of radius R_j contained in |z|<=2R_j (or the Taylor Cauchy coefficient sum with a slightly larger radius than R_j) gives ||D g_j+D e_j||_(R_j)=o(q_j). Therefore sup |U_t|<=q_j²+o(q_j), while <U_t>=0 exactly because F is zero-free. It follows that
    |m_(p_j)(t_j)|/mu(t_j)
       <= (sup |U_t|/mu(t_j)) sup |w_(p_j)-1| ->0.
This is the opposite of (8), at cofinal ACTUAL one-step regular energy cutoffs. It proves that the wider two-sided fractional secant regularity cannot be replaced by one-step energy regularity or local sparsity. The prior construction has arbitrarily prescribed finite sparse horizons and arbitrarily long blank windows on the same final function, but deliberately dense recovery after each horizon, so upper density one. Not a Fabry counterexample, and no positive-width set of failures contradicting (7) is claimed. The simple model exp(A z^q) also makes the tilt transition explicit when p A is small, but the same-function construction is needed to test arbitrary horizons.

## 7. Certification boundary and residual

New supporting inequalities: (1) is a global occupation cap for the #99 spectral-spread lane, (6) a direct support-sensitive density criterion, (8)-(9) global continuum fractional-tilt concentration, (10)-(12) necessary complementary zero-tilt pressure and reciprocal-energy budgets. The limiting conclusions use the full actual function and explicit summable exceptional sets; no inference from finite computation to unrestricted analysis.

Highest leverage remaining target: control the zero-tilt boundary pressure in (10)-(12) using simultaneous stabilized reciprocal-root powers, actual support restrictions at ALL scales and their nested repair coefficients. Either derive the secant violation threshold in (6) at cofinal comparable radii or prove another lower density bound from the necessarily concentrated logarithmic/reciprocal pressure. We have not established either. In particular positive spectral spread cannot be demanded on a set of infinite radial measure; entropy or variance may move into the vanishing tilt interval, and the construction in section 6 defeats an automatic broad-regularity shortcut. No quantitative bound on H or inverse energy sufficient for contradiction is proved.

Finite regressions cover the exact pairwise variance and discrete Lipschitz envelope, rational fractional-tilt interpolation, weighted covariance, scalar secant and boundary pressure implications. Finite Lean candidates test only scalar algebra. Local lean and lake absent; dedicated exact-head warning-as-error and named transitive standard-axiom audit required. The analytic arguments and the reused compact construction are written, not kernel-certified. No external research, GRH premise, submission, merge, priority or solved-status change.
