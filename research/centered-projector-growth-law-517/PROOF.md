# Exact centered support projector and adaptive radial growth law

**WRITTEN supporting theorem, not a resolution of unrestricted Erdős 517.** 2026-12-13.

## Scan / pinned specification / gap ledger

Canonical Svyable/formal-conjectures AGENTS.md main blob 0e9ed03d43828254182649b4f99e02c3832305dd and exact FormalConjectures/ErdosProblems/517.lean main blob 41f277cb76d31a525d257cbb79e27149207ec11a read first. Own PR inventory through #87 at initial scan; #88 appeared concurrently and was read before landing. Read #11's own local Euler projector proof (branch research/local-euler-projectors, head reported 879558c57b2974eff0314747e0d0a7f907c5ee9b), #86 and #87 full proofs, #88 metadata and related internal descriptions. #87 head 77ec8cd8b7a2d07e437d8932c5c0d6044c0342a6 dedicated workflow 49168027750 and ordinary workflow 49168027673 succeeded; those certify its finite Lean declarations only. No external sources followed or used.

Apex: strictly increasing n_k with n_k/k -> infinity, nonzero a_k and HasSum (a_k z^(n_k)) (f z) for every complex z imply every complex fiber is infinite. Existing written reduction: subtract the finite-fiber value, remove the initial monomial and normalize the constant, factor the remaining finitely many zeros into P and integrate the logarithmic derivative of the zero-free quotient. Exclude every nonpolynomial entire F=P exp G with F(0)!=0 and zero upper density of its actual Taylor support. No new kernel certification of that reduction.

Backwards gaps ranked: (1) global upper-density contradiction for one fixed F; (2) force actual recovery density rather than arbitrarily fast central-index movement; (3) obtain a local growth constraint with exact full-support and geometry-dependent cost rather than a fixed angular power scale or a finite truncation error. Attack (3). #11 constructs cardinal differential symbols using an unshifted canonical product and a denominator normalization. Centering the symbol at the actual tagged degree removes that normalization, and its absolute differential norm has an explicit Laplace integral. #88 instead uses a finite angular recurrence with a true entire tail and gives a movement scale O((K/d) log(d/K)) for K in a comparable degree band. The present route does not claim to improve that bound for arbitrary clustered supports. It gives an exact full-support inequality without any omitted-tail conditioning, and removes the logarithmic loss on well-separated sparse supports, including an explicit divergent-reciprocal support. No priority claim beyond the permitted internal scan.

## 1. Exact centered infinite-order projector

Let S be an infinite subset of the nonnegative integers with A(x)=#{n in S:n<=x}=o(x), and F(z)=sum_(n in S) a_n z^n entire; take S to be the actual support unless otherwise stated. Fix d in S, a_d!=0. Define the multiset of nonzero distances from d and its counting function:
    R_d={|n-d|: n in S, n!=d},  A_d(t)=#{m in R_d:m<=t}.
Distances can be repeated (at most twice). For fixed d, A_d(t)<=A(d+t)=o(t) as t increases. Form
    Q_d(xi)=prod_(m in R_d)(1-xi^2/m^2),
    V_d(x)=prod_(m in R_d)(1+x^2/m^2), x>=0.
Both products converge locally uniformly since each positive integer distance appears at most twice and sum 1/m^2 converges. In particular Q_d(0)=1 and Q_d(n-d)=0 for n in S other than d.

For delta>0 define the exact absolute differential norm
    C_d(delta)=integral_0^infinity exp(-t) V_d(t/delta) dt.       (1)
To bound it, Tonelli on the elementary identity obtained by differentiating log(1+x^2/s^2) in s gives
    log V_d(x)=integral_0^infinity 2 x^2 A_d(s)/(s(s^2+x^2)) ds. (2)
For R>=1 put
    H_d(R)=2 sum_(m in R_d,m<=R) log(R/m),
    lambda_d(R)=sup_(s>=R) A_d(s)/s.
The part of (2) up to R is at most H_d(R), by integrating 2 A_d(s)/s; the rest is at most pi lambda_d(R) x, by integrating 2 x^2/(s^2+x^2) over the positive ray. Thus, for delta>pi lambda_d(R),
    C_d(delta)<= exp(H_d(R))/(1-pi lambda_d(R)/delta).           (3)
Since lambda_d(R)->0 for fixed d, (1) is finite at EVERY delta>0. In particular delta>=2 pi lambda_d(R) gives C_d(delta)<=2 exp(H_d(R)). The special case R=1 has H_d(1)=0: if the entire shifted support has small counting slope, the projector cost is at most 2, regardless of degree.

Write Q_d(xi)=sum_j c_j xi^j. The absolute coefficient series is V_d(x) for x>=0: expand finite products into their alternating even coefficients and pass to the limit by monotone sums of the nonnegative elementary symmetric functions (or coefficient convergence on a fixed complex circle). Tonelli and integral_0^infinity exp(-t)t^j dt=j! (integration by parts) give
    sum_j |c_j| j! delta^(-j)=C_d(delta).                       (4)
For an entire H(w), the Cauchy bound |H^(j)(w)|<=j! delta^(-j) sup_(|v|<=delta)|H(w+v)| makes the infinite differential operator Q_d(D_w) absolutely convergent and continuous in the local disk sup norm. Its eigenvalue on exp((n-d)w) is exactly Q_d(n-d).

At any fixed log radius u define
    H(w)=F(exp(u+w))/(a_d exp(d(u+w))).
Its centered exponential series converges locally uniformly in the w-plane, including the finitely many negative modes. Applying the operator first to Taylor sections and then passing to their limit using (4), obtain
    Q_d(D_w) H(w)=1.
Therefore at EVERY angle theta, with no truncation or remainder term,
    max_(|v|<=delta) |H(i theta+v)| >= 1/C_d(delta).             (5)
This centered extraction remains exact for the infinite entire series. It uses no favorable angular phases or statistical independence.

## 2. All-angle harmonic growth obstruction

Suppose F=P exp G has finitely many zeros, P nonzero polynomial of degree D, G entire, F nonpolynomial. Choose u and a>0 with the closed annulus exp(u-a)<=|z|<=exp(u+a) beyond every root of P. Let H be as above for any actual supported d. Set
    U=sum_(n in S) |a_n/a_d| exp((n-d)u+a|n-d|).
The series converges; U>=1 and |H(w)|<=U on |Re w|<=a. Then V=log U-log|H| is nonnegative harmonic on that strip. Its angular mean at x is its mean at zero plus (d-D)x: the mean of Re G is Re G(0), and each polynomial root contributes u+x to the mean log modulus outside all roots by expanding log(1-alpha/z) on the circle. Hence
    a(d-D)<=mean_theta V(i theta).

Take 0<delta<a. At the point supplied by (5), V<=log U+log C_d(delta). The nonnegative harmonic Harnack inequality on the disk of radius a centered at i theta gives the center value at most (a+delta)/(a-delta) times that point value. For completeness, the Poisson kernel on a smaller disk of radius a' between delta and a is bounded below by (a'-delta)/(a'+delta); this follows from the geometric-series expression for the kernel. Integrate the boundary values, use their mean at the center, and let a' increase to a. Add a positive constant then decrease it to zero if needed. Integrating the resulting all-angle inequality yields
    a(d-D) <= ((a+delta)/(a-delta))(log U+log C_d(delta)).        (6)
In contrast to the previous local entropy or determinant bounds, (6) is an all-angle result with an exact full-support distance profile and no tail error. It also applies to a tagged coefficient that is not maximal, paying its actual normalization in U.

Now let mu(u)=max_n |a_n| exp(nu), nu(u) the largest maximizing index, and choose d=nu(u). The envelope log mu is convex and locally a maximum of finitely many affine functions: high-index terms tend uniformly to zero on compact u intervals by absolute convergence at the right endpoint, and the constant term gives a fixed positive lower bound. In particular nu is nondecreasing, locally bounded, and tends to infinity for a nonpolynomial entire F. Its value agrees with the derivative of log mu except at locally finitely many ties.

For h=2a define
    Delta=max(nu(u+h)-d, d-nu(u-h)).
Comparing each endpoint's maximizing line with its value at u gives
    |a_n| exp(nu)/mu(u)<=exp(h Delta-h|n-d|) for n!=d.
Summing after the shift by a|n-d| bounds U by
    U<=exp(2a Delta) coth(a/2).
Set delta=a/2 in (6) to obtain the exact necessary inequality
    a(d-D)<=3[2a Delta+log coth(a/2)+log C_d(a/2)].             (7)
For any R>=1 satisfying
    a>=4 pi lambda_d(R),
    H_d(R)+log 2+log coth(a/2)<=a d/24,                        (8)
and d>=max(1,8D), equations (3),(7) imply Delta>=d/8. Indeed the right side is at most 6a Delta+a d/8, while the left is at least 7 a d/8. This is a support-adaptive, tail-free central-index movement theorem valid at every sufficiently exterior radius with such a certificate (8). The center may move both radially and angularly inside the Cauchy disk, which is why the strip bound (6) explicitly pays its full radial mass U.

## 3. Uniform global growth law from zero upper support density

Write epsilon(x)=sup_(t>=x) A(t)/t, positive, nonincreasing and tending to zero. For large d with epsilon(d)<=1 choose R=d. Then lambda_d(d)<=2 epsilon(d) since A_d(s)<=A(d+s) for s>=d. Let K=A_d(d)<=2d epsilon(d). Listing distances in increasing order gives m_j>=j/2. Using sum_(j<=K) log j >= integral_1^K log t dt >= K log K-K, one gets
    H_d(d)<=2K log(2 e d/K)<=4d epsilon(d) log(e/epsilon(d)).
The zero-count case K=0 has H=0. The last inequality uses the increasing function K log(2ed/K) on 0<K<=2d.

For large real x>=1 with epsilon(x)<=1 define the nonincreasing profile
    a(x)=8 pi epsilon(x)+96 epsilon(x) log(e/epsilon(x))
                      +24 log(2(1+2x))/x.                      (9)
It tends to zero. Monotonicity follows by differentiation of t log(e/t) on 0<t<=1 and log(2+4x)/x on x>=1. The last term ensures a>=1/d at x=d, so log coth(a/2)<=log(1+2/a)<=log(1+2d) (use exp(a)>=1+a). Therefore (9) satisfies (8) with R=d.

For all sufficiently large u (so the annuli are beyond P's zeros), put d=nu(u) and v=u+2a(d). Then e=nu(v)>=d and a(e)<=a(d); the adaptive interval around v lies within [u,u+4a(d)]. The movement Delta at v is at least e/8, so monotonicity gives
    nu(u+4a(nu(u))) >= (9/8) nu(u).                            (10)
This uses the same fixed F and its actual support at every radius. More generally (10) holds for ANY nonincreasing positive profile a(x)->0 that satisfies (8), possibly with different cutoffs R at each actual supported d, for all sufficiently large d.

Consequences: for each fixed H>0, nu(u+H)/nu(u)->infinity. Given any integer k, for all large u one has 4a(nu(u))<=H/k, and applying (10) at k successive steps of length H/k yields the ratio >=(9/8)^k. Moreover for q=9/8 and levels N_j=q^j beyond the initial threshold, the time spent with N_j<=nu(u)<N_(j+1) is at most 4a(N_j), even if nu skips some levels. Indeed start at any time in that interval and apply (10) by that time plus 4a(N_j); monotonicity and the profile give nu>=q times the starting index. The intervals are ordered by monotonicity. Since nu is locally bounded and unbounded along the log-radius ray, their lengths must sum to infinity, so necessarily sum_j a(N_j)=infinity. Also integration of the piecewise affine envelope gives the quantitative growth budget
    log mu(u)-log mu(u_start)
       <= 4 q sum_(j_start<=j<=J) N_j a(N_j),
where J is the level containing nu(u); allow the first partial interval and omit empty levels. All statements concern full infinite series, not finite-jet control. For (9), the summability obstruction alone is not stronger than the Fejer case; the new information is the uniform growth law and the optimized distance-profile version.

## 4. Remove the logarithmic loss for separated divergent-reciprocal supports

This is a strict scale improvement over a comparable-band count with an extra log(d/K) factor on the following support class. Define
    n_j=j L_j, L_j=1+floor(log_2 j), j>=1,
    S_*={0} union {n_j:j>=1}.
The n_j are strictly increasing, n_j/j -> infinity, and sum_j 1/n_j diverges: each dyadic j-block [2^k,2^(k+1)) contributes >=1/(2(k+1)). Thus this is a genuine Fabry-not-Fejer support. Its upper density is zero since n_j/j -> infinity. The following applies to any infinite subset of S_* as well.

For d=n_j with j>=16, the full shifted counting slope
    lambda_d(1)=sup_(t>=1) A_d(t)/t <=8/L_j.
For 0<t<d/2, every n_i within distance t of d has i>=j/2 (since i<j/2 implies n_i<=i L_j<d/2). All gaps between such i and j are >=L_j-1, as n_(i+1)-n_i>=L_i and L_i>=L_j-1. The count on both sides is at most 2t/(L_j-1). For t>=d/2, split the counting set into i<j/2 (at most j/2) and i>=j/2 (then n_i>=i(L_j-1), so at most (d+t)/(L_j-1) indices); include 0 at cost one. Dividing by t gives at most (1+2/j)/L_j+3/(L_j-1)<=8/L_j. Since L_j<=j and log_2 d<=2 log_2 j<2L_j, this is <=16/log_2 d<=16/log d for large d. For a subset of S_* the shifted count is no larger at each tag d belonging to it.

Use R=1, so H_d(R)=0. Conditions (8) hold for all sufficiently large d with
    a(d)=512/log d.
Indeed a>=4 pi lambda_d(1) using pi<=4, and the second condition follows from a>=1/d and log(2(1+2d))=o(d/log d). This is O(1/log d), whereas for the full S_* the comparable-band count K=#(S_* intersect [d/2,2d]) is of order d/log d. To check the latter, the upper bound follows by the preceding count with t=d; for j<=i<=floor(5j/4), n_i<= (5j/4)(L_j+1)<=2d for large j, giving a lower bound of order j=d/L_j. Thus a term-count scale O((K/d) log(d/K)) has order log log d/log d on the full support. The exact shifted projector removes that logarithmic loss here. No claim of improvement for arbitrarily clustered supports.

If a nonpolynomial F supported in S_* has finite fibers at zero, (10) now forces a quantitative lower growth rate. Take C=512, q=9/8, levels q^j. Their occupancy lengths are at most 4C/(j log q). If the current level is J, summing lengths from a fixed initial level gives
    u <= O_F(1)+(4C/log q) log J
by integral comparison of the harmonic sum (enlarge the constant for the first level). As J<=log nu(u)/log q and nu(u)>=q^J, this implies
    log nu(u) >= c_F exp(kappa u),    kappa=log q/(4C)>0
for all sufficiently large u. Finally log mu(u)>=log mu(u-1)+nu(u-1)>=nu(u-1) eventually by monotonicity and the envelope integral; M_F(exp u)>=mu(u) by the Cauchy coefficient bound. Therefore
    log log M_F(r)>=c'_F r^kappa for all sufficiently large r.   (11)
This is an unconditional written necessary condition (finite-zero hypothesis and specified support), not a proof of all finite-fiber exclusion for this support. It rules out, in particular, any growth on this support with log log M_F(r)=o(r^kappa). The general movement theorem (7)-(10) does not assume this particular support.

## 5. Adversarial checks and limits

Dense clusters explain why one cannot use an arbitrarily small fixed-power disk with the exact projector. If d+1,...,d+K belong to S, the coefficient of x^(2K) in V_d is at least 1/(K!)^2. Equation (4) therefore gives
    C_d(delta)>=(2K)!/((K!)^2 delta^(2K))>=delta^(-2K).
For delta=d^(-alpha), alpha>0, and a cluster K of order d/log d, log C_d(delta) has order at least d, much bigger than d delta. A globally zero-upper-density set can have such clusters cofinally (e.g. disjoint blocks at doubly exponential d with K=floor(d/log d)); their relative widths tend to zero, and the total count through a block is dominated by its last cluster. Thus the fixed-power cost obstruction is real even with global upper sparsity. No finite-fiber function on such a support is claimed.

Genuine zero-free calibration: F(z)=exp(z^m) for fixed positive integer m has S=m N. At d=mk its positive distances include every multiple m j, j>=1. Thus V_d(t/delta)>=(2)^(floor(t/(m delta))) by keeping those m j<=t/delta. For delta<=log 2/m the integrand in (1) is bounded below by 1/2 for all t, hence C_d(delta)=infinity. This verifies why arbitrarily tiny disks cannot be taken without the density assumption. This F has density 1/m, not Fabry. Zero-free entire functions with arbitrarily long exact blank jets remain available via exp(truncated formal log T); (5) is about the actual full support, not the truncated jet. We do not infer a uniform next-support return from it.

Residual gap: a growth law (even (11)) does not itself contradict arbitrary infinite-order entireness. The decisive missing bridge remains converting forced growth/dispersion into actual coefficient-count density or disproving that possibility. A potential follow-up is to couple the exact shifted projector cost (7) to the common-tail reflected defect (#83) without assuming the actual masked target is large. The envelope and support-distance geometry are now explicit, but no proof of the missing coupling is claimed.

## 6. Certification

Exact finite rational checker evaluates the actual finite centered polynomials, verifies tagged extraction including duplicate distances, computes factorial-weighted norms, checks the explicit cutoff certificate (using a rational safe constant 8>2 pi), and tests separated-support counts. Finite regression does not prove infinite product convergence or analytic Harnack. Lean candidates isolate the exact scalar movement and monotone-window growth implications; no claim of formalizing the entire analytic argument. Local lean/lake absent (command -v checked). Dedicated exact-head warning-as-error and named transitive standard-axiom audit required. No external search, GRH premise, solved-status change, merge or public submission.
