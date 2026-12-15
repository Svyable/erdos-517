# Annular Harnack dispersion of the maximum-term envelope

**WRITTEN supporting theorem and obstruction; unrestricted Erdős 517 remains open.** 2026-12-13.

## Scan / spec / backward gaps

Canonical Svyable/formal-conjectures AGENTS.md main blob 0e9ed03d43828254182649b4f99e02c3832305dd; exact FormalConjectures/ErdosProblems/517.lean main blob 41f277cb76d31a525d257cbb79e27149207ec11a. Read canonical instructions and exact signature, own PR inventory through #84, #5/#31/#39/#51/#53/#55/#61/#76/#83/#84 descriptions and current #84 verification. #84 exact head e6821916319da535d2e9bb0f5af3c68cd761a193 passed both dedicated run 49155891360 and ordinary run 49155891300. No external search or GRH premise.

Apex: strictly increasing natural n_k with n_k/k -> infinity, all a_k != 0 and HasSum (a_k z^(n_k)) (f z) for every complex z imply every complex fiber infinite. Existing written reduction: normalize f minus a hypothetical finite-fiber value, remove its initial monomial, factor the remaining zeros into P and integrate the logarithmic derivative of the zero-free quotient. Then F=P exp G is nonpolynomial with zero upper Taylor-support density, F(0)!=0. Excluding all such F gives the apex. No new kernel certification of this reduction.

Ranked gaps: (1) global upper-density contradiction; (2) force either comparable-cutoff recovery or a density rebound from skipped maximum indices and connect the actual defect to forbidden repair coordinates; (3) obtain a genuinely finite-fiber-dependent restriction on the sequence of maximum-term indices, rather than only entireness/decay/regular-radius selection. Attack (3). #84 gave an entire globally sparse hidden-anchor obstruction to comparable tail localization, with plateau lengths one. #5 discussed rapid variation of log maximum modulus; #31 gives dominant-monomial Rouche, #51 a Jensen repair lag. The present argument instead bounds the *length of each maximum-term plateau* by an explicit universal annular Harnack constant and obtains a global divergent-series restriction on the actual envelope vertices. No assertion of novelty beyond this internal scan.

## 1. Definitions and exact annular dispersion inequality

Let F(z)=sum_n a_n z^n=P(z) exp G(z) be a nonpolynomial entire function with a_0!=0, P nonzero polynomial, G entire. D=deg P. Write mu(u)=max_n |a_n| exp(nu) and nu(u) for the largest maximizing index. The maximum is attained, since entire-series terms tend to zero at every finite radius. On every compact real interval only finitely many indices can maximize: all high-index absolute terms are uniformly small using convergence at the right endpoint, while the constant term is a fixed positive lower bound. The envelope log mu is consequently convex, locally piecewise affine, with nondecreasing slope nu. It tends to unbounded indices since every fixed prefix is eventually exceeded by a fixed higher nonzero term.

Fix u and h>0 with the annulus exp(u-h)<=|z|<=exp(u+h) outside all roots of P. Choose 0<a<h, delta=h-a. Set d=nu(u), d_minus=nu(u-h), d_plus=nu(u+h), Delta_minus=d-d_minus, Delta_plus=d_plus-d; all differences nonnegative. For n!=d let x_n=|a_n|exp(nu)/mu(u). By the envelope's monotone slopes,
  mu(u+h)/mu(u) <= exp(h d_plus),
  mu(u-h)/mu(u) <= exp(-h d_minus).
This follows directly by comparing the endpoint maximizing line with its value at u. Hence
  x_n <= exp(h Delta_plus-h(n-d))  (n>d),
  x_n <= exp(h Delta_minus-h(d-n)) (n<d).

In the vertical strip |Re w|<=a define H(w)=F(exp(u+w))/(a_d exp(d(u+w))). Its constant angular Fourier coefficient at Re w=0 is 1, since the original power series converges absolutely. It is holomorphic and nonvanishing on a neighborhood of the closed strip; 2pi-periodic in Im w (d integer). The absolute series gives
  |H(w)| <= U_actual :=
    1+sum_(n!=d) x_n exp(a |n-d|)
  <= U_support :=
    1+exp(h Delta_plus) sum_(n>d,a_n!=0) exp(-delta(n-d))
     +exp(h Delta_minus) sum_(n<d,a_n!=0) exp(-delta(d-n)).
Both sums finite as geometric majorants; the latter uses actual support on both sides of the central index. In particular
  U_support <= 1+(exp(h Delta_plus)+exp(h Delta_minus))/(exp(delta)-1)
            <= exp(h Delta) coth(delta/2),
where Delta=max(Delta_plus,Delta_minus), coth(delta/2)=(exp(delta)+1)/(exp(delta)-1). No independence or coefficient-phase premise enters.

For ANY such uniform bound U>=1, set V(w)=log U-log|H(w)|, nonnegative harmonic on the strip. Some theta0 has |H(i theta0)|>=1, since the mean of H is 1. Thus V(i theta0)<=log U. We may translate imaginary coordinates by theta0. The conformal map phi(w)=tan(pi w/(4a)) maps the open strip |Re w|<a onto the disk: write tan via the Cayley transform of exp(i pi w/(2a)), which is in the right half-plane with all positive-real-part values attained. At w=i theta, |phi|=tanh(pi |theta|/(4a)). For positive harmonic v on the disk, its value at z is at most (1+|z|)/(1-|z|) times v(0). To derive it, use the disk Poisson kernel on a circle of radius R>|z|, obtained by summing the geometric Fourier series 1+2 Re sum_(k>=1)(z/R)^k exp(-ik theta), and the harmonic mean property. The kernel is bounded by (R+|z|)/(R-|z|); let R increase to one. For nonnegative v apply to v+epsilon and let epsilon decrease to zero. Composing with phi inverse therefore gives
  V(i theta0+i theta) <= exp(pi |theta|/(2a)) log U.
Integrate theta from -pi to pi using periodicity:
  mean_theta V(i theta) <= (2a/pi^2)(exp(pi^2/(2a))-1) log U.       (1)

On the other hand the angular mean of log|F(exp(u+x+i theta))| is C+D x for |x|<=a. Factor P into its roots; because every root is strictly inside exp(u-a), each factor's log mean is u+x plus constant, by expanding log(1-beta exp(-u-x-i theta)) and integrating. The entire G contributes Re G(0) by its Taylor series. Thus mean V(x+i theta)=mean V(i theta)+(d-D)x. At x=-a its mean is nonnegative, so
  (d-D)a <= mean V(i theta).                                    (2)
Combining (1) and (2), cancelling a>0, yields the exact necessary condition
  d-D <= C(a) log U,   C(a)=2/pi^2 (exp(pi^2/(2a))-1).            (3)
It remains true with U_actual, U_support, or their universal bound above. In particular
  Delta >= ((d-D)/C(a) - log coth((h-a)/2))/h.                    (4)
This is a two-sided dispersion lower bound on the actual maximum-term envelope of one fixed finite-fiber function, at any permitted radius, with no dependence on order of G. Negative lower bounds are merely vacuous. For fixed h,a and large d it forces a positive fraction of d as index movement at one of the two endpoints. It does not force any number of intermediate supported indices.

## 2. Plateau length and a global summability obstruction

If d maximizes throughout [u-h,u+h], the estimates for Delta_plus and Delta_minus can be taken zero, even if ties at the endpoints select another largest index: use the line for d at each endpoint. Therefore
  d-D <= (2/pi^2)(exp(pi^2/(2a))-1) log coth((h-a)/2).           (5)
This sharpens the statement "no fixed-width plateau at arbitrarily large d". For a plateau of length ell_d=2h wholly outside the fixed zero radius, take a=(1-epsilon)h for fixed 0<epsilon<1. The right side of (5) decreases with h and is finite for every positive h, so h tends to zero along any sequence d tending to infinity. Taking logarithms using exp(t)-1<=exp(t) gives
  h log(d-D) <= pi^2/(2(1-epsilon))
                   + h log[(2/pi^2) log coth(epsilon h/2)].
The last term tends to zero: for small h, coth(epsilon h/2)=1+2/(exp(epsilon h)-1)<=1+2/(epsilon h), and it is also bounded below by a fixed constant >1 for small h. Thus the logarithm of its log grows at most as log log(1/h) plus a fixed constant. Also log(d-D)/log d ->1 for fixed D. Hence
  limsup_(d->infty) ell_d log d <= pi^2/(1-epsilon).
Let epsilon decrease to zero to obtain limsup <=pi^2. Endpoints of plateaus cause no issue by using strictly shorter interior intervals and taking their lengths to ell_d. For sufficiently large d the entire plateau lies beyond the zeros, by local boundedness of nu.

Let V be the set of indices with positive-length plateau. Each is a single interval, since a line that maximizes at two points maximizes between them. Locally the envelope has finitely many crossing points, so the positive-length plateaus cover the entire positive log-radius ray except a countable locally finite set. Every plateau has finite length since nu tends to infinity. Their lengths must sum to infinity (including or excluding finitely many small indices does not change this). The previous limsup bound implies
  sum_(d in V,d>=2) 1/log d = infinity.                          (6)
In particular if the ordered late positive-width vertices d_j satisfy log d_j >= c j^(1+eta) eventually for some c,eta>0, finite fibers are impossible (compare to the convergent p-series, e.g. dyadic grouping). The doubly exponential anchor envelope from #84 is excluded by this criterion, even after adding infinitely many hidden nonvertex support indices. This is an actual use of the finite-fiber hypothesis, not a statement about arbitrary entire sparse series.

## 3. Why the envelope criterion does not finish the problem

A globally zero-density series with divergent reciprocal support can have unbounded successive maximum-term ratios while satisfying the scalar plateau-width obstruction (6) and even ell_d log d=log 2 at every anchor. Here is an explicit entire series, not claimed finite-fiber.

Set L_j=1+floor(log_2 j) for j>=1; d_j=2^(j L_j), h_j=1/(j L_j), U_0=0, U_j=sum_(i=1)^j h_i. The series sum h_j diverges: on 2^k<=j<2^(k+1), L_j=k+1 and the block sum >=1/(2(k+1)). The ratios d_(j+1)/d_j >=2^L_j tend to infinity. Put c_(d_1)=0 and recursively
  c_(d_(j+1))=c_(d_j)-(d_(j+1)-d_j) U_j.
The anchor lines c_n+n u meet successively at increasing U_j, so anchor d_j is the largest maximum index on [U_(j-1),U_j) except the right endpoint (the next anchor is largest there). More explicitly, each comparison with an earlier or later anchor is a telescoping sum of successive slope differences multiplied by u-U_i, all of the required sign.

Add support S consisting of 0,1, all anchors, and, for integers k>=2, all multiples of k in [2^k,2^(k+1)). This S has zero upper density: for all k>=k0 the count up to X is <=X/k0+O(log X), plus a fixed finite prefix, and anchors contribute O(log X) since d_j>=2^j. Its positive reciprocal sum diverges since each complete dyadic block contributes >=(2^k/k-1)/2^(k+1). For n in S strictly between d_j and d_(j+1) define
  c_n=c_(d_(j+1))+(d_(j+1)-n)U_(j-1)-1.
For 0,1 take c_n<0. Let a_n=exp(c_n)>0 on S and 0 otherwise. Every hidden line is strictly below the anchor envelope: at u=U_j its value is strictly less than the two coincident anchor lines, so for u<=U_j it stays below the lower-degree anchor and for u>=U_j it stays below the higher-degree anchor. In addition for u>=U_(j-1) the hidden line in the jth gap is below the next anchor by at least one. For u in the jth plateau, any hidden line in a subsequent gap lies below its own lower-degree anchor (which in turn lies below or equals the next anchor of j). Consequently the tail maximum over n>d_j during that plateau is d_(j+1). Thus the lag ratio tends to infinity despite ell_(d_j)=h_j and h_j log d_j=log 2<pi^2.

Entireness: c_(d_j)/d_j tends to minus infinity, because for every T>0 eventually each anchor decrement is >= T times the positive degree increment (U_j tends to infinity). Intermediate c_n are below the linear interpolation between the adjacent anchor log-coefficients: their line at U_j is below the coincident anchor lines. Dividing by n shows c_n/n is at most the maximum of the two endpoint ratios (write n as the same convex combination of degrees). Hence c_n/n -> -infinity along S. For every finite radius terms are eventually bounded by a geometric series, proving absolute locally uniform convergence and entireness. No assertion of finitely many zeros; indeed the theorem here only kills the faster-anchor obstruction of #84, not this example. The example satisfies the scalar plateau cap, not necessarily every stronger support-sensitive inequality (3).

Zero-free calibration: exp(z^m) has supported degrees mk and coefficients 1/k!, so mk is its largest maximizing index for k<=r^m<k+1 (k>=1). Its plateau length is log((k+1)/k)/m, so ell_(mk) log(mk) tends to zero for fixed m. It is not Fabry sparse (support density 1/m). The finite-jet zero-free stress family of #84 still has arbitrarily long next-support lag; (6) is global, not a pointwise lag theorem.

## 4. Certification and residual

Finite Lean candidates formalize width cancellation in the two inequalities, explicit dispersion extraction, and the implication of strict scalar budgets; no formal proof of the strip conformal map, harmonicity, Poisson estimate, envelope decomposition, or entire-function limit is claimed. Local lean/lake unavailable (command -v returned no path). Exact rational regressions check anchor envelopes and hidden tail maxima with shrinking plateaus, weighted gap majorants, the linear mean budget and zero-free exponential maximum-term calibration. These are finite computations only. Dedicated exact-head warning-as-error and named transitive axiom whitelist required; report CI separately, not by inheritance.

Highest remaining gap: turn large index movement or the actual-support-weighted U_support in (3) into a mandatory count of repairs under the global zero upper-density assumption. Even infinitely many envelope vertices with divergent sum 1/log d_j do not force positive support density, as section 3 shows. A possible next attack is to apply the annular bound simultaneously to many overlapping strips centered on actual supported indices or to combine its weighted U_support with #83/#84's true-tail energy. Must establish the connecting implication rather than merely sum independent bounds. No full solution, certified analytic reduction, external search, GRH assumption, public submission, merge or solved-status change.
