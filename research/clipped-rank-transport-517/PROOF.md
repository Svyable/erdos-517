# Geometry-aware clipped Jensen transport (Erdős 517)

2026-12-12. WRITTEN supporting theorem; exact rational regression, scalar Lean candidates. Not an unconditional resolution of #517 or a priority claim.

## Scan, specification and ranked gap ledger

Canonical Svyable/formal-conjectures main AGENTS.md blob 0e9ed03d43828254182649b4f99e02c3832305dd and exact unrestricted FormalConjectures/ErdosProblems/517.lean blob 41f277cb76d31a525d257cbb79e27149207ec11a were read before proof work. Own main base 5cf834053745f20239324e5d5ca9f10b33d66ce3, Lean v4.35.0-rc2. Exact target: for strictly increasing natural exponents n_k with n_k/k -> infinity, every a_k nonzero, and the series summing at every complex z, every complex fiber is infinite. Own Challenge.lean currently states restricted variants; it is not the unrestricted proof.

Backward skeleton: subtract a hypothetical exceptional value; factor the finitely many zeros with multiplicity; remove any initial monomial, divide by the remaining constant, and take the entire logarithm of the zero-free quotient by integrating its entire logarithmic derivative. This gives a normalized nonpolynomial F=P exp G with P(0)=1, G(0)=0. These changes preserve zero upper density of Taylor support. For increasing support, density zero is equivalent to n_k/k -> infinity: between consecutive supported degrees the count is constant, and at a supported degree the ratio is exactly the count divided by that degree. Conversely, any such normalized nonpolynomial F of zero upper support density would falsify the unrestricted statement at value zero. This last exclusion remains open.

Reviewed own PR inventory through #52, including #4 rank truncation, #5 Mahler elimination, #9 tail obstruction, #10 Borel residue classification, #43 adaptive radial transport, #44 filtered blank windows, #47 spectral repair budget and #52 normalized transport. #52's two exact-head workflows at 93c21fcb5ecc0a951020e7749b7fb80e4792f5f0 succeeded. Earlier #4 uses a binomial rank bound and a uniform minimum-modulus estimate; #52 retains low jets via one-sided elimination but its transport loss depends on a moving minimum modulus. Here optimize over both endpoints of the actual support and avoid any minimum modulus by phase-averaging a constant perturbation. A deterministic stop-loss second moment then controls the clipping defect; it includes the exact finite-zero correction and the full Taylor-tail energy. No Borel theorem, independence premise, GRH transfer theorem, or external mathematical claim is invoked as a shortcut. The scan was confined to our repositories.

Selected gap: derive an inequality coupling the actual support geometry, the entire tail, and the log modulus variance on the *same* circle. The remaining high-leverage gap is to force its violation at moving cutoffs for a single fixed Fabry finite-fiber candidate. No inference from isolated finite jets, qualitative residue occupancy, or lower density.

## 1. Exact two-ended support capacity

Let Q be a nonzero complex polynomial with support s_0<...<s_K, and target rank k. Let M(Q) be its multiplicative Mahler measure on the unit circle. For each interval of ranks [l,u] containing k define C(l,u;k) by

    C(l,u;k)=1                                       if k=l or k=u,
    C(l,u;k)=min( (a+b)/a * C(l+1,u;k),
                  (a+b)/b * C(l,u-1;k) )              otherwise,
    a=s_k-s_l, b=s_u-s_k.

Write C_k=C(0,K;k). This finite rational capacity is defined solely from the exact exponent geometry. The endpoint convention includes K=0.

The existing checked derivative inequality Erdos517Sharp.mahlerMeasure_derivative_le_sharp (own main blob 25f220e7e3ce00dabbc07c5cfffbc4fc98d8b0d3) and reversal contraction in Erdos517/Biernacki.lean (blob 77b20e0403fd136bd09f1c940e52aff3302bd6db) supply the following operations. Divide Q by its lowest monomial, which preserves M. At span d=s_u-s_l, differentiate and divide by d, removing the lowest supported term; the tagged coefficient is multiplied by (s_k-s_l)/d. Alternatively reverse, differentiate and divide by d, then reverse again, removing the highest term; the tagged coefficient is multiplied by (s_u-s_k)/d. Reversal preserves M by its root formula. Monomial shifts after either operation do not affect M or exponent differences. Each operation contracts M; every retained coefficient survives. At an endpoint the opposite elimination has factor one on the tag, so all other terms can be removed at no loss. Induction on the support count now gives

    |[z^(s_k)] Q| <= C_k M(Q).                         (1)

The capacity is the optimal product of reciprocal surviving fractions among all such endpoint-elimination paths; this follows by splitting at the first step. Its reflection and affine-exponent invariance follow directly from the recursion. In particular it is no larger than the old one-sided product (take all upper eliminations first). For a,b>0 and c,d>=0,

    min((a+b)c/a,(a+b)d/b) <= c+d:

if both terms were greater than c+d, multiplication by their positive denominators and addition would give (a+b)(c+d)>(a+b)(c+d). Consequently induction with Pascal's identity gives

    1 <= C_k <= binom(K,k).                             (2)

For arithmetic-progression supports equality holds in the upper bound at every rank, by substitution in the recursion. The polynomial (1+z^d)^K has measure one (all roots on the unit circle) and coefficients binom(K,k). Thus the rank-only constant cannot be improved. No assertion that capacity is the optimum over all complex coefficient configurations for each nonuniform support. For support {0,1,n}, n>=2, the capacity for the middle coefficient is n/(n-1), not 2. Actual gaps can materially reduce the cost.

## 2. Phase clipping removes the moving minimum modulus

For normalized entire F with a_0=1, let T_N be its exact Taylor section, with actual support 0=s_0<...<s_K. Fix a positive supported tag s_k (k>=1), radius r>0 and floor epsilon>0. Use (1) on

    T_N(r z)+epsilon exp(i phi).

For every phase except possibly one, the constant term remains nonzero and the support, capacities and tagged coefficient are unchanged. Therefore

    log(|a_(s_k)| r^(s_k)/C_k)
      <= mean_theta log |T_N(r exp(i theta))+epsilon exp(i phi)|.

Average in phi. For any complex w the phase mean of log|w+epsilon exp(i phi)| is log max(|w|,epsilon). Indeed, factor out the larger modulus and integrate the convergent log series for ratio <1; at equality the same mean follows from L2 convergence of the square-summable Fourier series (or the elementary integral of log|1-e^(i phi)|). All log singularities are integrable: the positive part is uniformly bounded on the compact torus, and the phase identity bounds the integral of the negative part uniformly by that positive bound minus log epsilon. Tonelli then justifies the exchange. The single exceptional phase has measure zero. We obtain

    log(|a_(s_k)| r^(s_k)/C_k)
      <= mean_theta log max(|T_N(r exp(i theta))|,epsilon).     (3)

This is a lower bound on *clipped* Jensen depth. No minimum modulus of T_N or F occurs. If T_N has only its constant term the positive-tag assertion is vacuous.

Let r exceed all roots of P for F=P exp G. Define circular means with normalized Lebesgue measure:

    J=mean log|F(r exp(i theta))|,
    X=log|F(r exp(i theta))|-J,
    V=mean X^2,
    tau=exp(-J) * (mean |F-T_N|^2)^(1/2),
    A=max_(1<=k<=K) log(|a_(s_k)| r^(s_k)/(C_k exp J)).

Here V is finite and X has mean zero. Choose epsilon=exp(J-L) with L>=0. The triangle inequality gives

    max(|T_N|,epsilon) <= max(|F|,epsilon)+|F-T_N|
                       <= max(|F|,epsilon)*(1+|F-T_N|/epsilon).

Average logs and use concavity of log and Cauchy-Schwarz for the tail. By (3),

    A <= mean (-L-X)_+ + log(1+tau exp L).

Since mean X=0, the exact identity for the first term is

    mean (-L-X)_+ = (mean |X+L|-L)/2
                  <= (sqrt(V+L^2)-L)/2.

The final step is Cauchy-Schwarz, not independence or a concentration hypothesis. Thus for *every* cutoff and every L>=0,

    A <= (sqrt(V+L^2)-L)/2 + log(1+tau exp L).           (4)

This bound simultaneously controls all positive tags at the same radius and includes arbitrarily concentrated coefficients. It uses the actual optimized capacity rather than a bound purely in terms of degree.

## 3. Exact Fourier quantities and a quantitative violation criterion

Write P=prod_(i=1)^D (1-z/alpha_i) with repeated nonzero roots, G=sum_(j>=1) g_j z^j. For r>max_i |alpha_i| (any r>0 if D=0), elementary factorization and the convergent log series give

    J=sum_i log(r/|alpha_i|),
    X(theta)=Re sum_(j>=1) (g_j r^j - sum_i conj(alpha_i)^j/(j r^j)) exp(i j theta).
    V=(1/2) sum_(j>=1) |g_j r^j - sum_i conj(alpha_i)^j/(j r^j)|^2,
    tau^2=exp(-2J) sum_(j>N) |a_j|^2 r^(2j).          (5)

The root correction is exact, not a matching of approximate roots. Orthogonality of characters gives these identities for finite sums; local uniform convergence of the Taylor series and of the root log expansions gives the L2 limits. The mean J has no G contribution because G(0)=0. In particular the Fourier squares cannot be replaced by a low-frequency prefix without bounding the remainder.

If 0<tau<=1, set B=log(1/tau) and L=B. Writing x=max(0,A-log 2), equation (4) yields the exact inequality

    V >= 4 x (B+x).                                   (6)

Indeed when x>0, 2x+B<=sqrt(V+B^2); both sides are nonnegative, so square and simplify. For x=0 it is tautological. Equivalently, if A>log 2,

    tau >= exp(A-log 2 - V/[4(A-log 2)])                (7)

whenever tau<=1. This is a lower bound on the full normalized tail, not on any individual coefficient, and is only asserted in the indicated domain. More generally, (4) implies the same inversion with x=A-log(1+tau exp L)>0 and B replaced by L, without tau<=1. If tau=0, the polynomial case satisfies A<=0 directly by (1) and the root formula (or take L->infinity in (4)). For a transcendental entire F, tau>0 for every finite cutoff.

A candidate violation (6) certifies that the simultaneous finite-zero assumptions, exact Fourier energy and tail bounds cannot all hold. This is a concrete necessary condition for the unrestricted counterexample, stronger than asking for an unspecified moving minimum modulus. It does not claim that the normalized tail, tag deficit, or variance can independently be forced into favorable regimes from Fabry gaps.

## 4. Adversarial tests and sharpness

The rank-only cost is sharp by the arithmetic-progression polynomial above. For a probability space, the stop-loss step itself is sharp: for V>0 and L>=0 let s=sqrt(V+L^2); take X=s-L on a set of measure (s+L)/(2s), and X=-s-L on its complement. Then mean X=0, mean X^2=V, |X+L|=s everywhere, and mean(-L-X)_+=(s-L)/2. This is the exact equality configuration for the Cauchy bound.

Even zero-free entire functions with prescribed finite sparse jets can approach this stop-loss equality, up to scaling. Choose T=1+z+z^n for n>=2, and M>=n arbitrarily large; choose H_0=[log T]_<=M by the convergent logarithmic germ at zero. The exponential of H_0 agrees with T through M, including the exact blank degrees n+1,...,M. For any q>M and any analytic polynomial H with zero constant, exp(H_0(z)+c H(z^q)) has the same locked Taylor jet, first coefficient 1 and no zeros.

To approximate the equality configuration, realize the two-level X as a mean-zero step function on the circle. Convolve with the normalized kernel K_m(theta)=|sum_(j=0)^(m-1) exp(i j theta)|^2/m. The integral of K_m is one by orthogonality; outside any fixed neighborhood of zero its mass tends to zero by the geometric sum bound. Translation of the step function is continuous in L2 since the symmetric difference of the shifted intervals has measure tending to zero. The triangle inequality for the convolution therefore proves L2 convergence of the real mean-zero trigonometric polynomials X_m=K_m*X to X. Each X_m is the real part of an analytic polynomial H_m on the unit circle, with zero constant (double its positive Fourier coefficients). Composing with z^q preserves the distribution of the circle profile. On the unit circle the log modulus of exp(H_0+c H_m(z^q)), divided by positive c, differs from X_m(q theta) in L2 by ||Re H_0||_2/c. Let m and then c tend to infinity; the variance divided by c^2 tends to V and the stop loss at floor threshold cL divided by c tends to (s-L)/2, since the positive-part map is 1-Lipschitz. This proves asymptotic sharpness of the stop-loss step in the analytic class with *arbitrarily long locked sparse jets*, not sharpness of the entire joint inequality (4).

Also, even for one fixed M, adding b z^(M+1) to H_0 leaves that exact jet unchanged while V(1) can be arbitrarily large by (5). Thus no upper bound on the variance can be inferred from the finite sparse prefix alone. These are families of genuine zero-free entire functions, not a fixed-F Fabry counterexample. The earlier #50–52 single-function dense-repair constructions remain relevant adversaries for any global density argument. No implication from sparse cutoffs to upper density zero is claimed.

## 5. Verification and residual target

Exact BigInt rational checker check.js: 1024 support masks, 6144 rank capacities (each compared with an independent exhaustive path search, reflection and affine scaling), 720 progression equality checks, 98 nonuniform three-term checks, 5625 centered four-point stop-loss checks, 325 rational two-level equality configurations and 243 locked-jet recurrence checks. The exact checker function was executed before committing its source; Node replay and scalar Lean warning-as-error/axiom audit are configured separately. Local Lean and Lake are absent. No check of the analytic integration or infinite passage by the Lean kernel is claimed. Pinned base and the own checked contraction are reused; new endpoint recursion, phase integration, Fourier clipping and analytic adversaries are written proofs. No new axioms or external results are used. No third-party contact, public submission or change to the source conjecture.

Next gap: for a single hypothetical transcendental F=P exp G of zero upper Taylor-support density, find a cutoff N and r outside the finite zeros with tau<=1 and A>log 2 for which the true log-energy V is smaller than 4(A-log 2)(log(1/tau)+A-log 2), or establish a different transport forcing positive upper density. A proof of the displayed strict violation would contradict (6) and settle the exact target; we have not shown it occurs. The adversary shows why treating log-energy as a uniform finite-jet functional is invalid. In the general case the high-frequency energy of G and the actual tail of F can be coupled in ways not controlled by support counts alone. The required joint all-scale control, not a separate rank bound or a variance estimate, is the remaining bottleneck.
