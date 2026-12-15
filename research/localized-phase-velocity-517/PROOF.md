# Localized phase-velocity transport at moving cutoffs

**WRITTEN supporting theorem; unrestricted Erdős 517 remains open.**

## Specification and gap ledger

Read canonical Svyable/formal-conjectures AGENTS.md on main (blob 19f84f57875843da5acdab4b03d264e073ba605c), exact FC 517 on main (blob 41f277cb76d31a525d257cbb79e27149207ec11a), own Challenge.lean (a8f5f31c4ca8ac8cf3e0569374ecec127e31af83), README and NOTES. Main base a2bccde5e47c13dd6e01292c54613df8a19fee38. Scanned own latest PRs through #118; searched own PRs for phase derivative, angular derivative transport, windowed Fourier, semiclassical and stop-loss. Read #101 and #118 in full. Both #118 workflows succeeded at 35435d7475cb7396697cadfded19009afa3cdb95 (runs 49434730811, 49434730922). This is not kernel certification of the written analytic identities. No external search.

Apex: strictly increasing n_k with n_k/k tending to infinity, nonzero a_k, and a series summing to f(z) at every complex z imply every complex fiber of f is infinite. The written equivalent rigidity target excludes a nonpolynomial entire F=P exp G with nonzero polynomial P, entire G and zero upper Taylor-support density. Normal convergence follows from convergence at a larger positive radius; subtracting a value changes at most the constant coefficient; a finite fiber gives a finite polynomial divisor, whose quotient has an entire logarithm by integration of its logarithmic derivative. Conversely enumerate the infinite support of a counterexample to rigidity. No new formal certification of this equivalence.

Backward skeleton: rigidity <- contradictory common-radius recovery/overlap costs <- #118 linear phase stop-loss transport plus global extraction. Selected missing quantitative bridge: replace the difficult Fourier phase tails by explicit angular logarithmic-derivative tails, at moving cutoffs, with a dimension-independent error that depends on angular curvature rather than the full derivative supremum. This is more directly computable from stabilized logarithmic jets. The high-amplitude and high-frequency regimes must remain distinct. No uniform residue return or independence hypothesis.

## 1. Positive joint phase-space law

Use normalized Haar measure dtheta/(2 pi). Let phi be a real C^2 periodic function, U=exp(i phi), u_n its Fourier coefficients (n in Z), and v=phi'. Put K=||v'||_2. Parseval gives sum |u_n|^2=1 and sum n^2 |u_n|^2=||v||_2^2. Also sum n|u_n|^2=int v=0. These sums converge absolutely by Cauchy-Schwarz. The result below also works for a differentiable circle phase with nonzero winding and periodic C^1 velocity, without the zero-mean specialization.

Let g be a real even C^1 periodic window, ||g||_2=1, and b_j its Fourier coefficients. For x on the circle put g_x(theta)=g(theta-x) and
    p(n,x)=|Fourier_n(g_x U)|^2.
This is a positive joint law on integer n and angular x. For every x, sum_n p(n,x)=1. By orthogonality in x,
    int p(n,x) dx = sum_j |b_j|^2 |u_(n-j)|^2.                 (1)
Indeed the coefficient equals sum_j b_j exp(-ijx) u_(n-j); first prove for finite Fourier windows, which are all we need. Thus the frequency marginal is the convolution of two positive probability laws. No assumption about independence of the actual phase or coefficient data is made. A product coupling of these two marginal distributions can be used solely to compare the convolution with the original frequency law.

Write D=||g'||_2 and sigma^2=int_{-pi}^pi s^2 |g(s)|^2 ds/(2pi). Since g_x is real, the derivative cross term vanishes pointwise:
    sum_n (n-v(x))^2 p(n,x)
      = int [|g'_x(theta)|^2+
             |g_x(theta)|^2 |v(theta)-v(x)|^2] dtheta/(2pi).
This follows by applying -i d/dtheta-v(x) to g_x U and using Parseval. Integrate over x, change variables theta=x+s, and use
    ||v(.+s)-v(.)||_2 <= |s| K
by the fundamental theorem of calculus and Cauchy-Schwarz on the interval of length |s|. Hence
    int sum_n (n-v(x))^2 p(n,x) dx <= D^2+sigma^2 K^2.        (2)
This is an exact marginal completion through a second moment, not a hypothesis of independence. All integrations of squared quantities are nonnegative and Parseval applies to C^1 functions; the first moments are finite by Cauchy-Schwarz.

## 2. Uniform stop-loss theorem

For every real 1-Lipschitz function f, let I_f=int f(v(x)) dx and S_f=sum_n f(n)|u_n|^2, with Haar normalization. All expectations exist by the second-moment bounds. Equation (2) gives
    |E_p f(n)-I_f| <= R=sqrt(D^2+sigma^2 K^2).
Equation (1) gives |E_p f(n)-S_f|<=sum |j||b_j|^2<=D using a product coupling of the two discrete marginal laws. Consequently
    |S_f-I_f| <= D+R.                                      (3)
If f is convex as well, evenness of g gives sum j|b_j|^2=0, so conditional Jensen for the convolution gives S_f<=E_p f(n). Therefore
    I_f-D-R <= S_f <= I_f+R.                              (4)
This holds uniformly for every threshold f(y)=(y-k)_+ or (-y-k)_+, including k depending on the radius and on the particular phase. No finite-frequency cutoff or limiting interchange uniform in radius is assumed.

Take g proportional to cos^(2m)(theta/2), integer m>=1. Its unnormalized Fourier coefficients are 2^(-2m) binomial(2m,m+j) for |j|<=m. Direct integration by parts of cos^a on [-pi/2,pi/2] gives I_a=(a-1)I_(a-2)/a. From g'=-m tan(theta/2)g we obtain
    D^2=m^2/(4m-1),
    int sin^2(theta/2)|g(theta)|^2 dtheta/(2pi)=1/(4m+2).
The derivative identity extends at the endpoints by continuity. The elementary concavity inequality |theta|<=pi |sin(theta/2)| for |theta|<=pi implies sigma^2<=pi^2/(4m+2). Thus the explicit bound, for every m>=1, is
    eps_m = sqrt(m^2/(4m-1)) +
            sqrt(m^2/(4m-1)+pi^2 K^2/(4m+2)).                (5)
For K>=1, choose m=ceil(K). Since m<=2K and m^2/(4m-1)<=m/3, (5) is less than 3 sqrt(K) (use pi^2<10). For the constant window g=1, the exact averaged variation is 2||v-int v||_2^2 <= 2K^2 by Parseval on the derivative. Here D=0, so (3) also gives sqrt(2) K. For 0<=K<=1 this is at most 3 sqrt(K). We have proved the universal bound
    |S_f-I_f| <= eps(K)=min(sqrt(2) K, 3 sqrt(K)).            (6)
At K=0, velocity is constant, the phase has a single Fourier mode, and the error is zero. This proves a uniform stop-loss comparison and, more generally, a Lipschitz-test comparison of the entire spectral law to the angular velocity law.

## 3. Bridge to actual shifted Taylor columns

For an exterior radius of F=P exp G use #118's outer normalization O=exp H, H(0)=0, with
    h_n=g_n r^n-conj(sum alpha^n)/(n r^n)
where alpha are the roots of P with multiplicity and g_n the coefficients of G. Actual/outer boundary factors differ by a scalar and a unimodular multiplier commuting with shifts, hence preserve actual column overlaps. Take phi=2 Im H, v=2 Re(w H'), K=||v'||_2. In particular
    K^2=2 sum_(n>=1) n^4 |h_n|^2.
This identity follows by orthogonality and converges on each exterior circle. For controlled truncation choose a disk slightly larger than the unit circle on which H is analytic and apply the geometric Cauchy bound to the n^4-weighted tail; the cutoff may not be chosen from finite jets alone.

Define E=E_- of #118, L_J=sum_(n>J)(n-J)|u_(-n)|^2 and T_k=sum_(n>k)(n-k)|u_n|^2. Let
    V=int |v|/2,  V_k^+=int(v-k)_+, V_J^-=int(-v-J)_+.
Zero winding and (6), applied also to |y|/2, give
    |E-V| <= eps(K)/2,
    |T_k-V_k^+| <= eps(K),
    |L_J-V_J^-| <= eps(K).                                  (7)
These are uniform in all k and J. Applying the *written* #118 bound 0<=T_(p-J)-C_(J,p)<=2L_J yields
    V_(p-J)^+ - eps(K)-2L_J <= C_(J,p) <= V_(p-J)^++eps(K).
By the *written* #117 determinant identity L_J<=A_J, necessarily
    A_J >= max(0,V_J^- - eps(K)).                            (8)
The new standalone theorem (1)-(7) does not depend on either earlier identity. The overlap and prediction conclusions explicitly use those written dependencies, not inherited formal status.

This yields a concrete obstruction test for the desired global extraction: if K=o(E^2) along selected radii with E>0, then eps(K)=o(E) and E~V. A small relative prediction deficit requires V_J^-=o(V); low negative velocity tail is now a necessary condition on the same adaptive cutoff. Also for J>=1 the overlap must obey C_(J,J)=E-o(E) whenever A_J=o(E), by #118. These do not prove that globally sparse Taylor support supplies a contradictory overlap. The missing estimate is still simultaneous, not a choice of radius after fixing J.

## 4. Sharp amplitude threshold for reflected Hankel recovery

Fix a nonconstant analytic H on a neighborhood of the closed disk and scale it by t>0. Let v_0=2 Re DH, K_0=||v_0'||_2, V_0=int |v_0|/2>0. Uniformly in J>=0,
    E(t)=t V_0+O(sqrt(t K_0)),
    L_J(t)=t int(-v_0-J/t)_+ + O(sqrt(t K_0)).
It follows directly that L_(J(t))(t)/E(t) tends to zero if and only if
    liminf_(t->infty) J(t)/t >= max(-v_0).
For necessity, if J/t is at least a fixed positive amount below the maximum infinitely often, continuity gives a fixed positive integral lower bound. Sufficiency follows from the 1-Lipschitz threshold dependence, even if J/t has no finite upper bound. This is a sharp threshold for *relative Hankel trace*, not for the stronger determinant deficit A_J. For J/t tending to j>=0, its complete limiting relative tail is int(-v_0-j)_+/V_0. In particular for H=A w^p with fixed A,p, the threshold is 2Ap. No assertion of optimality for general varying H.

## 5. Adversarial high-frequency obstruction

Fix 0<A<=1/8 and F_p(z)=exp(A z^p), p a positive integer. These are genuine zero-free entire functions with blank windows of length p-1 and positive upper density 1/p. At r=1, v=2Ap cos(p theta), V=2Ap/pi, K=sqrt(2) A p^2. The reflected phase U has Fourier support on pZ exactly (at least containment follows from its period); the derivative law is supported on [-p/4,p/4]. The 1-Lipschitz test f(y)=dist(y,pZ) is zero on the Fourier support, whereas int f(v)=int|v|=4Ap/pi. Thus any general Lipschitz comparison error is at least 4Ap/pi, despite the derivative scale tending to infinity. The error in (6) has the correct order in p for fixed A; one cannot replace the curvature condition by velocity magnitude alone.

There is a direct stop-loss obstruction too. Since int v=0 and sum |u_n|^2=1,
    2E = sum |n||u_n|^2
       <= ||U'||_2 sqrt(1-|u_0|^2)
       <= ||v||_2 ||U-1||_2
       <= ||v||_2 ||phi||_2 = 2 A^2 p,
using |exp(ix)-1|<=|x|. Hence V-E>=p(2A/pi-A^2)>0. Neither the normalized spectral law nor the stop-loss can be approximated with o(p) error in this regime. At larger radii the same family concentrates Taylor energy near k=A r^p by its exact factorial coefficient ratio; the fixed-frequency large-amplitude theorem applies there, so the two tests are compatible. None is a Fabry counterexample.

## 6. Evidence and residual target

The independent exact arithmetic checker verifies the window norm/derivative/sine moments by binomial convolution, the finite two-variable Fourier marginal identity, centered variance on monomial phases, and convex stop-loss smoothing with explicit discrete weights. It checks algebraic ingredients and controls, not the infinite analytic theorem. Reproduce: node research/localized-phase-velocity-517/check.js. No Lean declarations changed; no kernel proof or new transitive axiom audit claimed.

Next decisive target: extract compatible radii and adaptive cutoffs using global zero upper Taylor-support density, controlling actual shifted-column overlaps and negative derivative tail on the *same* radius. The curvature bridge is useful only when its error is small relative to reflected pressure; the fixed-amplitude high-frequency model rigorously prevents assuming that condition from growing frequencies or long blank windows. No outside research, GRH premises, priority claim, external submission, merge or solved-status change.
