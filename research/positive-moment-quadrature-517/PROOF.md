# Positive-moment quadrature: sufficient prediction recovery and two sharp regimes

**WRITTEN supporting theorem and obstruction; unrestricted Erdős 517 remains open.**

## 1. Pinned target and selected gap

Read canonical Svyable/formal-conjectures AGENTS.md on main (blob 0e9ed03d43828254182649b4f99e02c3832305dd) and exact FC 517 statement (blob 41f277cb76d31a525d257cbb79e27149207ec11a). Own PR inventory through #110 and full #110 proof at 828903ea5374945a38778c72a7358014d1ca1ad6 were read. Both #110 workflows succeeded: finite 49338499137 and ordinary Lean 49338498828. Neither certifies its analytic theorem. Own PR scan for quadrature, barycenter, equal mass and quantiles found no matching recovery construction. No outside research, GRH premise or claim of mathematical priority.

Apex: strictly increasing natural exponents n_k with n_k/k tending to infinity, all a_k nonzero and HasSum (a_k z^(n_k)) (f z) at every complex z imply that every complex fiber is infinite. Existing written equivalent target: exclude nonpolynomial F=P exp G with nonzero polynomial P, entire G, and zero upper density of the actual Taylor support. Subtract the finite-fiber value, remove the finite zero divisor, and integrate the logarithmic derivative of the zero-free quotient. Local normal convergence follows by bounding terms on a larger radius; the converse follows by enumerating the actual support. This cycle does not newly kernel-certify the reduction.

Backward gap ledger: (A) global sparsity contradicts finite fibers; (B) simultaneous small prediction deficit and small actual Taylor-tail loss at radii retaining a log-growth excess; (C) a sufficient prediction budget expressed by the positive root-moment witnesses of #110, rather than the operator odds or reciprocal sup norms of #109. Select (C). Build positive equal-mass quadrature with disk barycenters, so the first-order error cancels exactly. Sum its squared error over all predictor degrees. Compare with #110's necessary Toeplitz moment test. Adversarially separate the large-amplitude and large-frequency limits. Gap (B) is not claimed closed.

## 2. Definitions and exact positive measure

Let O=exp H with H(0)=0 holomorphic on a neighborhood of the closed disk of radius 1/x, where 0<x<1. Write H(w)=sum h_n w^n, D=w d/dw, and

    c_n=n h_n x^(-n), K=-2 min_theta Re D H(e^(i theta)/x) >=0.

Nonnegativity of K follows from the zero mean of the real derivative. For each integer j>K, put on [0,2 pi] the measure

    d mu_j(theta)=(j+2 Re D H(e^(i theta)/x)) dtheta/(2 pi).

It has mass j and a continuous density bounded below by (j-K)/(2 pi). Exact Fourier orthogonality gives integral exp(-in theta) d mu_j=c_n for n>=1. No independence or random approximation of Taylor coefficients is assumed.

Divide the interval into j consecutive closed arcs I_l with disjoint interiors and mass exactly one each. The cumulative mass is continuous strictly increasing, so the endpoints exist uniquely. If L_l is the arc length, then

    L_l<=2 pi/(j-K), sum_l L_l=2 pi,
    sum_l L_l²<=4 pi²/(j-K).

Define b_l=integral_(I_l) exp(-i theta) d mu_j, beta_l=x b_l. The triangle inequality gives |b_l|<=1 and |beta_l|<=x. These are legitimate reciprocal roots of a polynomial predictor of degree at most j.

## 3. Quadratic moment error from barycentric cancellation

For z,b in the closed unit disk and n>=2, integrate twice along the line segment to get

    |z^n-b^n-n b^(n-1)(z-b)| <= n(n-1)|z-b|²/2.

For n=1 the remainder is exactly zero. On each arc the linear term integrates to zero by the definition of b_l, and |exp(-i theta)-b_l|<=L_l by the triangle inequality and the chord bound. Summing yields

    |n h_n-sum_l beta_l^n|
      <= 2 pi² n(n-1) x^n/(j-K)  (n>=1).                 (1)

This is deterministic second-order moment transport. Using arbitrary samples of equal-mass arcs would in general lose the cancellation and would not give the same summable estimate.

Let p_j(w)=prod_(l=1)^j (1-beta_l w), with p_j(0)=1. As |beta_l|<=x, log p_j is analytic past the unit circle with constant zero. Therefore L=H+log p_j satisfies by (1), absolutely on the circle,

    ||L||_inf <= C_x/(j-K),
    C_x=2 pi² x²/(1-x)².

Here sum_(n>=1)(n-1)x^n=x²/(1-x)² follows by differentiating the geometric series. The constructed residual O p_j=exp L has constant coefficient one. Parseval gives

    e_j:=min_(deg p<=j,p(0)=1)||O p||_2²
      <=1+||exp L-1||_2²
      <=1+(exp(C_x/(j-K))-1)².                           (2)

The last inequality follows from the absolute exponential power series. This proves a sufficient prediction bound from the positive density of the logarithmic moments, not merely a necessary PSD condition.

## 4. Summable prediction deficit and finite-divisor scope

Write D_J for the Gram determinant of the first J shifted columns of O and D_0=1. Minimizing the first column against the remaining columns by block elimination proves D_(j+1)/D_j=e_j. The entire finite argument is independent of any infinite determinant theorem.

For the infinite deficit use the existing written #103/#104 identity log D_J -> Q=sum_(n>=1)n|h_n|², with full proof at 60a907f3a503e4b42578faca12305bf0b4965825, section 2. This identity follows there via the Hilbert-Schmidt reciprocal graph, trace-norm convergence and the trace-class commutator path. Its analytic-past-the-circle hypotheses hold; it is not a Lean-certified dependency. Alternatively all partial sum bounds below hold for log(D_M/D_J), M>=J, and pass to the increasing limit. In particular A_J=Q-log D_J=sum_(j>=J)log e_j.

Let d=J-K>0. By log(1+y)<=y, exp u-1<=u exp u, and integral comparison of a decreasing positive function,

    A_J <= exp(2 C_x/d) C_x² (1/d²+1/d).                 (3)

If d>=max(1,C_x), then A_J<=2 exp(2) C_x²/d. Thus to attain any given epsilon>0 it suffices that

    J >= K + max(1,C_x,2 exp(2) C_x²/epsilon).             (4)

This is uniform in the logarithmic coefficients at fixed x, apart from the explicit moment positivity threshold K.

For the actual finite-fiber F=P exp G, let m=deg P, roots alpha_i, rho=max |alpha_i| (zero for constant P), and r>rho. The normalized outer logarithm used in #106/#110 is

    H_r(w)=sum_(n>=1)(g_n r^n-conj(s_n)/(n r^n))w^n,
    s_n=sum alpha_i^n.

It is analytic past radius 1/x whenever x>rho/r. Its exponential has the same circle modulus as the original geometrically normalized F, so its prediction deficit is precisely the one for the actual shifted Taylor columns. Put R=r/x. At |w|=1/x with z=rw, the reflected-root derivative correction to zG'(z) has modulus <=m rho/(rx-rho), by summing geometric series. Also zF'/F=zG'+m+sum alpha_i/(z-alpha_i). Thus an explicit upper bound for K is

    K <= 2m-2 min_(|z|=R) Re(zF'/F)
          +2m rho/(R-rho)+2m rho/(rx-rho).                (5)

It is nonnegative, as the unweighted mean of Re(zF'/F) is m at exterior circles. The full estimate does not assume outer or zero-free factor support equals actual F support. The low h_n are the exact stabilized logarithmic Taylor-section root moments corrected for the finite divisor as in #110; high-frequency estimates here use the actual analytic derivative on a larger circle, not a finite jet.

At the cofinal actual-tail extraction radii of #108, (4) would supply the remaining small prediction deficit if J also exceeds the right-hand side of (4) for some x>rho/r. To yield a contradiction, one still needs compatible gap and log-growth bounds in #106/#108. Zero upper density has not been shown to give such an x,J. Formula (4) eliminates the conditional Schur spectral norm from one sufficient budget, not the global extraction problem.

## 5. Sharp large-amplitude recovery threshold

Fix H nonconstant, H(0)=0 and analytic past the unit disk. For t>0 let A_J(t) be the prediction deficit of exp(t H) and define J_epsilon(t)=min{J>=0:A_J(t)<=epsilon}, for fixed epsilon>0. This minimum exists by the determinant limit. Put K_1=-2 min Re D H on the unit circle.

Claim:

    lim_(t->infinity) J_epsilon(t)/t = K_1.                (6)

Upper bound: choose any fixed x<1 sufficiently near one with H analytic past 1/x. For exp(tH), its K is t K_x where K_x is the K of section 2 for H. C_x is unchanged. Choose J=ceil(t K_x+constant), with constant as in (4), so limsup J_epsilon(t)/t<=K_x. By continuity K_x->K_1 as x->1.

Lower bound: reuse the explicit #110 positive Toeplitz witness (full written derivation at 828903ea5374945a38778c72a7358014d1ca1ad6). For v=(1,e^(i theta),...,e^((d-1)i theta))/sqrt d, its moment pressure on tH is

    kappa=t[-2 Re sum_(n=1)^(d-1)(1-n/d)n h_n exp(in theta)].

For completeness, each reciprocal root of the optimal polynomial lies in the closed disk by reflecting an exterior reciprocal root, which would strictly decrease the norm. The disk root power sums have positive Toeplitz matrices by the geometric-series positive density. The residual logarithmic coefficient error is <=4n sqrt(e_j-1): on inward circles its real part has mean zero, and its positive part has integral at most sqrt(e_j-1) by log^+|z|<=|z-1|. Testing with v gives e_j>=1+((kappa-j)_+/B)^2 with B=8 sum_(n=1)^(d-1)n(1-n/d), fixed for d. Summing over j>=J, if A_J<=epsilon, then kappa<=J+max(4 epsilon,(16 B² epsilon)^(1/3)) (sum at least (kappa-J)/2 terms of size at least log(1+(kappa-J)^2/(4B²)), then log(1+y)>=y/(1+y)). For fixed d, divide by t and let t->infinity. Choose theta minimizing Re D H and then let d->infinity. Absolute convergence of the derivative series gives liminf J_epsilon(t)/t>=K_1. If H=0 the claim is trivial. This proves (6), including the entire zero-free case, with no outside theorem.

In particular for fixed positive integer p, exp(t w^p) requires cutoff asymptotic to 2pt as t->infinity. Its Taylor energy is strongly relatively concentrated: consecutive weights on degrees pk have ratio t²/(k+1)²; outside any fixed relative interval about k=t the tails are exponentially suppressed compared to the modal weight by geometric comparison over half that interval. Arbitrarily large blank windows p-1 occur by taking p large, but (6) fixes the shape before taking the amplitude limit.

## 6. Frequency obstruction: sharp extra recovery factor

The large-amplitude limit is NOT uniform over high-frequency logarithms. Fix A>0, let E(w)=exp(Aw), E_p(w)=E(w^p), and let A_J^{(p)} denote the prediction deficit for E_p. Residue classes modulo p are orthogonal in circle L²; the constant constraint on a predictor belongs to residue zero. Decomposing each polynomial by residue and setting the other residues to zero proves exactly

    e_j(E_p)=e_floor(j/p)(E).
    A_(pq+s)^{(p)}=p A_q^{(1)}-s log e_q(E),
    0<=s<p.

Thus for bounded J/p, the deficit grows linearly in p: each e_q(E)>1 since an exact polynomial reciprocal of exp(Aw) is impossible (its inverse has all positive-degree coefficients nonzero). In fact one can obtain the asymptotically exact recovery cutoff at fixed epsilon>0:

    J_epsilon^{(p)} ~ p log p / (2 log log p).             (7)

To prove it, let V=exp(-Aw), b_n=A^(2n)/(n!)². If q(w) is any polynomial predictor of degree <=k and q(0)=1, let u=E q-1; then V u=q-V. The Taylor tail beyond k is the negative of the tail of V. Since ||V||_inf<=exp A,

    ||u||² >= exp(-2A) sum_(n>k) b_n.

Conversely use the Taylor section of V through k and ||E||_inf<=exp A, proving the upper bound exp(2A) sum_(n>k)b_n. These bound e_k-1 by Parseval. For k sufficiently large, ratios of successive b_n in the tail are <=1/4. Consequently

    (exp(-2A)/2) b_(q+1) <= A_q^{(1)}
         <= (16/9) exp(2A) b_(q+1)

for all sufficiently large q (lower via log(1+y)>=y/2 for 0<=y<=1, upper via log(1+y)<=y and sum_(n>q)(n-q)b_n). Comparing the sum log(n!) with its two neighboring integrals gives log(n!)=n log n-n+O(log(n+1)), so -log A_q^{(1)}=2q log q+O_A(q+log(q+1)). For any fixed 0<delta<1, integer q near (1+/-delta) log p/(2 log log p) has p A_q^{(1)} tending respectively to zero or infinity. Using A_(pq)^{(p)}=p A_q^{(1)} and monotonicity of A_J proves (7).

For this model K_1=2Ap, but J_epsilon^{(p)}/K_1 tends to infinity. Hence a universal sufficient budget J=O(K_1+1), even with arbitrary constant depending on A and epsilon, is false. The model has positive support density 1/p and long exact blank windows; it is not a Fabry counterexample. The distinction between (6) and (7) makes the radial enlargement and frequency-sensitive slack in (4) essential. The existing #105 single-function construction with arbitrarily prescribed finite sparse horizons is not asserted to have the exact residue decomposition here; that requires actual globally periodic support.

## 7. Verification and next target

Finite exact regression tests exercise the complex barycentric moment inequality using rational disk samples and rational weights, including exact first-moment cancellation, and the residue block Gram factorization using integer coefficients. These do not certify continuous quadrature, analytic determinant limits or the asymptotic estimates. No new Lean declaration, no new axiom audit and no independent kernel replay for this analytic theorem. The workflow is dedicated exact-head arithmetic replay using the prior pinned checkout. No external research, GRH premise, submission, merge, priority claim or third-party contact.

Residual: control the negative logarithmic derivative on an outward circle and the frequency-dependent slack in (4) at actual support-gap recovery radii while keeping enough log-growth excess for the #106/#108 inequality. Equations (6)-(7) rule out treating the necessary boundary moment threshold as uniformly sufficient. Unrestricted #517 remains open.
