# Full-log stop-loss transport without a fourth-moment assumption

**WRITTEN supporting theorem and obstruction. Unrestricted Erdős 517 remains open.**

## 1. Spec and backward gap ledger

Canonical Svyable/formal-conjectures AGENTS.md on main was read before research, blob 19f84f57875843da5acdab4b03d264e073ba605c. Exact FC statement FormalConjectures/ErdosProblems/517.lean, blob 41f277cb76d31a525d257cbb79e27149207ec11a; own main 63694ece9ec11d2afb2df712e711b5bdfb64c859 and Erdos517/Defs.lean blob 63197edf79ccb63958dc8e5515a92b76c4de302f. Own root AGENTS.md returned 404. Read own README, recent PR inventory through #122, targeted own searches for Mahler, derivative, entropy, kurtosis, Borel, residue and power-sum routes, and the complete #122 proof at 906db98958850602a025c2bfb8918089612ef042 (both exact-head workflows completed successfully, 49464956639 and 49464956769; neither certifies the written analytic argument). No outside search or literature input. Isolated branch from pinned main.

Exact target: for StrictMono n with n_k/k tending to infinity, all a_k nonzero, and HasSum (a_k z^(n_k)) (f z) for every complex z, every complex fiber of f is infinite. The written equivalent rigidity statement excludes a nonpolynomial entire F=P exp G, P a nonzero polynomial and G entire, with actual Taylor support of zero upper density. Indeed the given series is normally convergent locally by bounding its terms at a larger radius and using n_k>=k; subtracting a value changes at most one support index. Remove any finite zero divisor with multiplicity and integrate the entire logarithmic derivative of the remaining zero-free quotient, exponentiating and choosing the integration constant to recover the quotient. Conversely enumerate the infinite zero-density support of any hypothetical nonpolynomial finite-fiber F: its kth index divided by k tends to infinity. This translation is written, not newly kernel-certified.

Backward ledger, ranked:
1. Exclude the entire F above or construct an actual globally sparse counterexample.
2. Derive a cofinal joint bound on actual Fourier collisions and true tails; #122 additionally needs simultaneous bounded logarithmic kurtosis. A fourth-moment assumption is particularly suspect when logarithmic energy concentrates.
3. Selected target: remove the fourth-moment dependence by an exact spectral stop-loss inequality and transport clipped positive excursions using only first-moment collisions and actual weighted tail norms.
4. Remaining: derive the joint transport conditions in Section 5 from global upper-density zero, or obtain a density contradiction in their complementary regime. No replacement of upper density by lower density or assumption of a quantitative residue return.

## 2. Full-log cancellation (rederived)

Let r>rho=max modulus of the roots alpha_i of P (rho=0 for a constant P), m=deg P, c the leading coefficient. On the unit circle with probability Haar measure, normalize f(w)=F(rw)/(c r^m exp G(0)). Its modulus equals that of O=exp H, where

    H(w)=sum_(n>=1) h_n w^n,
    h_n=g_n r^n-conjugate(sum_i alpha_i^n)/(n r^n),
    G(z)=sum_(n>=0) g_n z^n.

Use |w-alpha/r|=|1-conjugate(alpha)w/r| on the circle and the convergent logarithm series. Put X=-2 Re H. Then int X=0 and exp X=|f|^(-2). All circle symbols are bounded at each fixed exterior radius. The actual Taylor rows of f, not the rows of O, are retained throughout.

For J>=1 let Psi be the column map f,w f,...,w^(J-1) f, B=Psi*Psi positive definite, Phi=Psi B^(-1/2), and D_J=det B. Multiplying by exp X cancels the entire modulus, giving

    K=Phi* exp(X) Phi=B^(-1),   d=log D_J/J=-log det K/J>=0.       (1)

For the last inequality use the identical Gram of O, wO,..., with first J Taylor rows triangular of diagonal 1; hence B dominates a matrix of determinant 1.

A useful second lower bound: D_J>=||f||_2². Gram-Schmidt factors D_J as the product of squared least residual norms. The first is ||O||_2²=||f||_2². A later residual equals O times a monic polynomial p_j of degree j. Reflect p_j to w^j conjugate(p_j(1/conjugate(w))); it has the same boundary modulus and constant 1. Its product with O has constant 1, so the squared norm is >=1 by Parseval. Therefore

    d >= (c_+ - log 2)/J,   c_+=int X_+=int X_-=int |X|/2.      (2)

In fact int exp(-X)>=1 by scalar Jensen and int (-X)_+ <= log(1+int exp(-X)) <= log 2+log int exp(-X). This proves (2). It is independent of positive-excursion recovery.

## 3. New spectral stop-loss theorem (arbitrary isometry)

For ANY isometry Phi from C^J into L2 and ANY bounded real X, write

    C=Phi* X Phi, b=tr(C_-)/J,
    K=Phi* exp(X) Phi, d=-log det K/J,
    E_Phi Y=tr(Phi*Y Phi)/J.

If log det K<=0, then for every t>=0,

    b >= d,
    b >= d + E_Phi (X-t)_+ - log 2.                            (3)

There is no moment or independence hypothesis. More precisely for every real t,

    E_Phi (X-t)_+ <= (1/J) sum_i (log lambda_i(K)-t)_+ + log 2.  (4)

Proof: choose an orthonormal eigenbasis u_i of K, with lambda_i>0, and use the probability density |Phi u_i|². Put E_i for its expectation. Concavity of log (or its tangent inequality) and the pointwise inequality y_+<=log(1+exp y) give

    E_i (X-t)_+ <= log(1+exp(-t) lambda_i)
                 <= (log lambda_i-t)_+ + log 2.

Summation proves (4). Scalar Jensen also gives log lambda_i>=E_i X, so

    sum_i (-log lambda_i)_+
        <= sum_i (-E_i X)_+
        <= tr C_-.

The last step follows from C>=-C_- and positivity of C_-, separately in each eigenvector, then summing. The exact signed spectral sum is sum log lambda_i=-Jd. Hence sum (log lambda_i)_+ <=J(b-d). This proves both claims in (3). No separate per-angle independence or independent prediction budget is used. The inequalities actually hold with the same d even when d<0; in the full-log application d>=0.

For t=0, let a=tr(C_+)/J. Since E_Phi X=a-b, (3) yields

    3b >= 2d + E_Phi |X| + a - 2 log 2
       >= 2d + E_Phi |X| - 2 log 2.                            (5)

In particular with sigma²=E_Phi X²>0 and kappa=E_Phi X^4/sigma^4,

    b >= (2d + sigma/sqrt(kappa) - 2 log 2)/3.                 (6)

Use Holder E|X|² <= (E|X|)^(2/3)(E|X|^4)^(1/3) for the probability law obtained by mixing the eigenvector densities uniformly. This improves the large-amplitude kappa^(-3/2) dependence in #122 to kappa^(-1/2); (3) and (5) need no fourth moment at all. In particular the formerly required kurtosis bound can be replaced by clipped positive-mass recovery below.

## 4. Actual-row clipped transport and weighted-tail first moment

Let R be the orthogonal row projection on the finite set U of actual nonzero Fourier rows of Phi through N. Set A=R Phi, V=(I-R)Phi, delta=||V||_HS²/J, so ||A||_HS²=J(1-delta). Both are contractions. For a real bounded symbol Z write

    L_Z² = sum_(i,j in U, i!=j) |Fourier_(i-j)(Z)|².

This is precisely ||R Z R-(int Z)R||_HS² in the Fourier basis, including actual difference multiplicities. No moduli independence is assumed.

For X with Haar mean zero define genuine weighted tail quantities

    xi_A=||X A||_HS/sqrt(J),  xi_V=||X V||_HS/sqrt(J),
    U_X = L_X/sqrt(J)
        + 2 min(sqrt(delta) xi_A, sqrt(1-delta) xi_V)
        + sqrt(delta) xi_V.

Then

    b <= U_X.                                                  (7)

Indeed C=A*XA+A*XV+V*XA+V*XV. The first summand has HS norm at most L_X and trace norm at most sqrt(J)L_X. Each cross term has trace norm <=||A||_HS||XV||_HS and also <=||XA||_HS||V||_HS; the tail-tail trace norm is <=||V||_HS||XV||_HS. The product bound follows by the trace-norm dual characterization (diagonalize singular values, maximize trace against a unitary) and HS Cauchy-Schwarz. The triangle inequality and tr C_-<=||C||_1 give (7). This avoids a worst-case factor ||X||_inf on the first-moment cross term, while keeping actual tail energy.

For T>0 let Y=min(X_+,T), mu_T=int Y, and

    W_T = [mu_T (1-delta) - L_Y sqrt((1-delta)/J)]_+.

The compression trace satisfies E_ret Y=||Y^(1/2) A||_HS²/J >= W_T. To see this, AA* is a positive contraction of trace J(1-delta), so its HS norm is <=sqrt(J(1-delta)); pair it with RYR-mu_T R by HS Cauchy-Schwarz and use positivity to take the positive part. The discarded squared norm is ||Y^(1/2)V||_HS²/J <= T delta. The reverse triangle inequality on the Hilbert-Schmidt space gives

    E_Phi Y >= (sqrt(W_T)-sqrt(T delta))_+².                   (8)

Combining Y<=X_+, (1), (3), (7), (8) yields the new explicit collision floor

    U_X >= d + (sqrt(W_T)-sqrt(T delta))_+² - log 2,
    U_X >= d >= (c_+-log 2)/J.                                 (9)

This is a full-symbol inequality with a clipped positive test; no bound on X^4, no independent A_J estimate, no exponential-in-amplitude error. In (8) the tail cost is controlled by the clipping threshold, not ||X||_inf. The retained collision can be computed exactly as a Fourier-difference sum, not inferred from a small count of rows. The same bound works for any bounded 0<=Y<=X_+ with T an upper bound.

## 5. Residual exact sufficient extraction target

For a single nonpolynomial F=P exp G, c_+(r) tends to infinity: choose n>=1 with g_n!=0, then |h_n(r)| tends to infinity and |h_n|=|Fourier_n X|<=2c_+. At each radius one can choose finite T capturing at least half c_+, by boundedness of X at that radius, but no uniform rate is asserted.

The following cofinal regime is impossible:

    mu_T -> infinity,
    U_X=o(mu_T),
    L_Y/sqrt(J)=o(mu_T),
    T delta=o(mu_T).                                          (10)

Indeed mu_T<=T implies delta=o(1), W_T/mu_T->1 and the squared positive part in (9) divided by mu_T tends to 1, contradicting U_X/mu_T->0. This eliminates the earlier simultaneous c_4=O(c_2²) and E_4=O(c_2²) conditions and replaces the second-moment collision test by one bounded positive-symbol test. It is a WRITTEN sufficient regime, not a certified reduction or proof that it follows from sparse support. A second possible contradiction is U_X=o(c_+/J) whenever c_+->infinity, directly by (2),(9).

Actual finite-jet interface: strip the zero at zero and take a degree-M Taylor section of the remaining function with roots beta_j, including multiplicities. Matching normalized logarithms through M by the formal logarithm series gives

    n g_n = -sum_j beta_j^(-n)+sum_(alpha_i!=0) alpha_i^(-n)
    (1<=n<=M).

This is the exact nested truncation power-sum identity, not a uniform bound in M or a claim about the entire tail. At each fixed exterior radius r and any R0>r, the uniform error of truncating X after L is at most

    2 [ M_G(R0) (r/R0)^(L+1)/(1-r/R0)
        + m (rho/r)^(L+1)/((L+1)(1-rho/r)) ].

Here M_G is maximum modulus of G; use Cauchy coefficient estimates and the geometric sum, with the second term zero when rho=0. Clipping x->min(max(x,0),T) is 1-Lipschitz, so the same error bounds Y and each of its Fourier coefficients; it bounds the error in L_Y by sqrt(|U|(|U|-1)) times that error. It also bounds changes in xi_A,xi_V for fixed columns by the error times sqrt(1-delta),sqrt(delta), respectively. For a fixed J,r, the actual Taylor column maps converge in HS norm by normal convergence, their finite Gram matrices converge to the positive definite true B, and inverse square roots converge by finite-dimensional continuous functional calculus (or polynomial approximation on a compact positive spectral interval). Thus each displayed fixed-radius quantity is approximable from the actual entire tails with explicit symbol control. There is no simultaneous infinite-limit estimate in (10) yet.

## 6. Adversarial controls

(a) Arbitrarily long blank windows and concentrated actual Taylor energy: F=exp(A z^q), q>J, A>0 at r=1. Only degrees divisible by q occur, and the squared coefficient ratio at successive multiples is A²/(n+1)², so for A growing their mass concentrates near n=A (geometric tails on either side of any fixed relative band). The shifts are pairwise orthogonal, with all columns having angular density exp(2A cos(q theta))/Z. Here X=-2A cos(q theta), c_+ = 2A/pi. The weighted positive excursion is <=2A/Z, since on X>0 the angular density before normalization is <=1. Z grows at least exponentially in A by integrating on cos(q theta)>=1/2. Meanwhile C is scalar negative with b/(2A)->1: the mass on cos<=1-epsilon is exponentially small compared to the mass on cos>=1-epsilon/2. Thus the positivity transport condition in (10) is not a consequence of a long blank window or concentrated Taylor energy. Each F has positive upper density 1/q, not a Fabry counterexample.

(b) Explicit high-kurtosis obstruction to uniformly clipped recovery, with blank windows: put

    K_m(theta)=|sum_(j=0)^(m-1) exp(i j theta)|²/m,
    X=A (K_m(q theta)-1),
    F(z)=exp(-A sum_(n=1)^(m-1) (1-n/m) z^(qn))

for m>=8, q>=1, A>0. The displayed X is the exact full logarithm at r=1 by expanding the square. Haar mean is zero, c_+<=A since X>=-A, and c_+>=A/4 because K_m<=2/m on |theta|>=pi/2 modulo 2pi. Haar probabilities are unchanged by theta->q theta. On |theta|<=1/m, the real part of the geometric sum is >=m/2, so X>=Am/8. Consequently c_4>=A^4 m³/(4096 pi), while c_2<=2A²m by Fourier orthogonality. Hence c_4/c_2²>=m/(16384 pi), unbounded.

More importantly, the geometric sum gives K_m(theta)<=pi²/(m theta²) for 0<|theta|<=pi (use sin(|theta|/2)>=|theta|/pi). The positive support of X therefore has Haar measure <=1/sqrt(m), and

    mu_T <= T/sqrt(m).

Any uniform T/A bound makes mu_T/c_+ tend to zero. To retain even half the Haar positive mass one necessarily needs T>=A sqrt(m)/8. This is a precise obstruction to fixing a universal clipping scale proportional to the L1 logarithmic amplitude. Adaptive clipping and control of T delta are essential. All these F are genuine zero-free entire functions, with blank initial degrees 1,...,q-1. None is a Fabry counterexample: for polynomial exponent degree D=q(m-1), F'=G'F gives a recurrence of width D, so D consecutive zero Taylor coefficients force all subsequent coefficients zero. F cannot be a nonzero polynomial, by comparing degrees in F'=G'F with nonconstant G. Thus its upper support density is at least 1/D. The example is a family, not a claim that one fixed entire function has these particular profiles cofinally.

## 7. Verification and scope

Exact BigInt replay in this run of the same check() body committed as check.js:
- 343 conditional laws with exponents -3,...,3 and weights (1,1,2)/4; 343 scalar Jensen tests and 2,401 shifted stop-loss tests (thresholds -3,...,3 in log 2 units).
- 117,649 pairs, each checking b>=d for the diagonal conditional negative mean budget; 24,716 pairs with determinant <=1 checking the full floor (47 equality-determinant pairs). Log inequalities are compared exactly by taking fourth powers of rational numbers and powers of 2.
- 12,288 each Fourier trace collision, positive tail and reverse triangle checks on exact rational orthonormal frames and even four-point nonnegative cyclic symbols, including 1,856 zero-tail cases. These are finite algebra regressions, not a proof of continuous or cofinal claims.

Replay: node research/stop-loss-full-log-517/check.js. Dedicated exact-head arithmetic workflow follows #122's checkout policy. Local command -v lean and lake returned no executable. No new Lean declarations, warning-fatal build or transitive axiom audit for the analytic proof; ordinary existing Lean CI is not certification of this document.

Next flip: derive (10), or the alternative first-moment-only bound U_X=o(c_+/J), from global zero upper support density, or prove a density rebound when weighted collisions or adaptive clipping cost stay large. The first-moment budget is now exact and the previous fourth-moment restriction is unnecessary, but global extraction remains open. Existing residue classification and adaptive-doubling work were scanned; no qualitative residue occupancy was upgraded to a quantitative return. No GRH premise, external claim, outside search, third-party contact, external submission, merge, priority claim or solved-status change.
