# Exponential-step phase marginals: positive moment test and concentration wall

**WRITTEN supporting theorem and obstruction; unrestricted Erdős #517 remains open.** 2026-12-13 Chicago.

## Specification and scan

Canonical Svyable/formal-conjectures main AGENTS.md blob 0e9ed03d43828254182649b4f99e02c3832305dd and exact FormalConjectures/ErdosProblems/517.lean blob 41f277cb76d31a525d257cbb79e27149207ec11a read before research. Own PR inventory through #95; read #94 and #95 proofs at a86e0adeeaec9ec362155017d5608d87d09d0318 and 5e8cccf63fc8db28dc1384579f22746542978715 respectively; reviewed #13, #38, #41, #48, #61-62, #71-74, #87-93 summaries. #95 dedicated run 49207869778 failed at setup (job 151380398168: unable to resolve pinned lean-action revision), before mathematical checks; ordinary run 49207869750 passed, not the dedicated gate. #94 retry also failed at setup (job 151379226648). No external search or GRH assumption.

Apex unchanged: for strictly increasing n_k with real n_k/k -> infinity, all a_k nonzero and HasSum (a_k z^(n_k)) (f z) for each complex z, every complex fiber is infinite. Written reduction: subtract a finite-fiber value, remove initial monomial, normalize constant, factor remaining finitely many zeros into P and integrate the logarithmic derivative of the zero-free quotient. Exclude nonpolynomial F=P exp G, F(0)!=0, with zero upper actual Taylor support density. Conversely such F gives a counterexample at zero. This reduction is not newly kernel-certified.

Backwards gaps, ranked: (1) positive upper Taylor support density for the SAME hypothetical finite-fiber F; (2) a lower bound on #95's signed reciprocal-series defect at comparable actual Taylor cutoffs; (3) obtain a nonnegative, finite-jet-testable lower bound without automatic phase unwrapping, sign positivity or phase independence. This cycle attacks (3). The device is exact averaging of positive step sizes with exponential weight, followed by least-squares completion of the logarithmic increment's linear marginal. It retains the exact nonlinear residual of that completion and uses a fourth-moment charge to detect phase concentration. It also gives a single genuine entire adversary to any second-moment-only version. This is a different lower-bound mechanism from the fixed-step signed upper bound of #95. No claim of a global contradiction.

## 1. Exact step filter and optimal linear marginal

Let F=P exp G with P nonzero polynomial degree D, F(0)!=0, and G(z)=sum_(m>=0) g_m z^m entire. Write z=exp(t+i theta). For h>=0 set
    A_h(t,theta)=Im(G(z)-G(exp(-h)z)),
    D_h(t)=mean_theta (1-cos A_h(t,theta)).
This is exactly the signed reciprocal-half-series defect of #95, not a surrogate for unwrapped variation. Let H>0 be a step scale and use a positive auxiliary variable x=h/H with measure exp(-x) dx, x>=0. This measure is simply an integration weight; no random model or independence of coefficients is assumed.

For s=mH>=0 define
    a(s)=2s^2/[(1+s)(1+2s)],
    b(s)=(1-(1+s)^(-2))/2=s(s+2)/[2(1+s)^2],
    r(s)=s^4(2s+3)/[2(1+s)^4(1+2s)].
The elementary Laplace integral int_0^infty exp(-cx) dx=1/c and integration by parts give
    int e^(-x)(1-e^(-sx))^2 dx = a(s),
    int e^(-x) x(1-e^(-sx)) dx = 2 b(s),
    int e^(-x)x^2 dx=2.
Completing the square gives for EVERY real u
    int e^(-x) [(1-e^(-sx))-u x]^2 dx
       = r(s)+2(u-b(s))^2,                                 (1)
where r=a-2b^2 (expand and simplify). Thus b is the exact least-squares optimal linear marginal for each logarithmic frequency. There is no high-frequency linear amplification: 0<=b<=1/2, 0<=a<=1, 0<=r<=a. For s>0,
    r(s)/b(s)^2 = 2s^2(2s+3)/[(s+2)^2(1+2s)] <= (3/2)s^2.   (2)
The inequality follows from 2s+3<=3(1+2s) and (s+2)^2>=4. Also b(s)<=s, and b(s)>=s/4 for 0<=s<=1, directly from its rational formula. The low-frequency nonlinear residual is fourth order in s; high frequencies have a bounded saturated cost.

Fix a positive integer cutoff M and put
    Z_M(t,theta)=Im sum_(1<=m<=M) b(mH) g_m exp(m(t+i theta)).
Allow M=infinity with all actual log coefficients; the filtered series is entire by bounded b. Orthogonality of distinct positive angular frequencies gives the EXACT mean-square error of the marginal:
    int_0^infty e^(-x) mean_theta |A_(Hx)-x Z_M|^2 dx
      = (1/2) sum_(m<=M)|g_m|^2 exp(2mt) r(mH)
          +(1/2) sum_(m>M)|g_m|^2 exp(2mt) a(mH).          (3)
The infinite form has only the first term. For finite sections this is just Fourier orthogonality followed by (1). The actual G series is uniformly absolutely convergent on |z|<=exp U for any compact outer log radius U; A_(Hx) is bounded uniformly in x there, and Z_M is bounded uniformly in M. The square error is dominated by C(1+x)^2, integrable against exp(-x), justifying passage to the whole series. Formula (3) is an actual high-tail penalty, not a deduction about the tail from matching a finite jet.

## 2. Positive lower bound for the signed phase defect

Take ANY probability measure on the t interval, and normalized angular circle measure. Use E for their product integration only. Define V=E Z_M^2, W=E Z_M^4 and R_M as the average of (3). Exact Laplace cosine integration (take the real part of int exp(-(1-iZ)x) dx) yields
    int_0^infty e^(-x)(1-cos(x Z)) dx=Z^2/(1+Z^2).
Cauchy-Schwarz, applied to sqrt(T/(1+T)) and sqrt(T(1+T)) with T=Z_M^2, gives
    E[Z_M^2/(1+Z_M^2)] >= V^2/(V+W)                       (4)
with 0/0 interpreted as zero. This uses actual fourth moment, not an independence-based fourth moment estimate. For B>0 let
    Q_B= int_0^B e^(-x) E(1-cos A_(Hx)) dx.
The omitted linear phase contribution is at most 2 exp(-B), since 0<=1-cos<=2. On the truncated x interval the L2 triangle inequality and |e^(iu)-e^(iv)|<=|u-v| (integrate derivative along the real segment) imply
    sqrt(2 max(0,V^2/(V+W)-2 exp(-B)))
           <= sqrt(2 Q_B)+sqrt(R_M).                       (5)
Indeed ||exp(i x Z_M)-1||_2 is at most ||exp(i A)-1||_2 plus the norm of the difference; the latter is bounded by the full untruncated square error (3). This yields a new explicit lower bound on Q_B, namely half the square of the positive part of the left side minus sqrt(R_M). It remains valid without any unwrapping or sign assumption about the logarithmic increments. It is a sufficient phase pressure test, not a characterization of all finite-fiber candidates.

For a finite M the moments V,W are finite positive tests of stabilized reciprocal-root sums. For an exact Taylor section T_e of F with e>=M and roots alpha_i, and roots beta_j of P (multiplicities included), the exact identity
    m g_m=sum_j beta_j^(-m)-sum_i alpha_i^(-m), 1<=m<=M,
follows by matching logarithmic Taylor series through e and expanding each linear factor. Let p_m(t)=b(mH)g_m exp(mt)/(2i), p_(-m)=conj p_m, p_0=0, other p_j=0. Then
    V=E_t sum_j |p_j(t)|^2,
    W=E_t sum_l |sum_(j+k=l) p_j(t)p_k(t)|^2.
These are exact Fourier constant-term/Parseval identities, with deterministic convolution; no phase independence is used. The finite fourth moment retains all additive collisions. These tests are simultaneous across nested sections, since the low g_m are identical, but R_M still includes the true high tail.

## 3. Couple to actual same-circle Taylor support charges

Reuse #95's exact wrapped-phase bound (its written proof uses finite inward shifts, sign loss at most one per eliminated prefix index, averaging projection directions and lattice offsets, and reflected Jensen; all analytic steps are written, not kernel-certified). In its notation choose A<U, L=U-A, R=exp U, with exp A greater than twice every root modulus of P. Let d be an actual supported index of F, k=#{n in S:n<d}, and
    E_d^+(R)=sum_(j>=0)|a_(d+j)/a_d|^2 R^(2j),
    B_d(h)=sum_(n in S,n<d) -log(1-exp(-h(d-n))).
For 0<h<L the bound, including the finite-zero correction, is
    int_(A+h)^U (U-t) D_h(t) dt
        <= pi h[kL+B_d(h)+(1/2)log(2 E_d^+(R))]
                  +D h(L-h)^2.                             (6)
To recall its exact basis, the real inward difference (I-exp(h n) T_h)/(1-exp(-h(d-n))) kills each occupied prefix index n; its surviving tail multipliers lie between 1 and exp B_d. In a sampled real projection a difference x_j-c x_(j-1), c>0, loses at most one adjacent sign change, because entries at original sign changes have alternating signs. Average over one lattice offset and projection direction: each wrapped phase edge contributes its phase distance/pi. Remaining sign changes are bounded by real zeros of the eliminated projection. Integrating the zero counts radially gives the Jensen root-depth sum, whose mean over projection phases equals the angular mean of log max of the two reflected residual moduli (factor the larger of the two complex terms and integrate the elementary log series). This is bounded by half log of twice the residual's circle L2 energy, by Parseval and log concavity. The polynomial phase increment is at most 2D h since |z/(z-beta)|<=2 on the annulus; integrate it with weight U-t. Thus (6) uses actual entire tails and no enclosing radius. Compact absolute convergence and finite shifts justify the entire-series step as in #95.

Choose B>0 and retreat a>=0 such that BH+a<L. Use t probability measure proportional to (U-t) dt on [A+BH,U-a]; its normalizing mass is
    J=((L-BH)^2-a^2)/2>0,
    I_m=int_(A+BH)^(U-a) (U-t) exp(2mt) dt.
For h=Hx<=BH this entire t interval is inside [A+h,U], and D_h>=0. Integrating (6) with the positive step weight, and extending nonnegative upper charges to x=infinity, gives
    Q_B <= C :=
     [pi H(k L+0.5 log(2 E_d^+(R)))
       + pi H sum_(n in S,n<d) sum_(ell>=1)
                1/[ell (1+ell H(d-n))^2]
       +D H L^2]/J.                                      (7)
The exact average saturation charge follows from expanding -log(1-e^(-h(d-n))) as a positive power series and integrating x exp(-(1+ell H(d-n))x). Tonelli applies. It can also be bounded by the simpler
    H k [1+log(1+1/(H k))]                                  (8)
for the H times double sum, with k=0 interpreted as zero. Indeed #95 bounds B_d(h) by k[1+log(1+1/(hk))] using ordered distinct positive integer distances and k!>= (k/e)^k. The function f(v)=v[1+log(1+1/v)] is concave on v>0, as f''=-1/[v(1+v)^2], and extends continuously to zero. Jensen's inequality for x of exponential mean 1 proves (8). This avoids replacing every step by the largest BH step: no factor B is paid in the charge.

Combine (5) and (7):
    sqrt(2 max(0,V^2/(V+W)-2 exp(-B)))
          <= sqrt(2 C)+sqrt(R_M),                          (9)
where
    R_M = (1/(2J)) sum_(m<=M) |g_m|^2 I_m r(mH)
             +(1/(2J)) sum_(m>M)|g_m|^2 I_m a(mH).         (10)
This is the main positive moment inequality. The new lower bound addresses the signed infinite series of #95 without pretending its terms have one sign. Every coefficient on the left and the low part of (10) can be determined from a nested section's stabilized moments. No approximation of the whole F by that section is assumed.

There is an explicit upper bound on the remaining log tail from the actual Taylor circle energy. Set E_F(R)=sum_n |a_n|^2 R^(2n). Let m_P=min_(|z|=R)|P(z)|>0 (or use the positive explicit product of reverse triangle bounds). Put
    B_G=0.5 log(1+ E_F(R) exp(-2 Re G(0))/m_P^2).
On the circle, v=Re(G(z)-G(0)) has mean zero. Since v_+<=0.5 log(1+exp(2v)), log concavity gives mean v_+<=B_G by |F/P|=exp Re G and Parseval for F. Thus mean |v|=2 mean v_+<=2B_G; its mth positive Fourier coefficient is g_m R^m/2. Consequently |g_m|R^m<=4B_G for every m>=1. If a>0, I_m/J<= R^(2m) exp(-2ma), a(mH)<=1, and
    (1/(2J)) sum_(m>M)|g_m|^2 I_m a(mH)
        <= 8 B_G^2 exp(-2a(M+1))/(1-exp(-2a)).              (11)
This is a rigorous entire-tail certificate from actual energy, not from the finite log jet alone. The retreat a is explicit; (9)-(10) with the true tail hold even at a=0. The low residual term is <= (3/2)(HM)^2 V by (2). The certificate may be poor when B_G is enormous or M must be very large relative to 1/H; no uniform control of this tradeoff is claimed.

## 4. Comparable-cutoff implication and exact residual

At d=nu(U), the largest maximum-term degree, #95's elementary dyadic level-crossing argument gives outside finite total logarithmic radial measure
    E_d^+(R)<=exp(4)(1+d/2).
For clarity: exclude intervals of lengths 2^(-j) immediately preceding first crossing of central-index thresholds 2^(j+1). For 2^j<=d<2^(j+1) outside these intervals, nu(U+1/d)<=2d; the convex log maximum-term envelope then rises by at most 2 on that step. Every normalized coefficient at d+j on R is bounded by exp(2-j/d). Sum the squared geometric bound. Ties and skipped levels affect only endpoints. This argument uses the true series at all radii and no fixed growth order.

Let F be a hypothetical globally Fabry-sparse finite-fiber function. At these regular U->infinity, k/d->0. For fixed L>a>=0, H=1/d (or H=1/sqrt(kd) when k>0), choose B->infinity slowly with BH->0. Then H k->0, H log d->0, J bounded below and (7)-(8) give C->0. By (9),
    limsup [sqrt(2 V^2/(V+W))-sqrt(R_M)] <=0.
Equivalently, no sequence of such cutoffs can have V bounded below by a positive constant, W bounded above, and R_M->0 simultaneously. If these three conditions could be derived at comparable cutoffs for an arbitrary F=P exp G, they would force positive upper Taylor-support density (for H=1/d this follows directly from (7)-(8) at regular d). More generally the explicit charge (9) quantifies the necessary residual or moment concentration even when the quantities are unbounded. This is a positive moment obstruction at the actual cutoff, not a mere later-degree occupancy condition.

What is not proved: that a hypothetical globally sparse finite-fiber function has these bounded-marginal/nonconcentration/tail hypotheses. Rapid growth and sharply concentrated log bands can make them fail. This remains the decisive extraction gap. The counterexample below rigorously kills using a nonzero second moment alone.

## 5. Same-function obstruction to dropping the concentration charge

There is ONE zero-free entire F=exp G with F(0)=F'(0)=1, arbitrarily long exact blank Taylor windows, lower Taylor support density zero and upper density one, and circles R_j->infinity with scales H_j->0 such that for the FULL predictor Z at t=log R_j:
    mean_theta Z^2 -> 1/2,
    mean_theta Z^2/(1+Z^2) ->0,
    int_0^infty e^(-x) mean_theta |A_(H_j x)-x Z|^2 dx ->0,
    int_0^infty e^(-x) D_(H_j x)(log R_j) dx ->0.             (12)
In particular the fourth moment cannot be omitted from (4), even if the entire phase residual tends to zero and the averaging covers ALL step sizes. This is not a Fabry counterexample: dense recovery is explicitly imposed. These radii/scales are not claimed tied to the maximum-term index.

Proof. Start with polynomial G_0=z, lock through degree 1, compact disk radius R_0=1. At stage j choose tolerance eps_j=2^(-j-10). Preserve all earlier locked exponential coefficients. As in the compact repair construction of #95 (rederive here), choose a supported d above the earlier lock of exp G_prev; such d are unbounded since a nonconstant zero-free entire function cannot be polynomial. Its Taylor section T_d converges uniformly on |z|<=2 R_prev to exp G_prev, with positive minimum modulus there. The log of their ratio, given by the convergent log(1+w) series, is uniformly as small as desired and begins at degree d+1. Truncate through M_j=(j+2)d. By Cauchy estimates on the larger disk its norm on the smaller disk is at most twice the original log sup, independently of truncation. Add it to G_prev with norm <=eps_j/3 on R_prev. Exponentiation agrees with T_d through M_j, preserving the supported d and exactly locking the blank (d,M_j]. Force every exponential coefficient in (M_j,L_j] nonzero with L_j=(j+2)M_j: successively change the corresponding log coefficient by an arbitrarily small complex number avoiding one value (the exponential coefficient depends affinely on its newest log coefficient with slope 1, since G(0)=0). The finite perturbation can be made <=eps_j/3 on R_prev and preserves all earlier locks. This ensures lower density zero at M_j and upper density one at L_j in the limit.

Let g be the current polynomial, J0=max(deg g,L_j). Choose integers N=j^2+1 and p>=J0+3. Choose a large radius R>2 R_prev, increasing unboundedly, and set H=R^(-J0-1). Add the polynomial
    C(z)=sum_(m=p)^(p+N-1) z^m/[sqrt(N) b(mH) R^m].
All degrees exceed the lock. For fixed j,p,N,g and R->infinity, H(p+N)->0, b(mH)>=mH/4 for these m, and the sup of C on R_prev tends to zero: each summand is at most 4 R^(J0+1-m) R_prev^m/(m sqrt N). Hence choose R large enough for norm <=eps_j/3. At R the filtered imaginary predictor of C is exactly
    Z_block(theta)=N^(-1/2) sum_(m=p)^(p+N-1) sin(m theta).
By orthogonality its squared mean is 1/2; its absolute value is <=2/(sqrt N |1-exp(i theta)|) by geometric summation. Thus it tends to zero in measure, uniformly in p, even as its second moment stays fixed. Its full error (3) is at most (3/2)(H(p+N))^2 times 1/2, by (2). The older polynomial g's predictor at R tends uniformly to zero as R->infinity, since b(mH)<=mH and H R^(deg g)<=1/R. Its full residual also tends to zero by (2) (or the finite error sum). Choose R sufficiently large that the older predictor has sup <=eps_j and total current residual <=eps_j. Set G_j=g+C, R_j=R, current lock L_j. All stage changes total <=eps_j on the previous compact disk.

The polynomials converge uniformly on each compact disk to an entire G, by Cauchy's integral formula. Every locked exponential jet is exact in the limit by coefficient convergence. At each circle R_j the future changes of G have sup <=sum_(l>j) eps_l. Parseval, bounded b<=1/2 and r<=1 show that the future change of the predictor and of the full square-error norm tend to zero in L2 on these circles; for the error use the exact linear map in (3) with M=infinity. Thus the actual full predictor differs from Z_block in L2 by a quantity tending to zero and the actual full residual tends to zero. The first two conclusions of (12) follow by the triangle inequality for the second moment, convergence in measure, and boundedness of Z^2/(1+Z^2) by 1 (split at any fixed small threshold). For the last conclusion apply the same Hilbert triangle inequality as (5), now to the full x interval with the opposite direction: sqrt(2 Q_infty)<=sqrt(2 E[Z^2/(1+Z^2)])+sqrt(R_infty). This proves (12) for ONE fixed zero-free entire F. The first jet is unchanged and the two support-density claims follow from the locked blank and dense blocks. No claim of global zero upper density.

Calibration: exp(z^m) and exp(-sum_(l=1)^J z^(m l)/l) are actual zero-free entire controls. The latter locks 1-z^m through Jm, then has coefficient 1/(J+1) at (J+1)m by formal exp/log expansion. The exact low filter and high tail in (3) still apply; dropping all terms beyond Jm because the displayed F jet is blank is invalid. For s large a(s)->1 and r(s)->1/2, so high log modes cannot be made harmless by applying the linear approximation for small s to the whole series. The single-function construction is stronger than a collection of varying finite jets for the second-moment wall; it still does not disprove extraction under global Fabry sparsity.

## Certification and residual

Exact rational checker verifies the Laplace completion identities, optimal filter, bounds including fourth-order small-s residual, finite convolution moments, clipped-moment scalar inequality, and geometric blank-window coefficient locks. Lean candidates isolate scalar algebra and Cauchy-style marginal implication; not a formalization of analytic phase integrals, convergence or the construction. Local lean/lake unavailable (command -v checked). Dedicated warning-as-error and named transitive axiom gate; setup issues in #94 and #95 are not mathematical failures. No external source, GRH premise, solved-status change, publication or merge.

Highest leverage next: extract simultaneous nonconcentrated filtered log marginal and small high residual on comparable Taylor cutoffs, or charge the large residual/concentration to actual supported coefficients. The positive moment inequality is a concrete finite-jet test with an explicit genuine log-tail certificate. The same-function wall proves that a second-moment-only extraction, even with all-step averaging and negligible error, is insufficient. Unrestricted #517 remains open.
