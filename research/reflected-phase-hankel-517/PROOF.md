# Reflected phase Hankel pressure and comparable cyclic chord energy

**WRITTEN supporting theorem; unrestricted Erdős 517 remains open.** The finite arithmetic checker does not certify the analytic statements. No literature or internet search, no external claims or GRH assumptions used.

## Scan, specification, gap ledger

Read canonical Svyable/formal-conjectures AGENTS.md on main, blob 0e9ed03d43828254182649b4f99e02c3832305dd, before proof work. Exact FC 517 statement on main blob 41f277cb76d31a525d257cbb79e27149207ec11a; repository Challenge.lean blob a8f5f31c4ca8ac8cf3e0569374ecec127e31af83 gives HasFabryGaps = strict monotonicity and n_k/k -> infinity. The root AGENTS.md in erdos-517 returned 404, so use the canonical file. Read own README/NOTES, PR inventory through #100 (rechecked before branch creation), #100 proof at e830851bb68ab0b7546cc4854b0470d383356b53, and scoped own summaries of Mahler, entropy, recovery, reciprocal-Laurent and scattering lanes. No matching phase-scattering PR found in that scoped scan; no priority claim. PR #100 dedicated workflow 49247504230 reported success at that head.

Apex: strictly increasing natural exponents with n_k/k -> infinity, each coefficient nonzero and entire convergence imply every complex fiber infinite. Existing written reduction: subtract a value with finite fiber, changing support at most at zero; remove the finite zero divisor, giving nonpolynomial F=P exp G with entire G and zero upper Taylor-support density. Such an F conversely refutes the apex at zero. No new kernel certification of that reduction here.

Ranked gaps: (1) contradict global zero upper support density for F=P exp G; (2) bind winding defects hidden by the energy tilt to actual coefficient counts across all radii; (3) turn such bounds into a nonintegrable recovery cost. This branch closes an unconditional quantitative subproblem in (2), for every exterior radius and for comparable cyclic moduli off a finite-measure radius set. Unlike #99's positive spectral-spread premise or #100's fractional tilt, the estimate strengthens in the concentrated-energy regime. Residual: control the resulting unweighted singular phase cost or charge it to recovery coefficients across scales. No claim of solving (1) or (3). Reflection, Fourier and variance methods are direct proofs, not transported GRH theorems.

## 1. Exact reflected phase identity

Let F(z)=sum a_n z^n=P(z) exp G(z) be nonpolynomial; m=deg P. Fix r outside every zero of P, E=sum |a_n|^2 r^(2n), b_n=a_n r^n/sqrt(E), p_n=|b_n|^2, f(theta)=F(r exp(i theta))/sqrt(E), and U=f/conj(f). Normalize angular integrals by 1/(2 pi). All relevant functions are smooth and periodic; absolute convergence of the entire series and its derivatives on the circle follows from the Cauchy bound at a larger radius. The Laurent Fourier series U=sum u_k exp(i k theta) is smooth, with coefficients decaying faster than any fixed power by repeated integration by parts. In particular all subsequent weighted sums converge absolutely. U is unimodular, and

    U conj(f)=f,  <U conj(f)^2>=1.
    c_k=sum_(n+j=k) b_n b_j,  1=sum_(k>=0) u_k conj(c_k).       (1)

This is a reflected Hankel constraint on the same actual Taylor coefficients, not an assumption of independent phases. Define P_+=sum_(k>0) k |u_k|^2, P_-=sum_(k<0) |k| |u_k|^2. Parseval on the derivative gives

    P_+ - P_- = <conj(U) U_theta>/i = 2m.                      (2)

To see the last identity directly, factor P=c z^m product_(alpha!=0)(1-alpha/z), with multiplicities. Each factor 1-alpha/z has a periodic logarithm on the circle, by the convergent log(1-w) expansion. G is single-valued; hence U=constant times exp(2im theta) times exp(2i psi(theta)) for a real smooth periodic psi. Integrating its derivative gives exactly 2m. This does not assume a zero-free disk when P has zeros.

## 2. Support-sensitive dual inequality with no radius regularity

Set D=sum_(k>=1)|c_k|^2/k. Since |u_0|<=1 and |c_0|=p_0, (1), triangle inequality and weighted Cauchy-Schwarz yield

    (1-p_0)^2 <= D (P_-+2m).                                  (3)

D>0 for nonconstant F since f^2 cannot be constant. Define A(N)=#{n<=N:a_n!=0}, delta_K=sup_(N>=K) A(N)/(N+1) for integer K>=1, L_K=sum_(n<K)p_n. Let R(k) count ordered actual supported pairs n+j=k. There are at most A(k) pairs, since each first index determines the second. Another Cauchy-Schwarz gives

    D <= sum_(k>=1) (R(k)/k) sum_(n+j=k) p_n p_j
      <= (1+1/K) delta_K + 2 L_K^2.                            (4)

For k>=K use R(k)/k <= (1+1/K)delta_K; for 1<=k<K use R(k)/k<=2 and both indices<K. The product weights sum to one exactly. These are deterministic products of coefficients, not an independence assumption about their phases. Combining (3)-(4),

    P_- >= (1-p_0)^2/[(1+1/K)delta_K+2 L_K^2] - 2m.             (5)

In particular positive upper density follows from any cofinal bound on P_- for a nonpolynomial finite-fiber candidate. Under zero upper density, P_- -> infinity at ALL exterior radii, not merely some regular subsequence. Indeed for any fixed K, L_K -> 0 by comparison of each finite prefix with a nonzero higher coefficient; p_0 -> 0. Then take K large enough that delta_K is arbitrarily small. The order of limits is explicit. Equivalently, choose an adaptive K(r)->infinity with L_K->0. Neither the lower density nor a finite observation window replaces the upper envelope.

## 3. Exact angular chord kernel at comparable moduli

For integer q>=2 define the nonnegative, origin-averaged cyclic cost

    C_q = (1/q) sum_(j=1)^(q-1)
          < |U(theta+2 pi j/q)-U(theta)|^2 > /
          [4 sin^2(pi j/q)].

It uses bounded phase differences without unwrapping; the singular weights matter. For each k let s be the remainder of |k| modulo q. Exact root-of-unity orthogonality, applied to the finite sum of s consecutive powers, gives

    C_q = sum_(k in Z) w_q(k)|u_k|^2,
    w_q(k)=s(q-s)/q.                                          (6)

Indeed the squared ratio of the two sines at a nontrivial qth root equals the squared modulus of the geometric sum. Averaging over all q roots gives s by orthogonality; omit the value s^2 at 1, divided by q. Thus 0<=w_q(k)<=|k|; if q>=2|k|, w_q(k)>=|k|/2. Also C_q<=q/4 since sum |u_k|^2=1. As q->infinity the weights tend to |k|, so dominated convergence gives C_q->P_++P_-. This identity averages over angle origins and does not assert each individual grid has the same cost.

Now fix integer d>=1 and take I=S intersect [d/2,2d], f_I=sum_(n in I)b_n exp(i n theta), eps=1-||f_I||_2^2. By Cauchy-Schwarz, ||f^2-f_I^2||_1<=||f-f_I||_2(||f||_2+||f_I||_2)<=2 sqrt(eps). Consequently

    |<U conj(f_I)^2>| >= 1-2 sqrt(eps).

The support of f_I^2 lies in [d,4d]. For every q>=8d the weights in (6) are at least k/2 there. Applying weighted Cauchy-Schwarz and the same pair count restricted to I,

    (max(0,1-2 sqrt(eps)))^2
       <= 2 C_q sum_(k>=d)| (b_I*b_I)_k |^2/k
       <= 2 C_q (1+1/d)delta_d (1-eps)^2.                     (7)

In particular for eps<=1/64,

    C_q >= 9/(64 delta_d)  for EVERY integer q>=8d.             (8)

No collision-free assumption, finite approximation of U, or phase independence. This is an exact all-moduli comparable-scale lower bound on an origin-averaged, singularly weighted phase statistic; in particular take q in [8d,16d]. It is not a uniform lower bound on the unweighted chord average or its normalization C_q/q. Both of those can be small.

## 4. Good radii even when #99 spectral variance vanishes

Use t=log r, mu=sum n p_n. Entire convergence at larger radii justifies termwise differentiation, giving mu'=2 Var_t(n), and the same higher-coefficient comparison gives mu->infinity. Thus

    integral_T^infty Var_t(n)/mu(t)^2 dt = 1/(2 mu(T))

for mu(T)>0. For mu>=4, d=ceil(mu), [d/2,2d] contains [3mu/4,5mu/4]; Chebyshev bounds eps<=16 Var(n)/mu^2. Remove the set where Var(n)/mu^2>1/1024. Its total measure on [T,infty) is at most 512/mu(T). Then eps<=1/64 and (8) applies on all remaining sufficiently late radii. In particular a globally Fabry-sparse finite-fiber candidate has divergent C_q uniformly over q in [8d,16d] on the complement of a finite-log-radius-measure set. This directly survives the near-monomial energy concentration obstruction in #99, but does not establish divergence of C_q/q. The full unweighted half-derivative cost is already controlled from below at every exterior radius by (5).

### 4a. Sharper actual band count and a universal baseline obstruction

For any nonempty I contained in [d/2,2d], put k=|I|. Its ordered-pair count is at most k, while all its pair sums are at least d. The first line of (7) consequently gives

    C_q >= 9d/(32k)    (eps<=1/64, q>=8d).                    (8a)

This sharpens the envelope bound when the actual energetic band is thin. But divergence of the unnormalized C_q off a finite-measure radius set is NOT exclusive to sparse support. Fix 0<alpha<1/2, and use the smaller band I=S intersect [mu-w,mu+w], w=mu^(1-alpha). For late enough t, w<=mu/4, hence I is inside [d/2,2d]. Integrate the exact identity mu'=2 Var:

    integral_T^infty Var_t(n)/mu^(2-2alpha) dt
       = mu(T)^(-(1-2alpha))/(2(1-2alpha)).

Outside a removed set of measure at most 32 mu(T)^(-(1-2alpha))/(1-2alpha), Chebyshev gives eps<=1/64. Even without sparsity, k<=2w+1<=3w, and (8a) yields C_q>=3 mu^alpha/32 uniformly in q>=8d. Thus near-monomial energy itself produces a growing baseline for singular phase pressure, for any nonpolynomial entire function on circles where U is defined (including all finite-fiber candidates). The actual support count or excess over this universal baseline must be used in a future contradiction; divergence alone cannot distinguish Fabry sparsity on this good set. This is a limitation of the new statistic, not a refutation of (5), (8), or (9).

## 5. Explicit stabilized logarithmic-power-sum consequence

The continuous angular chord identity, proved by integrating the same finite geometric sum over the whole angular circle and then summing nonnegative terms, is

    sum |k||v_k|^2
      = integral_(h) <|V(theta+h)-V(theta)|^2>/
        [4 sin^2(h/2)] dh/(2 pi).

Apply it to V=exp(2i psi) from section 1. The elementary Lipschitz inequality |exp(2ix)-exp(2iy)|<=2|x-y| and Parseval for the periodic real psi yield

    P_-(V)= (1/2) sum |k||v_k|^2
      <= sum_(n>=1) n |g_n r^n + conj(s_n)/(n r^n)|^2 = H(r),

where G=sum g_n z^n and s_n=sum_(alpha root of P) alpha^n, counting multiplicities (zero roots contribute zero). Here psi=Im sum_(n>=1)(g_n r^n+conj(s_n)/(n r^n)) exp(in theta), up to a constant, by the same exterior log expansion. Its Fourier coefficients at +/-n have absolute value half the displayed coefficient. Multiplication by exp(2im theta) can only decrease the negative moment, so P_-(U)<=P_-(V). Combining,

    (1-p_0)^2 <= D (2m+H(r)).                                  (9)

All series are genuine infinite series; e.g. at fixed r<R and G holomorphic on |z|<=R, the omitted G portion of H is bounded by its Cauchy majorant sum_(n>N) n max_|z|=R |G|^2 (r/R)^(2n), with the exterior-root portion bounded geometrically using max |alpha|/r<1 (use |x+y|^2<=2|x|^2+2|y|^2). No finite-jet calculation alone is an upper bound for H.

For a Taylor section T_N with order at zero k0=ord_0 F, the logarithmic jets of T_N/z^k0 and F/z^k0 agree through N-k0: their quotient equals 1+O(z^(N-k0+1)) near zero. Factoring the section and expanding log(1-z/root) gives the exact stabilized power sum

    n g_n = -sum_(beta root of T_N/z^k0) beta^(-n)
             + sum_(alpha nonzero root of P) alpha^(-n),
    1<=n<=N-k0.

Thus (9) links the actual support convolution, not its cardinality alone, to the same nested reciprocal-root Hankel data with a positive 1/n weight. It requires a separate upper bound on that moment to force density. Borel residue occupancy is not used as a uniform return bound.

## 6. Counterexample-side scale test and limitations

Take the genuine zero-free entire family F_p(z)=exp(A z^p), A>0 fixed, p a positive integer. On r=1, f_p(theta)=f_1(p theta), U_p(theta)=U_1(p theta). Hence p_0 is independent of p, D_p=D_1/p exactly, and P_-(U_p)=p P_-(U_1) exactly. The latter constant is positive: U_1 is nonconstant, its winding zero, so Parseval and (2) require both positive and negative moments. The actual upper support density is 1/p; the support contains exact blank windows of length p-1. This proves that the inverse-density order in (5) can be attained, up to a constant, and rules out a support-independent bound on P_- even in this zero-free family. At p fixed, this is NOT a Fabry counterexample. It does not prove a failure for a single function with upper density zero.

For a same-function test with arbitrarily long windows, the compact-convergent construction in own #99, section 5, reused in #100 section 6, supplies F with prescribed finite sparse horizons and actual energy cutoffs d_j~q_j^2, while upper density is one due to dense recovery. On |z|<=2R_j its G=g_j+q_j(z/R_j)^q_j+e_j, with preceding polynomial norm o(q_j^(3/4)) and compact corrections O(2^-j). Cauchy at 2R_j gives sum n |(g_j+e_j)_n|^2 R_j^(2n)=o(q_j^(3/2)); the leading term contributes q_j^3. The phase pressure also obeys the sharper elementary bound P_-(U)<= (1/2)||U_theta||_2 by Cauchy-Schwarz, winding zero and ||U||_2=1. Here ||U_theta||_2<=2||D G||_2=O(q_j^2) by the same Cauchy estimate. The full C_q is bounded above by 2P_- at every q. So the new singular cost is compatible with finite-fiber regular cutoffs, arbitrarily long exact sparse horizons and large log moments; the analytic obstruction is still the global recovery between horizons. No claim that these controls saturate (8) or satisfy the full global hypothesis.

## 7. Verification and residual

Exact finite checker: node research/reflected-phase-hankel-517/check.js. The same function ran before commit in the tool runtime: 12,937 cyclic congruence/weight comparisons, 141,344 Gaussian integer convolution comparisons, 2,240 cutoff tests and 2,240 band tests (158,761 total). It checks finite pair count orthogonality weights, exact rational convolution inequality and support envelope, not infinite analysis or a formal proof. Dedicated exact-head checker workflow added, existing proof workflow unchanged. Local lean/lake not on PATH; no Lean declarations changed, no new axiom audit or kernel check of (1)-(9). The main result remains a written supporting inequality, not a certified reduction. No external submission or merge.

Decisive next target: convert the singular phase statistic C_q into a bounded or summably charged quantity on one globally Fabry-sparse finite-fiber F, rather than assume a uniform bound on phase increments or inverse energies. In particular C_q/q may tend to zero, and (5) is compatible with large H. A new transport estimate must use the density constraint at every intermediate recovery scale.