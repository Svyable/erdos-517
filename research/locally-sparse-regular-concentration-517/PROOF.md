# Locally sparse regular concentration: simultaneous support and cyclic-energy obstruction

**WRITTEN obstruction (not a Fabry counterexample, not an unrestricted resolution).** December 14, 2026.

## Scan / exact spec / gap ledger (before construction)

Canonical Svyable/formal-conjectures main AGENTS.md blob 0e9ed03d43828254182649b4f99e02c3832305dd, exact FormalConjectures/ErdosProblems/517.lean blob 41f277cb76d31a525d257cbb79e27149207ec11a, HasGaps.lean blob 9e417ea87f7cc04b88e7e509d35db0f19eba90fb read. Own PR inventory through #97 (rechecked before isolated branch creation). Read #97 full proof at c3c0cc3bba8cd623ac39b4e1370b766f75b3ed8e; its ordinary CI 49221333412 and dedicated CI 49221333450 completed successfully (finite declarations only). Reviewed #38 weighted comparable-modulus alias theorem, #63 return-mask wall, #69 cyclic coherence, #71 trace, #87–89 radial movement, and #94–96 phase/marginal work. No external research.

Unchanged apex: strictly increasing natural n_k, real n_k/k -> infinity, all a_k nonzero, HasSum (a_k z^(n_k)) (f z) for every complex z imply every complex fiber infinite. Written reduction: subtract a finite-fiber value, remove the initial monomial, normalize constant, factor finitely many remaining zeros into P and integrate the logarithmic derivative of the zero-free quotient. Exclude nonpolynomial entire F=P exp G with zero upper Taylor-support density. No new kernel certification of this reduction.

Ranked missing implications: (1) positive upper Taylor-support density for the SAME finite-fiber F; (2) charge actual logarithmic concentration to support, using global nested sparsity; (3) proposed local extraction: does the concentration wall #97 disappear if one also enforces exact sparse prefixes, arbitrarily wide comparable-cutoff sparsity and generic cyclic Fourier second moments at those ACTUAL regular cutoffs? This round attacks (3) from the counterexample side. Prior #97's final G had dense recovery and no support-count bound at its regular cutoffs. Here a new two-scale exact jet construction enforces a thin residue mask through a freely chosen, arbitrarily distant cutoff. The phase construction from #97 is reproduced with the changed parameter order; the cyclic-energy claims concern the FULL entire F, not only its locked polynomial model.

## 1. Exact theorem and scope

Given any sequence of nondecreasing maps Phi_j : N -> N with Phi_j(x)>=x and finite values (arbitrarily rapid growth is allowed), there exists one fixed zero-free entire F=exp G, F(0)=F'(0)=1, and radii R_j -> infinity with actual largest maximum-term indices d_j -> infinity, such that for j sufficiently large:

* nu(log R_j+1/d_j)<=2d_j (actual regularity).
* If A_F(x)=#{0<=n<=x : [z^n]F != 0}, then A_F(x)/(x+1)<=2/j simultaneously for all integer x in [ceil(d_j/j), Phi_j(d_j)].
* At H_j=1/d_j, the full #96 logarithmic predictor Z_j=Im sum_{m>=1} b(mH_j) g_m (R_j exp(i theta))^m has mean Z_j^2 -> 8/3, clipped pressure mean Z_j^2/(1+Z_j^2) ->0 and full exponential-step nonlinear residual ->0. The all-step phase defect tends to zero. Here b(s)=s(s+2)/(2(1+s)^2); mean denotes normalized angular integration. The positive variance and concentration also persist on a shrinking short inward interval, not on a fixed-length radial-average interval.
* For q in [d_j,2d_j] except o(d_j) moduli, the Taylor coefficients through K0=ceil(4 d_j log d_j) are in distinct residues modulo q. At these good moduli, uniformly in the arbitrary angular grid origin theta,
      q^(-1) sum_{l=0}^{q-1} |F(R_j exp(i(theta+2 pi l/q)))|^2 / E_j -> 1,
  where E_j=mean |F(R_j exp(i theta))|^2 is the ACTUAL entire circle energy. In fact the average over ALL such q of the sup-in-theta absolute relative error tends to zero.
* For every q>=d_j, uniformly in theta, the mean on the same grid of log|F| tends to zero, i.e. its geometric mean tends to one. Meanwhile E_j -> infinity.
* The lower Taylor-support density is zero, but upper density is one. Thus NOT a Fabry counterexample. This falsifies extraction based just on local support counts, even with a freely prescribed finite horizon and the stated generic Fourier second moments. It does not falsify an extraction that uses global upper density or fixed-length radial-average variance. The order of quantifiers matters: the construction can meet any preassigned finite horizon functions, not an infinite horizon at a given stage.

## 2. Thin-residue jet lemma (the new construction mechanism)

Let g be the preceding polynomial logarithm with constant zero and let its exponential's coefficients be locked through D. Fix a disk |z|<=R0, and choose R>2R0. For any sufficiently small eps>0 choose L>=max(D,deg g,1) large enough that the Taylor section T_L of exp g satisfies |T_L/exp g-1|<=eps/100 on |z|<=4R. This is possible by absolute uniform convergence and the strictly positive minimum of |exp g| on the compact disk. Use the convergent log(1+w) series there:
      h=log(T_L/exp g),  sup_{4R}|h|<=eps/40,
      ord_0 h>=L+1.
Its Taylor section h_K through ANY K>=L has sup_{2R}|h_K|<=2 sup_{4R}|h| by Cauchy's coefficient estimate and a geometric series. The estimate is independent of K, including when K is chosen vastly larger than L.

Let p>L and C+B be any polynomial in (z/R)^p with constant zero. For
      G^*=g+h_K+C+B
the Taylor jet of exp G^* through K equals that of T_L exp(C+B). Indeed exp(g+h)=T_L on 4R and h-h_K=O(z^(K+1)); multiply by the other entire exponential. Therefore EVERY supported n<=K belongs to
      { a+p b : 0<=a<=L, b>=0 }.
No claim that every element of this box is supported. Counting the enclosing box gives for every integer 0<=x<=K
      A_F(x) <= (L+1)(floor(x/p)+1),
      A_F(x)/(x+1) <= (L+1)/p+(L+1)/(x+1).              (1)
The earlier lock through D is untouched, since h_K starts above L and p>L. This exact mask is the difference from #97. The future dense recovery is inserted strictly above K, not inside the masked window.

## 3. Actual regular cutoff and concentration: recalibration with p=s^2, A=s^3

At stage j fix integers N=(j+2)^8 and M=j+2. With R,L,g already fixed as above, take an integer s as large as needed and set p=s^2>L, A=s^3, ell=1/(pN), t=(z/R)^p. Put
      C=A/(pM) [((1+t)/2)^M-2^(-M)],
      B=-2A/(p sqrt N) sum_{l=1}^N (1-l/(N+1)) (-t)^l/l.
The parameter choice p^(3/2), rather than an unrestricted huge A, matters for the comparable-modulus collision count below. It still permits pN/A ->0, A ell/log A ->infinity, sqrt(p)/(M log A)->infinity, and the old polynomial and its Euler derivative to be o(A/(pM)) and o(A), respectively, on |z|<=R exp ell. Require the corresponding ratios to be <=1/j, and require (L+1)^2 (log p)^3/sqrt(p)<=1/j. For each stage the older parameters are fixed before choosing s. The new polynomial has sup on the preceding compact disk tending to zero as s->infinity: every nonconstant term includes (R0/R)^(p l), beating the polynomial prefactor A. Require that sup <=eps_j/4 where eps_j=2^(-j-10). Also require (L+1)/p<=1/j and A/(3j)>=j(L+1). All are compatible with unbounded s.

Write D_z=z d/dz and u=log(|z|/R), phi=p arg z. Exactly,
      D_z C=A t/2 ((1+t)/2)^(M-1),
      D_z B=-2A/sqrt N sum_{l=1}^N w_l (-t)^l, w_l=1-l/(N+1).
We include the estimates behind the calibration so that the changed parameter choice does not import an unproved transfer. On |u|<=ell, |t|=exp(pu) lies between exp(-1/N) and exp(1/N). The Fejer polynomial |sum_{l=0}^N exp(i l phi)|^2/(N+1) is nonnegative, of mean one, with Fourier coefficients w_l. Convolve it with -log|1-r exp(i phi)|>=-log 2 for r<1, using the absolutely convergent log series, and let r->1 in the finite Fourier sum. This bounds Re B above by O(A/(p sqrt N)) for |t|<=1. On |t|>1 in the window, integrate |D_z B|<=2e A sqrt N over log-radius length ell to obtain the same upper bound. On the positive real ray the alternating sum similarly bounds |B| by O(A/(p sqrt N)), using the derivative estimate outside |t|=1. On any region |1+exp(i phi)|>=c>0, Abel summation (partial sums of powers bounded by 2/c and total variation of w_l exp(lpu) plus its final term <=3e) gives |D_z B|=O_c(A/sqrt N).

Thus the angular maximum L_*(u)=max_theta Re(g+C+B)(R exp(u+i theta)) is (1+o(1)) A/(pM), uniformly for |u|<=ell: evaluate at positive real t for the lower bound and use |(1+t)/2|^M<=exp(M/N) for the upper bound. At EVERY maximizing angle, ((1+t)/2)^M ->1 in C and phi->0 mod 2pi, by the upper bound and the small positive upper contribution of B and g. Hence Re D_z(g+C+B)=(1/2+o(1))A uniformly at those angles, because t/(1+t)->1/2 and the Abel bound applies. The maximum is Lipschitz on the compact window; its a.e. derivative is between the extremal radial derivatives at maximizing angles (compare difference quotients at old/new maximizers, taking convergent subsequences). Integrating,
      L_*(v)-L_*(u)=(1/2+o(1)) A(v-u)                  (2)
uniformly for -ell<=u<v<=ell.

Suppose the final log G differs from g+C+B by o(1) on |z|<=R exp ell (constructed in section 5). Then L(u)=log max|F| on that circle differs from L_*(u) by o(1). Let f(u)=log max_n |a_n| (R exp u)^n. Convexity and local finiteness of the maximum of affine functions give its right slope nu(u), the largest maximizing degree. Cauchy gives f<=L. The absolutely convergent Taylor series gives L(u-tau)<= f(u)-log(1-exp(-tau)). At tau=1/A, (2) bounds L(u)-L(u-tau)=O(1) and yields f(u)=L(u)+O(log A) on |u|<=3ell/4. Sandwich the right slope between left and right secants of length ell/4. Since log A/(A ell)->0, (2) gives nu(u)=(1/2+o(1))A uniformly on |u|<=ell/4. In particular d=nu(0) in [A/3,2A/3] for large j and nu(1/d)<=2d. Also f(0)=(1+o(1)) A/(pM)-O(log A)->infinity by the chosen p. The true maximum term mu=exp f(0) tends to infinity.

At H=1/d, put Z=Im sum_{m>=1} b(mH)g_m R^m exp(i m theta), where g_m are now the ACTUAL final G coefficients. The log step residual r(s)=s^4(2s+3)/(2(1+s)^4(1+2s)) is from the elementary integral of (1-exp(-sx)-b(s)x)^2 exp(-x) on x>=0 (integrate 1,x,x^2 against exponentials; b is the least-squares coefficient). We use 0<=b<=1/2, b<=s, b(s)/s->1 as s->0, 0<=r<=1, r<= (3/2)s^2 b^2. The latter follows by the explicit ratio r/b^2=2s^2(2s+3)/((1+2s)(s+2)^2) <=(3/2)s^2.

By Parseval the older log's contribution to Z has L2 norm o(1) from b<=s and the D_z g bound; the remainder G-(g+C+B) has L2 norm o(1) by b<=1/2 and the disk sup bound. For C+B, the maximum log frequency is pN=o(d), so b(mH)/(mH)->1 uniformly. Their H D_z L2 norms are bounded by the explicit derivative formulas and orthogonality. Therefore
      Z=H Im D_z(C+B)+o_L2(1).
The C part tends to zero in L2 by dominated convergence of |(1+exp(i phi))/2|^(2M-2) under normalized angular integration (p is an integer, so wrapping preserves that measure). The B part has squared imaginary mean
      (2H^2 A^2/N) sum w_l^2 ->8/3,
since sum w_l^2=N(2N+1)/(6(N+1)). Off any fixed arc about phi=pi it tends uniformly to zero by the Abel estimate. Those arcs can have arbitrarily small normalized measure, so Z->0 in measure and its clipped pressure tends to zero despite positive limiting variance. On -ell/4<=u<=0, with H fixed, the factors exp(lpu) stay in [exp(-1/4),1], yielding a uniform positive lower bound on the variance, and the same concentration estimates. This is only a shrinking interval.

The full nonlinear residual equals (1/2) sum_{m>=1} |g_m|^2 R^(2m) r(mH), by orthogonality and the above Laplace integral; the exchange follows from absolute convergence of the logarithm's entire Taylor series on R and domination by a constant times (1+x)^2 exp(-x). The old and current polynomials contribute o(1), since their frequencies are o(d), r<= (3/2)(mH)^2 b^2, and their predictor L2 norm is bounded. The small log remainder contributes o(1) by r<=1 and Parseval. The residual is a squared norm of a linear map, so the L2 triangle inequality handles overlap. The inequality |exp(i a)-exp(i b)|<=|a-b| and exact integration of 1-cos(xZ) against exp(-x), equal to Z^2/(1+Z^2), yield the vanishing all-step phase defect. This argument has no support-density premise.

## 4. Actual cyclic second moments and simultaneous geometric mean

For actual d as above let K0=ceil(4d log d) and choose the lock K>=ceil(8 A log A), so K0<=K for all late stages. By (1) the number k0 of occupied indices <=K0 is O((L+1) sqrt(p) log p), with an absolute implicit constant since d~p^(3/2)/2. For a pair of distinct occupied indices n,m, their positive difference is <=K0. If a modulus q in [d,2d] causes a collision, q divides that difference and the integer multiplier (n-m)/q in absolute value belongs to [1,floor(K0/d)]. A given positive multiplier determines at most one q. Consequently the number of collision moduli is <=floor(K0/d) binom(k0,2). Dividing by d bounds their fraction by O((L+1)^2 (log p)^3/sqrt p)=o(1) by construction. No statistical independence. This is a stronger local obstruction than a weighted generic-energy bound alone.

Put P0(z)=sum_{n<=K0} a_n z^n and T=F-P0. Convexity and actual regularity give f(H)-f(0)<=2, so for every n,
      |a_n| R^n/mu <=exp(3-n/d).
Summing the true tail geometrically,
      sup_{|z|=R}|T(z)|/mu <= exp(3-K0/d)/(1-exp(-1/d))
                           <= e^3(1+d)d^(-4)=:tau_d ->0.    (3)
Use 1/(1-exp(-x))<=1+1/x. This passage is uniform, not an assumption that the locked finite jet controls the whole function.

For a finite polynomial Q and angle theta write E_q(Q,theta)=q^(-1) sum_l |Q(R exp(i(theta+2pi l/q)))|^2. Exact roots-of-unity orthogonality gives
      E_q(P0,theta)-E(P0)
        = sum_{n!=m, q|(n-m)} a_n conj(a_m) R^(n+m) exp(i(n-m)theta),
where E denotes the continuous squared angular norm. At good moduli this is zero for EVERY theta. Triangle inequalities for the two L2 norms and (3) then give |sqrt(E_q(F,theta)/E(F))-1|<=2 tau_d, since sqrt(E(F))>=mu. Thus relative energy convergence is uniform over all good q and theta.

In fact the weighted average over every q is small, with theta free to vary independently at each q: sum_q sup_theta |E_q(P0,theta)-E(P0)| <= floor(K0/d) (sum_{n<=K0}|a_n| R^n)^2 <= floor(K0/d) k0 E(P0). Divide by (d+1) E(F). This is O((L+1)(log p)^2/p)=o(1). It also bounds the average of sup_theta E_q(P0,theta)/E(F) by 1+o(1). From (3) the normalized change of squared energy on any grid is at most 2 tau_d sqrt(E_q(P0,theta)/E(F))+tau_d^2. Average and apply Cauchy-Schwarz; the continuous energy change is bounded the same way. This proves the stated averaged sup relative error.

For every q>=d the polynomial log g+C+B has degree <d for late stages, and constant zero, so its cyclic average is identically zero by the same roots-of-unity identity. The true log remainder is o(1) uniformly on the disk, hence every grid mean log|F|=Re G is o(1), uniformly in q, theta. Simultaneously E(F)>=mu^2->infinity. Thus small cyclic log aliases, generic actual Taylor energy, severe arithmetic-geometric mean disparity, exact local prefix sparsity and concentrated logarithmic variance can all occur on the SAME regular circles. This is not merely a counterexample to an inequality on finite arrays.

## 5. Infinite construction, precise quantifiers and dense recovery

Start G_0=z, D_0=1, Q_0=1. At stage j choose R_j>2Q_prev (also R_j>j), and L_j as in section 2 using eps_j. Then choose p=s^2,A=s^3 as in section 3, after all earlier parameters have been fixed. Take Q_j=R_j exp(ell)<=2R_j and K>=max(L,ceil(8 A log A), Phi_j(ceil A)), a finite integer. Form G^*=g+h_K+C+B. The first jet is preserved. Uniformly on Q_prev, the h_K term and C+B change total by <eps_j/2. To deliberately preserve dense recovery outside the horizon, choose J=(j+2)K and add a finite polynomial D supported in degrees K+1 through J such that every corresponding Taylor coefficient of exp(G^*+D) is nonzero. Do this successively: the coefficient at degree n depends affinely with slope exp(G^*(0))=1 on the newly added degree-n logarithm coefficient, so one can avoid a single forbidden value while choosing arbitrarily small magnitude. Require total sup of D on Q_j <=eps_j/4, e.g. by choosing each monomial norm <=eps_j/(4J). Set G_j=G^*+D, new lock D_j=J. This retains the exact residue mask through K and ensures dense recovery only AFTER K.

The increments are bounded by eps_j on the preceding increasing compact disks. Their sum converges uniformly on each compact disk to an entire G, by the Cauchy integral formula (uniform convergence on a larger disk implies convergence of derivatives on smaller disks). At Q_j the later increments total <=sum_{l>j} eps_l ->0. Also h_K and D on Q_j have norm O(eps_j), independent of K. Thus all estimates in sections 3–4 apply to the final F, and its Taylor coefficients through every lock D_j remain exact by Cauchy's formula. In particular F(0)=F'(0)=1. For all integer x in [ceil(d/j), Phi_j(d)], the chosen K covers x (d<=A and Phi_j nondecreasing), and (1), (L+1)/p<=1/j, d/j>=A/(3j)>=j(L+1) give the uniform bound 2/j. This also proves lower support density zero. At the dense endpoint J, the occupied fraction is at least (J-K)/(J+1)->1. Thus upper density is one, as explicitly disclosed. No passage from this arbitrarily long FINITE horizon to the global upper-density hypothesis is justified.

## 6. Evidence and residual target

Finite replay uses exact integers: formal exponential jets in exponential-generating-function normalization, inversion by the triangular recurrence to implement the locked log, exact residue-box and comparable-modulus incidence checks, and exact discrete energy through residue sums. These are regressions for the finite core, not certification of the analytic construction. Lean candidates cover the finite radix/box bounds, with strict exact-head warning-as-error and named transitive standard-axiom audit. Local lean and lake unavailable (command -v checked). No new analytic kernel certification.

Next concentration target: use the SAME hypothetical F's upper support-density constraint over ALL sufficiently large cutoffs, to forbid dense recovery between successive local sparse phases or derive a quantitative fixed-length radial transport. Any proof extracting positive clipped pressure solely from the local regularity, support horizon counts, or simultaneous generic cyclic moments above is false. This obstruction does not rule out a proof using global growth restrictions or a nonlocal joint Hankel/repair constraint, nor does it show fixed-length radial-average variance. The full #517 remains open. No external search, GRH premise, priority claim, merge, submission or upstream solved-status change.
