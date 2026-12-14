# Concentration at actual regular maximum-term cutoffs

**WRITTEN obstruction to a proposed extraction lemma; unrestricted Erdős 517 remains open.** December 13–14, 2026.

## Scan, specification, gap ledger

Read canonical Svyable/formal-conjectures main AGENTS.md blob 0e9ed03d43828254182649b4f99e02c3832305dd, exact FormalConjectures/ErdosProblems/517.lean blob 41f277cb76d31a525d257cbb79e27149207ec11a and FormalConjecturesForMathlib/Analysis/HasGaps.lean blob 9e417ea87f7cc04b88e7e509d35db0f19eba90fb. Own PR inventory through #96; read #94 and #96 proofs, reviewed #87–95 and #6/#13/#38/#61–74. #96 ordinary CI 49214629606 succeeded, dedicated 49214629773 failed (not certified). No external sources.

Apex: strictly increasing natural exponents n_k with real n_k/k tending to infinity, all a_k nonzero, and HasSum (a_k z^(n_k)) (f z) for every complex z imply every complex fiber infinite. Existing written reduction: subtract a finite-fiber value, remove initial monomial, normalize constant, factor the finitely many remaining zeros into P and integrate the logarithmic derivative of the zero-free quotient. Exclude nonpolynomial entire F=P exp G with zero upper Taylor-support density. This reduction is not newly kernel-certified.

Ranked gaps: (1) positive upper density of the same hypothetical finite-fiber F; (2) derive a nonconcentrated logarithmic marginal or charge concentration to support at comparable cutoffs; (3) test whether the actual central-index normalization and the regular-radius condition automatically rule out concentration. Attack (3) from the counterexample side. #96 constructs variance with vanishing clipped pressure and nonlinear residual, but its step and radii are not tied to the central index. Here we explicitly calibrate the actual maximum-term index with a narrow positive log bump, while an independently shaped negative Fejer log block carries the variance. The construction rules out a stronger extraction shortcut at actual regular cutoffs of ONE fixed entire function. It does not falsify extraction under zero upper density; dense recovery is deliberately retained. No external literature or GRH premise.

## 1. Polynomial log model with central calibration

Take integers N tending to infinity and M tending to infinity with M/sqrt(N) tending to zero (e.g. N=(j+2)^8, M=j+2). Let p>=1 be an integer, R>0, A>0. Write t=(z/R)^p. Define two polynomial logarithm increments:
    C(z)= A/(p M) [((1+t)/2)^M-2^(-M)],
    B(z)= -2 A/(p sqrt(N)) sum_(l=1)^N (1-l/(N+1)) (-t)^l/l.
Both have no coefficients below degree p. Set w_l=1-l/(N+1). With D=z d/dz,
    D C=A t/2 ((1+t)/2)^(M-1),
    D B=-2 A/sqrt(N) sum_(l=1)^N w_l (-t)^l.                (1)
The different signs and frequency profiles matter. C calibrates the positive radial derivative of the maximal real part, whereas B can have a much larger negative derivative in a tiny angular region. We keep the full polynomials.

Put u=log(|z|/R), phi=p arg z (mod 2pi), and ell=1/(pN). Uniformly for |u|<=ell the following estimates hold, with numerical constants independent of p,A,R:
    sup_phi Re B <= O(A/(p sqrt N)),
    |B(R exp u)| <= O(A/(p sqrt N)),                     (2)
where the second bound is at positive real z. For the first bound on |t|<=1, use the nonnegative trigonometric polynomial
    K_N(phi)= |sum_(l=0)^N exp(i l phi)|^2/(N+1)
            =1+2 sum_(l=1)^N w_l cos(l phi).
It has mean one by orthogonality. For 0<=r<1, the convolution of K_N with -log|1-r exp(i phi)| has value sum w_l r^l cos(l phi)/l, by expanding the absolutely convergent log series and integrating the finite K_N. Since -log|1-r exp(i phi)|>=-log 2, the convolution is >=-log 2. Pass to r=1 by continuity of the finite sum. Apply at -t to bound Re B above. For |u|<=ell but |t|>1, compare to |t|=1 by integrating the derivative in (1) along log radius; |D B|<=2e A sqrt N throughout the window, so the increase is at most 2e A/(p sqrt N). At positive t with |t|<=1, the alternating sum at -t is bounded in magnitude by its first term, as w_l |t|^l/l decreases. The same radial increment estimate gives the second bound for |t|>1. This proves (2).

For |phi|<=1 (using the representative in [-pi,pi]), the denominator |1+exp(i phi)| is bounded below by a positive absolute constant. Abel summation against the powers of -exp(i phi) gives
    |D B| <= O(A/sqrt N) throughout this angular region. (3)
Indeed the partial sums of powers of a unit complex number zeta!=1 have modulus <=2/|1-zeta|. The total variation of w_l exp(l p u), plus its last value, is <=3e on the window: use the product difference inequality, sum the monotone decrements of w_l (<=1) and the monotone increments/decrements of exp(lpu) (<=e). The same argument gives the bound O(A/(sqrt N |1+exp(i phi)|)) at any other nonexceptional angle. No stochastic phase hypothesis.

Suppose an older polynomial g is present, satisfying uniformly on |z|<=R exp(ell)
    |g|=o(A/(pM)),  |Dg|=o(A).
In the later construction these errors can be made <= A/(j pM) and A/j respectively; all asymptotics are along the construction. Let
    L_*(u)=max_theta Re(g+C+B)(R exp(u+i theta)).
At positive real z, (2) and the calibration give L_*(u)>=(1-o(1)) A/(pM), since M/N->0 and M/sqrt N->0. For every angle, |(1+t)/2|^M<=exp(M/N)=1+o(1), and (2) bounds the positive log contribution of B. Thus L_*(u)<=(1+o(1)) A/(pM), uniformly on the window. Moreover at EVERY maximizing angle,
    Re ((1+t)/2)^M =1+o(1),
    |((1+t)/2)^M|<=1+o(1).                                (4)
Consequently ((1+t)/2)^M ->1 as a complex number, uniformly over maximizing angles. Those angles have phi->0 modulo 2pi: outside any fixed neighborhood of zero, |(1+exp(i phi))/2| is bounded away from one, and the radial perturbation is O(1/N). By (1), (3), (4) and t/(1+t)->1/2,
    Re D(g+C+B)(R exp(u+i theta))=(1/2+o(1)) A             (5)
at every maximizing angle, uniformly on |u|<=ell. In particular large derivative of B near its negative spike cannot force a false central calibration.

For clarity, (5) controls the slope of L_* without assuming differentiable maximizers. On a compact window the maximum over angles of a smooth function with uniformly bounded derivative is Lipschitz. At a given point its one-sided difference quotient is bounded below by the derivative at a maximizing angle there, and bounded above in the limit by the largest derivative at any maximizing angle there (take a convergent subsequence of maximizers at displaced points and use the fundamental theorem of calculus). The opposite one-sided derivative is handled by swapping endpoints. Equivalently the almost-everywhere derivative of the Lipschitz maximum lies between the minimum and maximum of derivatives at its maximizers. Integrating gives for any u<v in the window
    (1/2-o(1)) A (v-u) <= L_*(v)-L_*(u)
                       <= (1/2+o(1)) A (v-u).              (6)
One can also prove this with elementary difference quotients and a finite partition, using continuity and compactness of the active angles. We use only (6).

## 2. Actual maximum-term normalization and regularity

Suppose now the logarithm of the final entire F=exp G differs from g+C+B by sup <=1 on the whole disk |z|<=R exp(ell), and assume A ell/log A ->infinity with A->infinity. Then L(u)=log M_F(R exp u) differs from L_*(u) by <=1. Define the actual maximum-term envelope
    f(u)=log max_n |a_n| (R exp u)^n
and largest maximizing degree nu(u). The envelope is convex, locally a maximum of finitely many affine functions: the constant term is nonzero and the high-index absolute terms go uniformly to zero on compact radius intervals. It has right derivative nu(u). Cauchy's coefficient estimate gives f<=L. Also, for any tau>0, sum the absolutely convergent Taylor series at the smaller radius to get
    L(u-tau)<= f(u)-log(1-exp(-tau)).
Choose tau=1/A; on the central portion |u|<=3ell/4 this smaller radius stays in the window. From (6) and the uniform difference <=1 we obtain
    L(u)-O(log A)<=f(u)<=L(u).                              (7)
Here constants may be fixed for sufficiently late stages: L(u)-L(u-tau)<= (1/2+o(1)) +2 and 1-exp(-1/A)>=1/(2A) for A>=1 by integrating exp(-s) or elementary estimates.

For |u|<=ell/4, the left and right secant slopes of f over a length ell/4 bound its largest maximizing degree from below and above. Combining (6),(7) yields uniformly
    nu(u)=(1/2+o(1)) A,                                    (8)
since the secant error is O(log A/ell)=o(A). In particular at the actual circle d=nu(0), H=1/d, we have H/ell->0 and
    nu(H)<=2 d
for all sufficiently late stages. Thus these are actual regular cutoffs in precisely the sense used to derive the geometric Taylor energy bound in #96, not merely arbitrary selected scales. Indeed f(H)-f(0)<=2d H=2 and for each m=d+j, comparison at u=H gives
    |a_(d+j)| R^(d+j)/(|a_d| R^d)<=exp(2-j/d).
Summing squares gives E_d^+(R)<=exp(4)/(1-exp(-2/d))<=exp(4)(1+d/2), using exp(x)>=1+x. The same comparison remains valid for u near zero with its own actual d. No assumption on upper support density has entered.

## 3. Full normalized log marginal at the actual cutoff

Use #96's explicitly derived filter b(s)=s(s+2)/(2(1+s)^2), with 0<=b<=1/2, and residual r(s)=s^4(2s+3)/(2(1+s)^4(1+2s)), with 0<=r<=1 and r<= (3/2)s^2 b(s)^2. These follow directly by integrating e^(-x)(1-e^(-s x)-b(s)x)^2, as in #96. At |z|=R set
    Z=Im sum_(m>=1) b(mH) g_m z^m,  H=1/d,
where g_m are the actual entire logarithm coefficients. We will construct a single G for which the older polynomial's derivative divided by A is uniformly o(1) here and the future log perturbation is o(1) in sup on the disk. Assume pN/A->0 as in (8). The finite new polynomial has degree pN (M<=N). On its support b(mH)/(mH)->1 uniformly; by Parseval this replaces the predictor of C+B by H Im D(C+B) with o(1) L2 error, because the latter's L2 norm is bounded by (1) and orthogonality. The old polynomial (degree below p) also has a negligible predictor in L2, using b(s)<=s and the derivative assumption. Future changes contribute o(1) in L2 by Parseval and b<=1/2. Thus
    Z = H Im (D C+D B) + o_L2(1).                           (9)

The calibration contribution tends to zero in L2. By (1) at |t|=1, its squared normalized modulus is bounded by (H A/2)^2 |(1+t)/2|^(2M-2), whose normalized angular mean tends to zero by dominated convergence (away from t=1 the factor is strictly smaller than 1). The integer p makes exactly p revolutions and preserves normalized angular means, even as p varies.

For the negative log block, its imaginary squared mean is
    mean (H Im D B)^2 = (2 H^2 A^2/N) sum_(l=1)^N w_l^2
                      = (2 H^2 A^2/N) N(2N+1)/(6(N+1))
                       -> 8/3.                            (10)
Use the sum of squares of 1,...,N, or its elementary induction. On the complement of any fixed arc around phi=pi, the geometric partial-sum estimate (3) implies H D B->0 uniformly. Such arcs have arbitrarily small normalized angular measure independent of p. Therefore H Im D B->0 in measure. Equations (9)-(10) yield
    mean Z^2 -> 8/3,  Z ->0 in measure,
    mean Z^2/(1+Z^2) ->0.                                  (11)
The last follows by boundedness and a split at any fixed small threshold. The fourth moments cannot stay bounded (apply Cauchy-Schwarz as in #96). This concentration includes the actual central-index normalization H=1/d.

The entire nonlinear marginal residual also vanishes. For any entire G, orthogonality and the elementary Laplace integrals give
    R_full= int_0^infinity exp(-x) mean |Im(G(z)-G(z exp(-Hx)))-x Z|^2 dx
          = (1/2) sum_(m>=1) |g_m|^2 R^(2m) r(mH).
This equality follows first on finite sums; absolute convergence on |z|<=R dominates the error by a constant times (1+x)^2 for each fixed F,R. On the finite current polynomial use r<= (3/2)(pNH)^2 b^2 and bounded predictor L2 norm. On the future log perturbation use r<=1 and its small sup bound. The square-error norm is an L2 norm of a linear operator on G, so the triangle inequality combines the bounds even at overlapping frequencies. Consequently R_full->0. Integrating 1-cos of the linear predictor exactly against exp(-x) gives Z^2/(1+Z^2). The inequality |exp(i a)-exp(i b)|<=|a-b| and the L2 triangle inequality now yield
    int_0^infinity exp(-x) mean [1-cos(Im(G(z)-G(z exp(-Hx))))] dx ->0.
This is the full signed reciprocal-half-series defect averaged over ALL step sizes, not a finite jet or a phase-unwrapping claim.

The same construction gives concentration throughout the short inward interval -ell/4<=u<=0 with H fixed at 1/d: (1) is modified by factors exp(l p u) between exp(-1/4) and 1; hence the negative variance has a uniform positive lower bound (at least exp(-1/2) times the limiting value at zero), while Abel summation still bounds it off the spike. The calibration L2 tends uniformly to zero by the same angular bound and exp(M/N)->1. The other estimates are uniform. This is a statement on a shrinking radial interval; it is not a positive lower bound for the fixed-length weighted t marginal in #96.

## 4. One entire function with all these actual cutoffs and exact blank windows

Start G_0=z, lock through degree 1, compact disk of radius Q_0=1. At stage j choose tolerance eps_j=2^(-j-10), and preserve all earlier locked exponential coefficients. First produce a polynomial g by the following finite repair (as in #96, included explicitly). Let F_prev=exp G_prev. Its nonzero Taylor degrees are unbounded: a nonconstant zero-free entire function cannot be a polynomial (fundamental theorem of algebra), and the first derivative remains 1. Choose a supported d0 larger than the previous lock, arbitrarily large. The Taylor section T_d0 of F_prev tends uniformly to F_prev on |z|<=2Q_prev and their ratio tends uniformly to one, since F_prev has positive minimum modulus there. Define log(T_d0/F_prev) by the absolutely convergent log(1+w) expansion, with sup as small as desired and Taylor order >=d0+1. Truncate that correction through K=(j+2)d0 and add to G_prev. On Q_prev its norm is at most twice the correction's sup on 2Q_prev by Cauchy's estimates and a geometric sum, independently of K. Choose d0 large enough for norm <=eps_j/3. The exponential now agrees with T_d0 through K by the analytic log/exp jet identities, preserving d0 and setting every coefficient in (d0,K] to zero. Next ensure every exponential coefficient in (K,L] with L=(j+2)K is nonzero by choosing successive arbitrarily small perturbations of each corresponding logarithm coefficient. Its dependence on the newest coefficient is affine with slope exp G(0)=1; avoid just one value at each step. The finite changes can total <=eps_j/3 in sup on Q_prev, preserving the entire earlier jet. Lock through L. Call the resulting polynomial g and J=max(deg g,L,1).

Set N=(j+2)^8, M=j+2, p=J+3, and choose R>2 Q_prev tending to infinity, A=R^(J+1). With C,B from section 1, their sup on Q_prev tends to zero as R->infinity for fixed stage parameters: each of their finitely many coefficients contains the factor A R^(-p l), l>=1, and p>J+1. Choose R sufficiently large that their total norm there is <=eps_j/3. Also on R exp(ell), where ell=1/(pN) is fixed at this stage, the older polynomial and its derivative are O_j(R^J), so their ratios required in section 1 can be made <=1/j (with 1/j harmless for the first stage). Require additionally A ell/log A>=j and pN/A<=1/j. Set G_j=g+C+B and Q_j=R exp(ell)>Q_prev. This leaves the lock exact because all new degrees are >=p>L.

The sum of polynomial increments converges uniformly on every compact disk to an entire G, by the summable bound eps_j on the preceding increasing disks (Cauchy's integral formula also gives derivative/jet convergence on smaller disks). At each selected circle R_j and entire disk Q_j, future logarithm changes have sup <=sum_(l>j) eps_l ->0. The exponential's locked coefficients persist exactly by uniform convergence and Cauchy's formula. F(0)=F'(0)=1. Its lower support density is zero by the lock at K, since there are at most d0+1 coefficients through K. Its upper support density is one by the dense block through L. Thus F is a single nonconstant zero-free entire control, NOT a Fabry counterexample. Equations (8)-(11), the all-step residual and defect conclusions, and regularity hold for its ACTUAL maximum-term indices, not indices of approximating Taylor polynomials.

## 5. Certification and residual target

The finite checker verifies exact rational Fejer weights and sums, calibration binomial derivative, Abel bounds' discrete total variation input, moment scaling, and the filter residual; the analytic maxima, entire construction, and limiting concentration are written only. Lean candidates cover elementary finite-core scalar bounds; no local lean/lake available (command -v checked). A dedicated warnings-fatal exact-head workflow and transitive axiom audit are required; the previous ordinary workflow does not certify this branch. No solved-status change or submission.

Concentrate next: a proof cannot extract nonconcentration from finite fibers, actual regular maximum-term normalization, nonvanishing second moment, and negligible full marginal residual alone, even jointly on one entire function. The remaining gap is a genuinely support-sensitive charge on angular concentration (or a different defect lower bound), using zero UPPER density and simultaneous nested truncations. The example does not show that a globally zero-density F can realize this profile. In particular neither the original conjecture nor its Fejer variant is contradicted. No claim of a new solution, priority, external research, merge or publication.
