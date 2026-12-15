# Multimode unbounded pressure by finite Fourier superlevel masks

**WRITTEN supporting theorem; unrestricted Erdős 517 remains open.** This extends the bounded-amplitude shared budget of #116 and the single-mode unbounded budget of #120. It proves a single aggregate large-amplitude test for several compatible moduli. It does not supply the simultaneous logarithmic-pressure/prediction-budget extraction.

## 1. Specification and backward ledger

Canonical Svyable/formal-conjectures AGENTS.md read on main, blob 19f84f57875843da5acdab4b03d264e073ba605c. Exact FormalConjectures/ErdosProblems/517.lean on main, blob 41f277cb76d31a525d257cbb79e27149207ec11a. This branch starts at 63694ece9ec11d2afb2df712e711b5bdfb64c859 (main, checked identical before branch creation). Read own README, NOTES, Biernacki and RootEscape interfaces, current branch inventory, #103–105, #108, #113–120 summaries, and full #115, #116 and #120 proof text. Direct probes #121–125 were absent. No local repository AGENTS.md (404). Own #120 arithmetic workflow 49449534566 and ordinary Lean workflow 49449534440 returned completed success; these do not certify the written analytic proof. No external search or claims used.

Apex: for strictly increasing natural exponents n_k with n_k/k -> infinity, nonzero complex coefficients a_k, and HasSum (a_k z^(n_k)) (f z) for all complex z, every complex fiber of f is infinite. The written equivalent target is to exclude nonpolynomial entire F=P exp G, with P a nonzero polynomial, G entire, whose actual Taylor support has zero upper density. Indeed the series converges absolutely locally by bounding terms at a larger radius; subtraction of a value changes at most the constant coefficient. Remove the finite zero divisor with multiplicity and integrate the entire logarithmic derivative of the quotient. Conversely enumerate the infinite zero-density Taylor support of such an F. The equivalence is not newly kernel-certified here.

Backward ledger, ranked by leverage:
1. Global finite-fiber contradiction under actual upper-density zero.
2. On the same radii and prediction lengths, force a pressure larger than a separately justified upper budget for A_J. This remains open.
3. Obtain a single shared pressure inequality for multiple logarithmic frequencies at arbitrarily large amplitudes, without assuming the angles independent. #116 has a quadratic test with an amplitude cap; #120 has unbounded single-mode pressure. Resolve the finite Fourier joint-superlevel bridge in this cycle.

This is a supporting theorem for (3), not a certified reduction of the entire conjecture to an established result.

## 2. Definitions and exact Fourier compression

Fix r>0 and J>=1. As in #115/#116, let Phi be the isometry onto the span of the actual shifted Taylor columns of F(rw) in normalized circle L². These columns are linearly independent, because a nonzero analytic F cannot annihilate a nonzero polynomial. Let U be the nonzero actual row set through cutoff N, s=|U|, and eta the sum of tail-row leverage. Each row leverage is ||Phi* e_i||² and their total is J by the isometry identity.

Choose an integer tuple p=(p_1,...,p_k), p_j>0, and integer L>=1. Define
    B_L = {b in Z^k: |b_j|<=L for all j, b!=0},
    M_L = |B_L| = (2L+1)^k-1.
Require b·p!=0 for every b in B_L (bounded-relation exclusion). In particular the p_j are distinct. Remove every row i in U having a distinct row j in U with i-j=b·p for some b in B_L. Let R be projection on the remaining rows, tau=tr(Phi*(I-R)Phi), delta=tau/J. This is a larger mask than #116's first/second-power mask; it excludes bounded nonzero integer relations as well as collisions.

For arbitrary real phases phi_j and 0<epsilon<=1/2 put
    x_j(theta)=(1+cos(p_j theta-phi_j))/2,
    Q(theta)=prod_j x_j(theta)^L,
    E={theta: all x_j(theta)>=1-epsilon},
    c=(binom(2L,L)/4^L)^k,
    beta=(1-epsilon)^L.
The Laurent expansion of x_j has coefficients 1/2, exp(±i phi_j)/4 at frequencies 0, ±p_j. Its L-th power has central coefficient binom(2L,L)/4^L: expand ((1+u)(1+u^(-1))/4)^L for u=exp(i(p_j theta-phi_j)). Noncentral frequencies are b_j p_j, |b_j|<=L. The bounded-relation exclusion implies the constant coefficient of the product Q is exactly c, independent of phases. Its other frequencies lie in the collision mask. Thus
    R Q R = c R.                                                 (1)
This is exact compression, not an assertion that p_j theta are independent Haar angles.

Pointwise 0<=Q<=1 and off E at least one factor x_j^L<=beta. Therefore 1_E >= Q-beta and
    R 1_E R >= alpha R,  alpha=c-beta.                            (2)
Select L with beta<=c/2, so alpha>=c/2>0. This proves that the common near-max event has nontrivial compression on the good-row span, without a simultaneous-arc measure assumption or an infinite Fourier approximation.

An explicit sufficient cutoff is L=ceil(16 k²/epsilon²). Indeed the central binomial coefficient is the largest of the 2L+1 binomial coefficients whose sum is 4^L, hence c>=(2L+1)^(-k). The elementary inequality log(1+x)<=sqrt(x) follows by integrating 1/(1+x)<=1/(2sqrt(x)) for x>0. Thus epsilon L>=4k sqrt(L)>=k log(2L+1)+log 2. Since (1-epsilon)^L<=exp(-epsilon L), beta<=c/2. A smaller exact L may be chosen by checking 2 beta<=c.

## 3. Amplitude-uniform simultaneous pressure

Let t_j>=0, T=sum_j t_j>0, and X=2 sum_j t_j cos(p_j theta-phi_j). On E, X>=2(1-2epsilon)T and everywhere X>=-2T. Define the positive matrix K=Phi* exp(X) Phi. We prove
    0 <= 2JT-log det K
       <= 4epsilon JT + 64 T tau/alpha + J log(4/alpha).          (3)

Here is the spectral count, explicitly adapted from #120. Set B=Phi* 1_E Phi, an ordinary positive contraction. For an orthonormal eigenbasis u_i of B set a_i=||(I-R)Phi u_i||², so sum a_i=tau. Multiplication by 1_E is an orthogonal projection in L². By (2) and the reverse triangle inequality,
    sqrt(lambda_i(B)) >= (sqrt(alpha(1-a_i))-sqrt(a_i))_+.
If a_i<=alpha/16, since 0<alpha<=1, this is at least sqrt(alpha)/2. Thus the number m of eigenvalues strictly below alpha/4 is at most min(J,16 tau/alpha). Set v=exp(-2T), w=exp(2(1-2epsilon)T). Pointwise exp(X)>=v+(w-v)1_E, so
    K >= v I+(w-v)B,
    log det K >= (J-m) log(w alpha/4) + m log v.
Determinant comparison follows by congruence of positive matrices with the inverse square root of the smaller matrix. Dropping the favorable m log(4/alpha), using log(w/v)<=4T, and substituting the bound on m proves (3). The upper bound log det K<=2JT is immediate. No amplitude cap, upper restriction on T relative to delta, or probabilistic independence enters. In particular
    (2JT-log det K)/(2JT)
       <= 2epsilon + 32 delta/alpha + log(4/alpha)/(2T).         (4)
Uniform in all phases and nonnegative amplitudes simultaneously. For moving tuples and masks, epsilon->0, delta/c->0, and log(8/c)/T->0 suffice for convergence of log det K/(2JT) to 1. The last condition is a genuine overhead and is not dropped.

## 4. Single aggregate prediction charge

For F=P exp G at a circle r larger than all root moduli, keep #115's outer normalization H=sum h_n w^n with
    h_n=g_n r^n-conj(sum_(roots alpha_i) alpha_i^n)/(n r^n).
Its normalized boundary modulus is proportional to the actual F, so the actual angular determinant law is unchanged by the normalization. Write Q_D(H)=sum n|h_n|², A_J=Q_D-log D_J(H). Use the existing written determinant envelope log D_J(H)<=Q_D(H) of #103/#104, also at H+V. This is a retained written dependency, not a newly checked Lean theorem.

For an analytic polynomial tilt V=-sum_j t_j phase(h_(p_j)) w^(p_j) (an arbitrary unit phase when h_(p_j)=0), determinant expansion and Fubini give
    log D_J(H+V)-log D_J(H)=log det(Phi* exp(2 Re V) Phi).
For completeness the normalized angular density is the squared determinant of the J orthonormal column functions divided by J!, and integrating its product of J weights gives the compressed Gram determinant by expanding both determinants. The Dirichlet square has no cross terms because the p_j are distinct. Consequently
    A_J >= sum_j (2 p_j |h_(p_j)| t_j-p_j t_j²) + log det K.
The sign of V merely changes the arbitrary phases in section 3. Choose t_j=|h_(p_j)|+J/p_j. Substitution in (3) gives the shared budget
    A_J >= sum_j p_j (|h_(p_j)|+J/p_j)²
               -4epsilon JT -64 T tau/alpha -J log(4/alpha).     (5)
Unlike adding individual single-modulus lower bounds, (5) uses only one determinant and one A_J. The cross terms in the finite Fourier mask are included. The charge is simultaneously additive across the distinct tested logarithmic modes. If (4)'s convergence hypotheses hold, the error is o(JT). No existence of a sufficiently large charge on the good tuples has been proved.

## 5. Deterministic comparable-modulus extraction

Enumerate tuples over [d,2d-1]^k. For any fixed b in B_L and any fixed integer m, there are at most d^(k-1) tuples solving b·p=m: fix all coordinates except one with b_j!=0. Hence the fraction of relation-bad tuples is <=M_L/d. For each fixed row i, the fraction on which it is removed by a distinct row j is <=(s-1)M_L/d, by union bound. Define tau for all tuples by removing nonzero collision frequencies even on relation-bad tuples. Weight the row estimate by leverage and add the tail:
    mean(delta) <= eta/J+(s-1)M_L/d.                            (6)
For any u>0 the fraction failing either relation exclusion or delta<=u is at most
    M_L/d + [eta/J+(s-1)M_L/d]/u.                             (7)
This is deterministic incidence, not independence of Taylor coefficients, moduli, or angles.

Now assume actual Taylor support of nonpolynomial F has global zero upper density. Fix arbitrary preassigned stage sequences J_l,k_l>=1 and epsilon_l in (0,1/2] tending to zero. Choose L_l by section 2 and c_l accordingly, u_l=epsilon_l c_l. We give an actual-gap extraction retaining the finite polynomial divisor.

For fixed stage l choose consecutive supported degrees n0<n1, cutoff N=n0+J_l-1, row gap g=n1-N>0 and d=ceil((N+1)/2). Arbitrarily large gaps beyond any cutoff follow from global zero upper density (bounded gaps eventually would force positive lower density). The number of rows s<=J_l times the number of supported degrees through N, so for fixed stage parameters choose n0 sufficiently large that M_L/d<=epsilon_l/2 and (s-1)M_L/d<=epsilon_l² c_l/4. This uses global sparsity at all large cutoffs, not a lower-density subsequence.

Use the actual prefix and tail Gram matrices B_R,E_R on radius R. The prefix is positive definite by the triangular minor at rows n0,...,n0+J_l-1. The tail is positive definite because a nonzero polynomial times a nonpolynomial entire function cannot be polynomial: otherwise the function is rational entire, hence polynomial by division and removal of poles. Let lambda(R) be the largest generalized odds E_R/B_R. Scaling rows across the gap yields lambda(R')>=(R'/R)^(2g)lambda(R) for R'>R. It is continuous positive; the inequality gives both limits at zero and infinity and a unique crossing lambda(R_l)=1. At any fixed radius l+1 the tail Gram tends to zero and prefix tends to the full positive Gram as cutoff increases; require lambda(l+1)<1, so R_l>l+1. Retreat to r_l=R_l exp(-1/sqrt(g)). Prefix/tail scaling bounds eta/J_l<=exp(-2 sqrt(g)). Take the gap sufficiently large that this is <=epsilon_l² c_l/4, and g->infinity. Then r_l->infinity; for finite divisors these radii are exterior eventually. Equations (6)-(7) give all but at most epsilon_l of the comparable tuples simultaneously relation-free and delta<=epsilon_l c_l. At these tuples (5) applies for every amplitude vector and phase choice. If T/log(8/c_l)->infinity there, the aggregate error is o(J_l T).

This proves joint large-amplitude recovery at cofinal actual sparse-gap circles for arbitrary preassigned J_l,k_l. It does not permit choosing J_l,k_l after the radius and does not force T/log(8/c_l) to diverge. The high-order mask can be extremely expensive when k grows; its exact cost is kept, not hidden in an asymptotic constant.

## 6. Falsifiers and controls

(a) Bounded-relation exclusion is genuinely necessary beyond the collision mask. For p and 2p, oppositely phased equal tilts have cos(theta)-cos(2theta)=1+x-2x², x=cos(theta), maximum 9/8 (subtract from 9/8 to obtain 2(x-1/4)²). Thus log det K<=9 JT/8 when T=2t for these equal amplitudes, strictly below 2JT. Even for comparable moduli take p_1=2q,p_2=3q and phases giving cos(2q theta)+sin(3q theta). If cos(2q theta)<7/8 their sum is <=15/8. Otherwise |sin(q theta)|<=1/4, so |sin(3q theta)|<=3/4+1/16 and the sum is <=29/16<15/8. Thus for equal tilts t, log det K<=15 Jt/4, versus 4Jt. These moduli are in [2q,4q-1] and have the relation (3,-2). For genuine zero-free entire F=exp(a w^q), a>0 small, J<q, cutoff N=J-1, all nonzero mask frequencies are multiples of q so no distinct prefix rows collide. The shift columns have disjoint residues modulo q and eta/J=1-1/I(a), I(a)=sum a^(2n)/(n!)², tends to zero as a->0. The blank interval through q-1 can be arbitrarily long. The relation exclusion cannot be silently replaced by small removed leverage. Each such entire model has support density 1/q, not Fabry.

(b) Concentrated countercontrol to the missing pressure extraction: F=exp(A w^q) with A arbitrarily large and J<q. Successive squared Taylor weight ratios A²/(n+1)² show concentration near n/A=1 (geometric tail comparison outside any fixed relative band). Choose N=Kq+J-1 with K sufficiently large that eta/J is as small as desired by convergence of I(A). Choose d>N and much larger than (s-1)M_L; (7) supplies compatible tuples with arbitrarily small delta. Yet every h_(p_j)=0 there, hence the optimizer has T=sum J/p_j<=kJ/d, arbitrarily small by enlarging d. Good high-order recovery, concentrated energy, and arbitrary blank windows do not force logarithmic pressure at the chosen modes. No globally zero-density example is produced. The fixed-function sparse-horizon examples in #105/#108 retain their deliberate dense recovery; nothing here converts them to counterexamples.

(c) Boundary cases: k=1 gives the one-mode superlevel mechanism; epsilon=1/2 gives w=1>=v and the same estimate. T=0 is exact K=I and is excluded only from normalization by T. The mask is uniform in phase; no positivity of F's Taylor coefficients is assumed.

## 7. Verification and disposition

Exact BigInt finite replay check.js was executed on this run: 7,251 tuples, 6,501 relation-free tuples and central coefficients, 22,684 scalar compression entries, 14 weighted incidence comparisons, 290,700 rational pointwise polynomial-minorant checks, 16 cutoff comparisons, 129 exact incompatible-phase polynomial checks. The initial execution reached the output line but the sandbox has no console; the corrected executable returned the counts above. Replay with node research/multimode-unbounded-superlevel-517/check.js. Dedicated exact-head arithmetic CI uses the same pinned checkout as #120. These tests are not an analytic proof or an infinite-function certificate. The analytic limit argument and dependency on the written determinant envelope are explicit above. No local Lean/Lake executable, no changed Lean declaration or new transitive axiom audit; no independent kernel replay. No external literature, GRH premise, submission, contact, merge or mathematical priority claim.

Residual flip: for globally sparse F=P exp G, prove that the good tuple family carries a large enough actual logarithmic charge (5) to beat a separately controlled A_J at the same circle, or establish a global summable contradiction. Large amplitude can now be handled jointly, with explicit bounded-relation/phase-overhead cost, but alignment is not proved. The unrestricted problem remains open.
