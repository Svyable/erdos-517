# Prediction determinant, exact support-gap charges, and reciprocal recovery

**WRITTEN supporting theorem and obstruction; not a resolution of unrestricted #517, not kernel-certified.**

## 0. Scan, pinned specification, and dependency ledger

Canonical Svyable/formal-conjectures AGENTS.md on main: blob 0e9ed03d43828254182649b4f99e02c3832305dd. Exact FC 517 source: blob 41f277cb76d31a525d257cbb79e27149207ec11a. Own Challenge.lean: blob a8f5f31c4ca8ac8cf3e0569374ecec127e31af83; its HasFabryGaps is strict monotonicity and n(k)/k -> infinity. Own main: a2bccde5e47c13dd6e01292c54613df8a19fee38. Own root AGENTS.md returned 404; canonical file read successfully. Read own README, NOTES, recent PR inventory through #102, and #102 proof at 19330070d8657da959f39be207db5c4938409631. Scoped own-PR inventory for prediction and Toeplitz found no matches; Mahler inventory shows earlier elimination, root escape and clipped Jensen work. #102 exact-head finite workflow 49268448662 and ordinary Lean workflow 49268448750 both returned success; neither certifies its analytic proof. No external search, GRH assumption, or mathematical-priority claim.

Apex: for strictly increasing natural exponents n_k with n_k/k -> infinity, nonzero a_k, and a series summing to f(z) for every complex z, each complex fiber is infinite. Entire local absolute convergence follows by bounding the terms at a larger positive radius and using n_k >= k. A finite fiber gives nonpolynomial F=f-w of global zero upper Taylor-support density (only degree zero changes). Dividing by the polynomial P of its finitely many zeros with multiplicity gives a zero-free entire function; integrating its logarithmic derivative on the plane gives F=P exp G, G entire. Conversely such a nonpolynomial F with zero upper support density disproves the apex at zero by enumerating its actual support. This is the existing written reduction, not a new certified Lean implication.

Backward ledger: forbid F=P exp G with zero upper support density; (i) transport actual Taylor-support geometry to logarithmic defect, (ii) charge the defect to actual recovery across successive scales, (iii) obtain a contradiction with global density or construct an actual entire counterexample. #102 gives lower bounds on Q_plus from reflected near-unit singular modes. This cycle attacks (i) and the finite/infinite interface of (ii): prove an exact determinant representation using prediction minima of the actual function, a positive all-gap charge, and explicit upper bounds for the truncation errors. This is a different bridge from reflected near-unit counts. The remaining global upper/summability estimate in (ii)-(iii) is open. No quantitative Borel residue return, finite-jet-to-entire shortcut, independence, or lower-density substitution is used.

## 1. Outer normalization that retains the original support in every Gram

Fix r larger than the moduli of all roots alpha of P (any r>0 if P constant). Write m=deg P, s_n=sum alpha^n, G(z)=sum g_n z^n. Set
    c_r=|leadingCoeff(P)| r^m exp(Re G(0)) >0,
    f(w)=F(rw)/c_r,
    H(w)=sum_(n>=1) h_n w^n,
    h_n=g_n r^n-conj(s_n)/(n r^n),
    O(w)=exp H(w).
Then |O|=|f| on the unit circle and O(0)=1. Indeed factor P(rw)=leadingCoeff(P) r^m w^m product(1-alpha/(rw)); the real part of the convergent logarithm of the product is Re sum -conj(s_n)w^n/(n r^n). The series H is analytic on a neighborhood of the closed disk (indeed any |w|<r/max|alpha| if max|alpha|>0). The same is true of O and V=1/O, with constant term one. If m=0, f differs from O by a constant phase, and the Taylor coefficients of O are those of F(rw)/F(0). In general do not replace the actual Taylor support by that of O: every Gram below can be computed using f, because the circle moduli agree pointwise.

Use normalized circle L2. Let A_n be the Taylor coefficients of f, E=sum |A_n|^2, and define
    D_J=det Gram(f,w f,...,w^(J-1) f), D_0=1,
    e_j=min_{p polynomial, deg p<=j, p(0)=1} ||f p||_2^2.
The Gram is positive definite since f is nonzero and a polynomial cannot vanish on a circle arc unless zero. By subtracting the projection of f on span(w f,...,w^j f), the Gram determinant gives e_j=D_(j+1)/D_j. The minimizer exists by finite positive definiteness. The same minimization uses O; analytic O p has constant 1, so Parseval gives e_j>=1. Nested spaces give e_(j+1)<=e_j, and e_0=E.

The following equality is the essential bridge:
    Q_out(r):=sum_(n>=1) n|h_n|^2 = sum_(j>=0) log e_j
             = lim_(J->infinity) log D_J.                  (1)
We prove it directly; no external determinant limit theorem is invoked.

## 2. Graph factorization and trace-log proof of (1)

Write O=sum a_n w^n, V=sum v_n w^n. Use H_- (strictly negative frequencies), H_+ (nonnegative frequencies), with orthogonal projections P_-, P_+. The operator B=P_- M_O|H_- is invertible with inverse P_- M_V|H_-: inserting a P_+ between the analytic multipliers cannot produce negative frequencies, so the two products are identities. The subspace M_O H_- is consequently the graph of the operator R=P_+ M_O B^(-1):H_-->H_+ in the splitting H_- plus H_+. With basis w^(-s), s>=1, in H_-, and w^k, k>=0, in H_+, its entries are
    R_(k,s)=sum_(m=0)^(s-1) a_(k+s-m) v_m
           =-sum_(m=s)^(k+s) a_(k+s-m) v_m.              (2)
The second equality follows from OV=1 at coefficient k+s>=1. Thus its s-th column is -O times the analytic shifted reciprocal tail sum_(l>=0) v_(s+l) w^l, and
    ||R e_s||^2 <= ||O||_infty^2 sum_(n>=s)|v_n|^2.
Summation proves R Hilbert-Schmidt, since V is analytic beyond the circle. The negative projection of O w^(-s), 1<=s<=J, belongs to the span of the first J negative basis vectors and the corresponding matrix of B is triangular with diagonal one. Change coordinates by its inverse; the determinant is unchanged. Hence exactly
    D_J=det(I_J+(R|_{H_{-,J}})^*(R|_{H_{-,J}})).         (3)
Multiplication by w^J identifies the original Gram with the Gram of O w^(-s), 1<=s<=J, up to reversing basis order. By the equality of nonzero squared singular values of an operator and its adjoint, the finite log determinant is the trace log of I+R P_J R*, where P_J projects onto those first J negative basis vectors. R P_J R* -> RR* in trace norm: the trace norm of the positive difference is sum_(s>J)||R e_s||^2 ->0. For X,Y>=I the resolvent integral for log gives ||log X-log Y||_1<=||X-Y||_1, since the resolvent difference is bounded by ||X-Y||_1/(1+x)^2, integrable on x>=0. Thus
    lim log D_J=tr log(I+RR*).                            (4)

To evaluate (4), use U=O/conj O. Multiplication by 1/conj O preserves H_- and is invertible there, so M_U H_-=M_O H_- is the graph above. Its projection has positive-frequency block R(I+R*R)^(-1)R* (apply the map x->(x,Rx) and its adjoint, then normalize by I+R*R). This block is K_+ K_+*, K_+=P_+ M_U|H_-. Its nonzero eigenvalues are lambda/(1+lambda) with lambda the nonzero eigenvalues of R*R, by applying R to the eigenspaces. For T=P_+ M_U|H_+, K_-=P_- M_U|H_+, unitarity gives K_+ K_+*=I-TT*, K_-*K_-=I-T*T. T is invertible: if L=M_H|H_+, B=L*, then T=e^(-B)e^L, since Toeplitz products are exact when the left symbol is coanalytic or the right one analytic (the omitted projection term vanishes). Polar decomposition of invertible T pairs these positive defects by unitary equivalence. Consequently
    tr log(I+RR*)= -tr log(T*T).
For clarity, the following reproduces the determinant evaluation in own #102 with this different H. Put
    C=[B,L],   M(u)=e^(uB)e^(-uL)e^(-uB)e^(uL), 0<=u<=1.
The commutator C= P_+ M_H P_- M_conj(H) P_+ is positive trace class, with trace sum n|h_n|^2 by summing the squares of the negative Fourier Hankel entries. M(u)=T_(exp(u(H-conj H)))* T_(exp(u(H-conj H))) is positive invertible and uniformly bounded below on this compact u interval. M-I=-K_-*K_- and its derivative are trace class with continuous trace-norm dependence: the symbol and its u derivative are uniformly smooth and repeated integration by parts gives uniform summability of squared Fourier coefficients weighted by frequency; products of Hilbert-Schmidt operators are trace class. The resolvent integral for log, now with lower bound b>0, justifies differentiation in trace norm and tr(log M)'=tr(M'M^(-1)): the derivative integrand is dominated by ||M'||_1/(b+x)^2 and trace cyclicity integrates (M+xI)^(-2) to M^(-1). Grouping the four differentiated factors before taking traces gives
    M'M^(-1)
     = e^(uB)(B-e^(-uL) B e^(uL))e^(-uB)
       +e^(uB)e^(-uL)(e^(-uB) L e^(uB)-L)e^(uL)e^(-uB).
Each parenthesized difference is the negative integral over [0,u] of a bounded conjugate of C, by differentiation of the inner conjugations. Each trace is -u tr C. Hence tr log M(1)=-tr C, since log M(0)=0. Combining with (3)-(4) and telescoping e_j proves (1). The derivation uses actual infinite operators and checks the specific trace convergence; it does not require a formal determinant identity for a finite jet.

The sign in h_n matters: #102 used Q_plus=sum n|g_n r^n+conj(s_n)/(n r^n)|^2, whereas (1) uses Q_out with minus. Weighted l2 triangle inequality gives
    |sqrt(Q_plus)-sqrt(Q_out)| <=2m sqrt(sum_(n>=1) (max|alpha|/r)^(2n)/n),
which tends to zero as r->infinity. For m=0 they coincide exactly. Both energies are computable from the stabilized reciprocal-root sums of actual Taylor sections, as in #102 (logarithmic jets stabilize exactly after dividing out the order at zero). At fixed r their tails are controlled by Cauchy bounds at a larger radius for G and geometric bounds for the roots of P.

## 3. Exact all-gap charge on actual Taylor support

Let S be the actual support of f. For each integer j>=0 split the increasing support into maximal clusters separated by successive gaps >j. Multiplication of the block B(w)=sum_(n in cluster) A_n w^n by any polynomial p of degree <=j cannot overlap the coefficient interval of another block multiplied by p: if a cluster ends at n and the next begins at n'>n+j, their output intervals are disjoint. If S has global zero upper density, every cluster at each fixed j is finite: an infinite chain of gaps <=j (j>=1) would give liminf A(N)/(N+1)>=1/j; for j=0 all are singletons. For a general support there may be a final infinite cluster, for which the same orthogonal split holds and its trailing-coefficient lower bound below still holds.

Therefore, for every admissible p, Parseval on the actual circle gives ||f p||^2=sum_blocks ||B p||^2, even for infinitely many blocks (the sums are nonnegative and the finite coefficient expansions agree). Define e_j(B)=min_{deg p<=j,p(0)=1} ||B p||^2. Taking the infimum of a sum is at least the sum of the individual infima:
    e_j >= sum_blocks e_j(B).                             (5)
For each finite block its geometric circle mean M(B) is positive and e_j(B)>=M(B)^2. To see this, factor the polynomial; the circle mean of log|w-alpha| is log max(1,|alpha|) by the convergent logarithmic expansion for |alpha|!=1 and by the boundary integral of log|2sin(theta/2)| (or its L1 radial limit, justified by integrability of log|theta| near zero). Consequently M(Bp)=M(B)M(p) and M(p)>=|p(0)|=1. The arithmetic-geometric mean inequality for |Bp|^2 gives the claim. The same formula after reversing the polynomial shows M(B)>=max(|A_first|,|A_last|), using the trailing coefficient after factoring off the initial monomial. Thus for zero upper density, where all blocks are finite, (1) implies
    Q_out >= sum_(j>=0) log max(1,sum_blocks e_j(B))
          >= sum_(j>=0) log max(1,sum_blocks M(B)^2).      (6)
All sums over j here are increasing partial sums bounded by Q_out; no uniform return or quantitative occupancy result is needed. All coefficients in (5)-(6) are those of the original F, not those of the generally dense outer factor. The polynomial divisor is handled by c_r and the outer comparison.

For a zero-free F, normalize F(0)=1, so A_n=a_n(F)r^n and 0 belongs to S. Define gap(n)=n-max(S intersect [0,n-1]) for n in S, n>0. The constant coefficient of f p equals one; and the coefficient at n equals A_n whenever gap(n)>j, since all the previous j coefficients vanish. Hence even without any global density assumption,
    e_j >= 1+sum_(n>0: gap(n)>j)|A_n|^2.                   (7)
This also follows by retaining the first coefficient of each cluster. Combining (1) and (7) gives an all-scale-in-degree (at the same fixed radius) positive charge
    Q_out >= sum_(j>=0) log(1+sum_(n>0:gap(n)>j)|A_n|^2)
          >= [log E/(E-1)] sum_(n>0) gap(n)|A_n|^2,       (8)
with the last expression interpreted as zero if E=1. Indeed concavity of log(1+x) gives log(1+x)>=x log E/(E-1) for 0<=x<=E-1; then exchange nonnegative sums. The right side is finite since gap(n)<=n and F is entire. The block estimate (6) can be strictly stronger because it sees both endpoints and all within-block cancellations through their Gram minima. No independence hypothesis or sparsity-dependent analytic regularity appears.

## 4. Reciprocal recovery and rigorous finite certificate

For any j use the actual reciprocal Taylor section p_j=sum_(n=0)^j v_n w^n as a candidate in the prediction minimization. Since O p_j=1-O(V-p_j) and the second term has coefficients zero through j, Parseval and the circle sup bound give
    1<=e_j<=1+||O||_infty^2 sum_(n>j)|v_n|^2.             (9)
Thus each actual gap or cluster charge (5)-(7) imposes a lower bound on the reciprocal tail. In the zero-free normalization,
    sum_(n>0:gap(n)>j)|A_n|^2
       <= ||O||_infty^2 sum_(n>j)|v_n|^2.                 (10)
Combining (1) and (9), the infinite determinant tail has the explicit upper estimate
    0<=Q_out-log D_J <= ||O||_infty^2 sum_(n>J)(n-J)|v_n|^2
      <= ||O||_infty^2 M_V(rho)^2 rho^(-2(J+1))/(1-rho^(-2))^2, (11)
for any rho>1 where V is analytic on the closed rho disk, by Cauchy and the geometric derivative series. Here M_V(rho)=max_|w|=rho |V(w)|. Such rho always exists for exterior r by the construction of O. In the zero-free case V is entire. Equation (11) is an actual analytic tail bound, not a finite-jet estimate.

The finite Gram also admits a separate explicit Taylor tail certificate. Let G_(J,N) be the Gram of the first J shifted f coefficient vectors restricted to rows k=0,...,N (entry k,i is A_(k-i), with negative subscripts zero). Choose N large enough that G_(J,N) is positive definite, e.g. N>=ord_0(F)+J-1 by its shifted triangular minor. Then the full Gram is G_(J,N)+B_N with B_N>=0 and
    tr B_N <= J sum_(n>=N-J+2)|A_n|^2.
The log determinant difference is log det(I+G_(J,N)^(-1/2) B_N G_(J,N)^(-1/2)), at most its positive trace correction, so
    0<=log D_J-log det G_(J,N)
      <= J/lambda_min(G_(J,N)) * sum_(n>=N-J+2)|A_n|^2.   (12)
At a larger physical radius R>r the last sum is at most
    (r/R)^(2(N-J+2)) sum |a_n(F)|^2 R^(2n)/c_r^2.
Thus (11)-(12) sandwich the infinite Q_out by a finite Gram determinant plus two explicit, separately controlled nonnegative errors, using actual entire F and actual reciprocal outer function. For fixed J the matrix lower eigenvalue is bounded away from zero once a positive triangular minor is retained, and the Taylor tail tends to zero as N grows. For fixed r, the reciprocal tail tends to zero as J grows. These facts justify the order of limits. Neither larger-radius bound is guaranteed from finite support occupancy alone.

## 5. Counterexample-side tests and precise residual

Dilation F(w)=exp(A w^p), A>0 at the unit radius, is zero-free and has exact gap p at all nonconstant supported indices, upper density 1/p. Here Q_out=p A^2, E=sum_(k>=0) A^(2k)/(k!)^2. For j<p, the shifted coefficient vectors have disjoint residue support, so e_j=E exactly; for j>=p the gap-only lower bound (7) is one. The first charge in (8) is precisely p log E. As A->0, log E/A^2->1, showing the coefficient of the charge in (8) cannot be uniformly improved. As A->infinity, log E<=2A since E=||exp(A w^p)||_2^2<=exp(2A); hence Q_out/(p log E)>=A/2 ->infinity. In particular no universal constant bounds Q_out above by the actual gap-only charge, even with exact blank windows and a zero-free entire function. This does not falsify a different bound using global density, or (6), and fixed p is not Fabry. More generally dilation gives exact residue splitting of D_J: D_J(f(w^p)) is the product of D_l(f) for the p residue classes of 0,...,J-1, with l their cardinalities.

Long blank-window genuine entire test: F_L(z)=exp(-sum_(n=1)^L z^n/n) has F_L=1-z+O(z^(L+1)), with the coefficients at L+1 and L+2 equal to 1/(L+1) and -1/((L+1)(L+2)). This follows by expanding the identity (on |z|<1) F_L=(1-z) exp(sum_(n>L) z^n/n); the first two correction degrees involve only the linear term of that last exponential for L>=1. At r=1, Q_out=sum_(n=1)^L 1/n, while the contribution of the first repair to the weighted gap numerator in (8) is L/(L+1)^2. A single long exact blank window therefore need not furnish a large gap charge on its own. The same-function arbitrary-horizon zero-free controls already constructed in own #98/#99/#102 remain valid tests; (5)-(12) hold on every one of their fixed circles, and the larger-radius reciprocal norms in (11) are not controlled by the locked sparse jets. No claim that these controls have global zero upper density.

The decisive residual is now concrete: exploit global zero upper support density to turn the entire sequence of prediction minima (or the reciprocal-tail lower bounds (10)) into a recovery charge across radii that conflicts with entireness/finite winding. Equations (1),(5)-(12) supply the full fixed-circle, actual-support and finite-certificate bridge; they do not establish that cross-radius estimate. A weighted gap can be large at a cluster boundary carrying negligible Taylor energy. Do not infer that the energy-weighted gap diverges solely from zero upper density. In particular the large Q_plus from #102 and the lower bounds here do not contradict each other. A new bound must exploit the same function at successive radii, not a per-circle comparison that the dilation test rules out.

## 6. Verification and disposition

Executed the exact BigInt finite replay before commit: 2,560 Gram/graph determinant equalities, 112,640 reciprocal-column identities, 2,560 prediction-monotonicity comparisons, 98,560 orthogonal cluster Gram entries, 2,560 sum-of-block-predictor inequalities, 2,560 endpoint inequalities, 1,008 residue dilation identities, 1,890 blank-jet comparisons (224,338 category checks total; Bareiss divisions also checked). The fixtures use real integer coefficients and formal reciprocal jets; these finite algebra tests do not certify infinite analytic identities. Reproduce with node research/prediction-gap-recovery-517/check.js. A dedicated exact-head finite checker workflow is provided, with the checkout revision inherited from #102. Lean and Lake were not installed in this runtime; no Lean declarations changed, no new kernel or transitive axiom audit claimed. Written supporting theorem only. No external submission, merge, public solved-status change or third-party contact. Residual unrestricted #517 remains open.
