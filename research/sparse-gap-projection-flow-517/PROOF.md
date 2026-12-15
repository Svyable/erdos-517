# Sparse-gap projection flow and cofinal recovery-tail extraction

**WRITTEN supporting theorem and obstruction; unrestricted Erdős 517 remains open.**

## 1. Scan, exact target, backward gaps

Read canonical Svyable/formal-conjectures AGENTS.md on main (blob 0e9ed03d43828254182649b4f99e02c3832305dd), exact FC FormalConjectures/ErdosProblems/517.lean (41f277cb76d31a525d257cbb79e27149207ec11a), own README (8e66fb5345132acf546ea1c15dc366a03d7995cb) and Challenge.lean (a8f5f31c4ca8ac8cf3e0569374ecec127e31af83). Own root AGENTS.md returned 404. Scanned own PR inventory through #107, read #106's actual-shift recovery inequality at e2d3624caf95dd34fe430a313e41a28cb947831a, #107's prediction transfer at 8271a86651488373aca07d22873be101b1d17846 and #105's compact-convergence construction at b0f1e1bd9cded59142788a81fa697872c5fd1229. Both #107 exact-head workflows succeeded (49302453071 finite replay, 49302452805 ordinary Lean). No external sources, literature, or GRH hypothesis.

Apex: for strictly increasing n_k with n_k/k -> infinity, nonzero coefficients a_k and HasSum (a_k z^(n_k)) (f z) at every z, every complex fiber of f is infinite. Existing written reduction: exclude a nonpolynomial F=P exp G, with G entire, P nonzero polynomial and actual Taylor support S of zero upper density. Indeed subtract a value with finite fiber, divide out its zeros and integrate the entire logarithmic derivative; local uniform convergence follows by bounding the series at a larger radius. Conversely enumerate the infinite support of such an F to get a counterexample at zero. Neither direction is newly kernel-certified.

Backward gaps: (A) contradict the global finite-fiber condition under actual sparsity; (B) find compatible cutoffs and radii for a contradictory prediction and actual-tail bound in #106/#107; (C) extract genuinely small normalized actual-shift tail loss without the potentially enormous reciprocal preconditioner norm. Select (C). Derive exact radial flow and spectral transition bounds, then use unbounded gaps supplied by zero upper density to select cofinal small-tail radii for any preassigned sequence of shift counts. No independence assumption. The separate prediction deficit and compatible log-energy increment in (B) remain to be controlled.

## 2. Actual row-space geometry

Write F(z)=sum a_n z^n, a_n=0 for negative n, and assume F entire and nonpolynomial. Fix integer J>=1. In coefficient Hilbert space l²(N_0) the J shifted columns of F(rw) have entries a_(i-j) r^(i-j) for i>=0, 0<=j<J. After invertible column scaling by r^j (and any common scalar), the column matrix is

    C(t)_(i,j)=a_(i-j) exp(t i), t=log r.

The column span and its orthogonal projection Pi(t)=C(C*C)^(-1)C* are unchanged by the scaling. C and D C, where D has diagonal i, are bounded from the finite-dimensional column space to l² and differentiable in t on compact real intervals, by coefficient Cauchy bounds at a strictly larger radius. In particular C'=DC. Full column rank follows because a polynomial times a nonzero analytic function cannot vanish identically.

Take consecutive supported degrees n<n' with n'-n>=J. Cut the actual shift rows after N=n+J-1. Prefix rows have indices <=a=N and tail rows start at b=n'. The empty row interval has separation g=b-a=n'-n-J+1>=1. Let B=C_prefix*C_prefix, E=C_tail*C_tail, G_J=B+E. All are J-by-J Hermitian; B,E positive definite. For B use the rows n,...,n+J-1: their matrix is upper triangular with diagonal a_n exp(t i) since no coefficient above n occurs through n+J-1. For E, a tail kernel would mean F times a nonzero polynomial has only finitely many nonzero coefficients. Then F is rational and entire, hence polynomial (cancel all finite denominator roots, or use polynomial division and the rational remainder tending to zero at infinity). This contradicts the hypothesis.

Let lambda_1(t)>=...>=lambda_J(t)>0 be eigenvalues of B^(-1/2) E B^(-1/2); these are the generalized tail/prefix odds. Let tau_i=lambda_i/(1+lambda_i), eigenvalues of G_J^(-1/2) E G_J^(-1/2), obtained by congruence with B^(-1/2) and diagonalizing I+B^(-1/2) E B^(-1/2). Define

    eta(t)=sum_i tau_i = tr(G_J^(-1)E),
    ell(t)=log(det G_J/det B)=sum_i log(1+lambda_i)
                               =-sum_i log(1-tau_i).

Unlike a norm estimate on the mixed preconditioned tail Z in #106, ell is the exact normalized removed-row determinant loss. In particular eta<=ell<=sum lambda_i. All these quantities are invariant under invertible column changes, including the finite-divisor normalization.

## 3. Uniform radial odds transport

For h>=0 compare C(t+h) with C(t) row by row. On prefix rows exp(2hi)<=exp(2ha), and on tail rows exp(2hi)>=exp(2hb). Therefore in Hermitian PSD order,

    B(t+h)<=exp(2ha) B(t), E(t+h)>=exp(2hb) E(t).

For each nonzero column vector v the generalized Rayleigh quotient E/B at t+h is at least exp(2gh) times its value at t. The kth largest generalized eigenvalue equals the maximum over k-dimensional subspaces of the minimum quotient on that subspace: diagonalize after the B-positive square root, take the first k eigenspaces for one inequality, and intersect any k-dimensional subspace with the last J-k+1 eigenspaces for the reverse. Hence simultaneously

    lambda_i(t+h)>=exp(2gh) lambda_i(t)   (1)

for all i. Equivalently the log odds of tau_i increase by at least 2gh. Eigenvalues are continuous by the same variational formula locally comparing the positive definite matrices. Each lambda_i tends to zero as t->-infinity and infinity as t->infinity by (1) and positivity at any fixed t. Each crosses any specified positive odds exactly once. For epsilon in (0,1/2), the times when some tau_i lies in [epsilon,1-epsilon] have total length at most

    (J/g) log((1-epsilon)/epsilon).       (2)

This does not use independence of the shifted columns. If lambda_1(t0)=1 at the first median crossing, all lambda_i(t0)<=1; consequently

    ell(t0-h)<=J exp(-2gh),   eta(t0-h)<=J exp(-2gh).          (3)

More generally, from lambda_i(t)<=exp(-2gh) lambda_i(t+h) and prod(1+lambda_i)>=1+sum lambda_i,

    ell(t)<=exp(-2gh)(exp(ell(t+h))-1).                       (4)

This is inward recovery from an actual outer-circle loss, even if that outer loss is not small.

## 4. Exact positive occupation flux and variance budget

Let T be the diagonal projection onto rows i>N. Differentiating the finite-column projection gives

    Pi' = D Pi+Pi D-2 Pi D Pi.

Here D Pi is bounded finite rank and Pi D denotes its adjoint extension. Derive by differentiating C(C*C)^(-1)C*, using (G_J^(-1))'=-G_J^(-1)G_J'G_J^(-1). Taking the trace against T and using sum_j |Pi_ij|²=Pi_ii gives

    eta' = 2 sum_(i>N,j<=N) (i-j)|Pi_ij|².                    (5)

The terms with both i,j>N cancel in pairs; absolute summability follows from sum_i i Pi_ii<infinity (the finite-rank columns are in the domain of D). Rows outside actual shift support have zero projection entries. Thus

    eta' >= 2g sum_(i>N,j<=N)|Pi_ij|²
          = 2g sum_i tau_i(1-tau_i).                         (6)

The equality follows by tr(T Pi T)-tr((T Pi T)^2), since the nonzero spectrum of T Pi T is that of G_J^(-1/2) E G_J^(-1/2). There is an exact determinant interpretation: choose J distinct row indices with probabilities proportional to squared J-row minors of C. Cauchy-Binet on growing finite rectangles and convergence of their Gram matrices normalizes this measure by det G_J. If Y counts selected tail rows, the generating polynomial is

    E[y^Y]=det(B+yE)/det(B+E)=prod_i (1-tau_i+y tau_i).

Indeed scaling tail rows by sqrt(y) weights a minor by y per selected tail row; uniqueness of polynomial coefficients gives the identity. Differentiation at y=1 yields mean eta and variance sum tau_i(1-tau_i), without any statistical hypothesis on actual Taylor coefficients. In particular, eta(-infty)=0 and eta(+infty)=J, so integration of (6) gives the full radial occupation budget

    integral_R Var_t(Y) dt <= J/(2g).                         (7)

All assertions (1)-(7) hold for any nonpolynomial entire F and every actual gap long enough for the prescribed J.

## 5. Global cofinal extraction of small actual-tail loss

Assume actual upper support density zero. Then consecutive support gaps are unbounded beyond every finite index: otherwise if all later gaps <=M, counting up to N would give liminf support fraction >=1/M. Let J_l>=1 be ANY prescribed sequence of shift counts and 0<epsilon_l<1/2 with epsilon_l->0. Choose consecutive supported degrees n_l<n'_l increasing, with g_l=n'_l-n_l-J_l+1 so large that

    g_l >= 2^l (1+J_l log((1-epsilon_l)/epsilon_l)
                     +log(J_l/epsilon_l)).

Also require lambda_1(log(l+1))<1 for that cutoff. This is possible because for each fixed J_l and radius l+1, as n_l->infinity the tail Gram E tends to zero entrywise and B tends to the positive definite full Gram; choose a sufficiently late gap of the required length. Thus the first median crossing t_l^* exceeds log(l+1).

Let h_l=log(J_l/epsilon_l)/(2g_l), t_l=t_l^*-h_l, r_l=exp(t_l). Equation (3) yields

    r_l->infinity, h_l->0, ell_l(r_l)<=epsilon_l, eta_l(r_l)<=epsilon_l.   (8)

Moreover the union of all intermediate-spectrum bands from (2) has finite logarithmic-radius measure, bounded by sum_l 2^(-l). This is a global upper-density use, not a finite sparse-horizon assertion. The sequence J_l may grow without restriction, but radii are chosen AFTER J_l and the gaps; (8) does NOT state the same for arbitrary radius-dependent J(r).

## 6. Consequence for finite fibers: remove one recovery premise

Now let F=P exp G with m=deg P, rho=max root modulus (rho=0 if constant). For r>rho define f_r=F(rw)/(|leadingCoeff P| r^m exp(Re G(0))) and

    Q_F(r)=sum_(k>=1) k|g_k r^k-conj(s_k)/(k r^k)|²,
    s_k=sum alpha_i^k, G(z)=sum g_k z^k,
    A_J(r)=Q_F(r)-log D_J(f_r),

where D_J is the actual shifted-column Gram determinant. Use the written prediction determinant limit from #103/#104 (full proof at 60a907f3a503e4b42578faca12305bf0b4965825 section 2) to ensure A_J>=0. Its analytic graph/trace-limit hypotheses hold for the exterior reflected outer factor and reciprocal; it is not Lean-certified.

For a gap n<n' as above the retained rows for f_r have exact maximal homogeneous minor degree J(n-m): each entry exponent <=n in the actual prefix, and the triangular minor on rows n,...,n+J-1 attains it. For any R=r exp(-u)>rho, u>=0, expand the retained Gram determinant in squared minors; each scales with degree at most J(n-m). Consequently

    det B_f(r)<=exp(2u J(n-m)) det B_f(R)
              <=exp(2u J(n-m)+Q_F(R)).

Since ell=log(D_J(f_r)/det B_f(r)), the exact recovery inequality is

    A_J(r)+ell(r)>=Q_F(r)-Q_F(R)-2u J(n-m).                  (9)

Unlike #106's sufficient upper bound through Z, no mixed reciprocal norm is needed for ell on the chosen radii. Equations (8)-(9) prove that every hypothetical Fabry finite-fiber function must admit cofinal sparse-gap radii for every preassigned J_l, with

    A_(J_l)(r_l) >= Q_F(r_l)-Q_F(R)
                   -2 log(r_l/R) J_l(n_l-m)-epsilon_l      (10)

simultaneously for every exterior R<=r_l. The finite-root radial correction is exactly the one in #106: Q_F(r)-Q_F(R)=sum k |g_k|²(r^(2k)-R^(2k))-sum |s_k|²/k(R^(-2k)-r^(-2k)), the latter nonnegative subtraction bounded by -m² log(1-(rho/R)²). No zero pattern is attributed to the outer or zero-free factor.

This extracts one formerly separate small-tail requirement. It does not assert small prediction deficit at these radii or a log-energy slope exceeding the gap capacity. In fact there is a strong same-function obstruction to automatic prediction recovery.

## 7. Counterexample-side tests

For F=exp(A z^p), A>0, J<=p, the shift supports occupy distinct residues and are orthogonal. The gap from 0 to p gives prefix Gram equal to the identity at r=1 and all tail odds equal to I(A)-1, where I(A)=sum_(k>=0) A^(2k)/(k!)². At radius r replace A by A r^p. As A r^p->0 the odds are asymptotic to (A r^p)²; when J=1 this attains the rate 2g=2p in (1) asymptotically. All J transitions can be synchronized, so variance/mean information does not imply individually staggered switches. This is an entire zero-free model with arbitrarily long initial blank window as p varies; upper support density 1/p is positive.

The stronger separation is on ONE entire function, with growing J, actual sparse horizons, and small normalized removed-row loss but divergent prediction deficit. Reuse exactly the #105 compact-convergence construction (section 6 at pinned head). Its F=exp G has radii R_l->infinity, integers p_l>l²(L_l+1), locked Taylor prefix through H_l>=p_l² equal to T_(L_l)(z) exp((z/R_l)^p_l/4), and

    ||G-log T_(L_l)-(z/R_l)^p_l/4||_(2 R_l) <= C 2^(-l),
    ||D log T_(L_l)||_(circle R_l,L²) <= p_l/l,
    D=z d/dz.

T_(L_l) is zero-free on |z|<=4R_l, T_(L_l)(0)=1, and L_l is an actual nonzero supported degree. These are the explicit approximation/locking steps in #105, not merely a finite-jet model. Its upper density is one because of dense recovery after each prescribed finite horizon, and lower density is zero. Put J_l=floor(sqrt(l)) and for l>16 use

    r_l=R_l(4/sqrt(l))^(1/p_l), A_l=1/sqrt(l).

Then r_l/R_l->1 from below. On the circle r_l the exact model is T_(L_l)(r_l w) exp(A_l w^p_l). For every polynomial q of degree <J_l, the blocks w^(k p_l) T_(L_l)(r_l w)q(w) are pairwise orthogonal because L_l+J_l-1<p_l. The actual F has the same retained rows through L_l+J_l-1. Therefore the model full Gram equals I(A_l) times that actual retained Gram. The true full Gram is between exp(-2delta_l) and exp(2delta_l) times the model Gram, with delta_l=C 2^(-l), by the uniform relative multiplicative approximation. Since log I(A)<=A² (coefficientwise 1/(k!)²<=1/k!), it follows

    0<=ell_l(r_l)<= J_l(log I(A_l)+2delta_l)->0.             (11)

This comparison is uniform in all polynomial vectors, so no inverse-Gram conditioning is hidden.

To bound the true prediction deficit below, write H_old=log T_(L_l)(r_l w), H_model=H_old+A_l w^p_l. At the inward circle the L² norm of D H_old is still <=p_l/l by coefficient positivity in Parseval, hence |[w^p_l] H_old|<=1/l. The log energy Q_model is Q_old+p_l A_l²+2p_l A_l Re([w^p_l]H_old), so is >=Q_old+p_l/l-2p_l/l^(3/2). The uniform log error on the disk of radius 2R_l bounds the weighted logarithmic l² error sqrt(sum n |err_n|²) on r_l by C' delta_l (Cauchy's estimate coefficientwise and sum n 2^(-2n)). The model sqrt Q is <=p_l/l+sqrt(p_l/l), so the difference between Q_F and Q_model is o(p_l/l). The full Gram comparison gives

    log D_(J_l)(F(r_l w))
       <= log D_(J_l)(T_(L_l)(r_l w)) + J_l log I(A_l)+2J_l delta_l.

The written prediction identity applies to T_(L_l) on this circle since it is zero-free on the larger disk, and Q_old-log D_(J_l)(T_(L_l))>=0. Combining yields

    A_(J_l)(r_l)>=(1-o(1)) p_l/l -> infinity.                 (12)

Thus even genuine cofinal small normalized tail loss with growing shifts and arbitrarily long finite sparse horizons does not ensure prediction recovery. This function is not a Fabry counterexample: upper support density one. Equations (11)-(12) also rule out a universal estimate of the prediction deficit by the small tail loss alone, even for a fixed zero-free entire function.

## 8. Certification and remaining exact gap

Finite exact rational checker exercises PSD radial comparisons, determinant odds scaling, row-subset count generating polynomial, exact flux and variance identity, gap lower bound and exact block synchronization. This is finite algebra only. Local command -v lean/lake found neither; no Lean declarations changed or new axiom audit. Written analytic arguments reuse only specified own written dependencies and first-principles linear algebra/analytic calculations. Dedicated exact-head arithmetic workflow uses the prior pinned checkout. No external research, GRH premises, third-party contact, public submission, merge, priority claim or solved status.

Residual: use global zero upper support density AND the finite-fiber constraints to obtain cofinal compatible radii with log-energy increment exceeding A_J+the gap capacity in (10), or another global bound contradicting that demand. The normalized actual-tail smallness at cofinal radii is now established independently, but neither the deficit control nor the necessary growth alignment follows from it. No independent unconditional resolution.
