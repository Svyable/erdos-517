# Conditional prediction odds: joint radius/cutoff recovery transport

**WRITTEN supporting theorem and obstruction. Unrestricted Erdős 517 remains open.**

## 1. Exact target and backwards gap ledger

Read canonical Svyable/formal-conjectures AGENTS.md on main, blob 0e9ed03d43828254182649b4f99e02c3832305dd, and exact FC 517 statement, blob 41f277cb76d31a525d257cbb79e27149207ec11a. Own Challenge.lean blob a8f5f31c4ca8ac8cf3e0569374ecec127e31af83 and README blob 8e66fb5345132acf546ea1c15dc366a03d7995cb; own root AGENTS.md returned 404. Read current own PR inventory through #108, including the complete #108 proof at 11bc84e5cab59b4ba37cc9c8e149b0518a81389d. Its exact-head finite run 49313321769 and ordinary Lean run 49313321479 both succeeded; neither certifies its written analytic proof. Reviewed #104–107's graph determinant, finite-root transfer and actual-shift transport. No external source or GRH hypothesis.

Apex: strictly increasing natural n_k with n_k/k -> infinity, all a_k != 0 and HasSum (a_k z^(n_k)) (f z) for all complex z imply every complex fiber is infinite. Existing written equivalent reduction: exclude a nonpolynomial F=P exp G with P nonzero polynomial, G entire, and actual Taylor support of zero upper density. Subtract a value with finite fiber, divide out its finite zeros with multiplicity, integrate the remaining entire logarithmic derivative. Normal convergence follows by bounding the terms on a larger circle. Conversely enumerate the actual infinite support. Neither direction is newly kernel-certified.

Backwards gaps: (A) contradictory log-energy growth at compatible radii and shift cutoffs under global zero upper density; (B) simultaneously small actual-tail loss and prediction deficit near a usable sparse-gap crossing; (C) transport prediction recovery jointly in radius and cutoff without a reciprocal sup-norm squared tail estimate at the inner radius. #108 resolved small actual-tail extraction alone, with a fixed-function obstruction to automatic prediction recovery. This cycle attacks (C). Derive conditional Schur odds, a positive weighted principal-minor transport, a spectral norm-sensitive contraction, and an explicit two-budget alignment criterion. Attack the opposite side by locating the actual first median crossings in the #105/#108 fixed-function construction, and showing an entire near-crossing strip has no small prediction deficit. Do not confuse a sufficient alignment budget with its automatic extraction under Fabry sparsity.

## 2. Actual reciprocal prediction graph

For the zero-free factor E_r(w)=exp(G(rw)-G(0)), let V_r=1/E_r and write a_n,v_n for their Taylor coefficients on this circle. Both are entire in w, normalized at zero. With row k>=0 and column s>=1 define

    R(r)_(k,s)=sum_(j=0)^(s-1) a_(k+s-j) v_j
              =-sum_(j=s)^(k+s) a_(k+s-j) v_j.

The identity is the coefficient of E_r V_r=1. Equivalently R=P_+ M_E P_- M_V restricted to strictly negative Fourier frequencies; P_- keeps strictly negative indices and P_+ keeps nonnegative ones. It is the graph of E_r H_- over H_-, since analytic multiplication cannot move the discarded nonnegative part back to negative indices. In particular

    ||R(r)|| <= ||E_r||_inf ||V_r||_inf.                         (1)

Each column is minus E_r times the shifted reciprocal tail. Cauchy estimates on any larger circle give sum of squared column norms finite, so R is Hilbert-Schmidt. The first J negative-coordinate change is triangular with diagonal one, giving the exact shifted Gram D_J(E_r)=det(I+R_J*R_J). We use the written determinant limit of #103/#104 (full argument at 60a907f3a503e4b42578faca12305bf0b4965825, section 2): log D_infty=Q_E(r)=sum n|g_n|² r^(2n), obtained by the trace-class commutator path for multiplication by the analytic log. Its hypotheses hold here; it is not a Lean-certified analytic dependency. Define the nonnegative deficit

    A_J(r)=Q_E(r)-log D_J(E_r).

For q>=0 split R into retained columns U_q (s<=q) and omitted columns B_q. On omitted-column coefficient space put

    S_q(r)=B_q* (I+U_q U_q*)^(-1) B_q.

It is positive trace class. Finite block elimination yields

    exp A_q(r)=det(I+S_q(r)).                                  (2)

Indeed the Schur complement of I+U_q*U_q in I+R*R is I+B_q*(I+U_q U_q*)^(-1)B_q. Pass to finite-row and finite-column limits: the Hilbert-Schmidt norms of discarded entries tend to zero; products converge in trace norm, and inversion of I+U U* is norm-continuous with inverse norm <=1. Log determinants of I+positive trace-class matrices are trace-norm continuous by the resolvent formula for log (bound the difference by the trace norm). Thus (2) is an actual infinite-series assertion. In particular L_q(r):=||S_q(r)||<=||R(r)||². If G nonconstant, S_q is nonzero: otherwise all columns s>q vanish, hence the reciprocal V_r is a polynomial, and a zero-free polynomial is constant.

## 3. New joint radius/cutoff inequality

Let R0=r exp(h) with h>=0. For the moment truncate to finitely many rows and columns. The exact homogeneous scaling of the graph gives R(R0)=D_row R(r) D_col, with diagonal entries exp(h k) and exp(h s). Write D_U for retained column scales and D_B for omitted column scales. Factoring D_row through the inverse,

    S_q(R0)
      =D_B B_q* (D_row^(-2)+U_q D_U² U_q*)^(-1) B_q D_B.

Since D_row^(-2)<=I and D_U²<=exp(2hq) I,

    S_q(R0) >= exp(-2hq) D_B S_q(r) D_B.

Inverse order follows by conjugating positive definite matrices and inverting their eigenvalues. Multiplying by the inverse diagonal factors gives

    S_q(r) <= D^(-1) S_q(R0) D^(-1),
    D_(s,s)=exp(h(s-q)), s>q.                                 (3)

This form uses bounded diagonal multipliers and passes to the infinite graph by the trace-norm convergence just described. It does NOT require applying an unbounded outward scaling operator to arbitrary l² vectors.

If J>=q, conditioning on the additional columns q<s<=J only decreases the middle inverse (I+U U*)^(-1). Let P be the coordinate projection onto s>J, and regard compressed matrices as acting on those indices. Then

    S_J(r) <= P S_q(r) P
            <= D^(-1) P S_q(R0) P D^(-1).                      (4)

Every principal minor of S_J is therefore no larger than the corresponding minor of the last matrix: determinants increase in positive-semidefinite order (first add a small identity if necessary, then take the limit). For any finite nonempty subset I of indices s>J, write w_q(I)=sum_(s in I)(s-q). Expanding det(I+S_J) into principal minors gives the stronger transport

    exp A_J(r)-1 <= sum_(nonempty finite I subset {s>J})
        exp(-2h w_q(I)) det(S_q(R0)_(I,I)).                   (5)

The sums are absolutely convergent, nonnegative, and obtained by monotone finite compression. This retains actual conditional magnitudes, not only the possible support of determinant degrees. Since distinct s imply w_q(I)>= l(J-q)+l(l+1)/2 for l=|I|, one also has

    exp A_J(r)-1 <= sum_(l>=1) exp(-h l(2(J-q)+l+1))
                         e_l(P S_q(R0) P),

where e_l is the sum of order-l principal minors. No assumption of independent coefficients.

A useful scalar consequence, with c=exp(-2h(J-q+1)), is

    A_J(r) <= log(1+c(exp A_q(R0)-1)).                         (6)

More importantly the spectrum-sensitive consequence avoids an exponential of the full log determinant. The eigenvalues of D^(-1) P S_q(R0) P D^(-1) are bounded in decreasing order by c times the corresponding eigenvalues lambda_i of S_q(R0). In finite dimension this follows from the singular-value min-max bound for multiplying a square root by a contraction and for compression; equivalently use the eigenvalue variational characterization and the identity between nonzero eigenvalues of X*X and XX*. Pass to finite approximations. Hence

    A_J(r) <= sum_i log(1+c lambda_i)
            <= c (1+L_q(R0)) A_q(R0).                         (7)

The final inequality uses log(1+c x)<=cx and x<=(1+L)log(1+x) for 0<=x<=L, by integrating 1/(1+t). One can take the minimum of (6) and (7). By (1),

    log(1+L_q(R0)) <= log 2+2 osc_theta Re G(R0 exp(i theta)).

This bound is insensitive to the number of logarithmic modes. For instance E(z)=exp(A z^p) at R0=1, real A>0, has Q=p A² but L_0<=exp(4A) independently of p. With q=0, J proportional to p, h proportional to log(p)/p, (7) can force an arbitrarily small prediction deficit while the bound (6) using exp(Q) is still enormous. This is not a Fabry counterexample (density 1/p), and no assertion about large growth at the retreated radius follows.

## 4. Exact positive radial occupation charge

Take J=q in (5) and reverse the comparison between inner and outer radii. The congruence inequality (3) yields for every h>=0

    exp A_q(r exp h) >= sum_(finite I subset {s>q})
                        exp(2h w_q(I)) det(S_q(r)_(I,I)).

Divide by exp A_q(r) to define the probability of a finite subset I by its nonnegative principal minor weight; the empty minor is 1. This is normalized by (2). At fixed t=log r, A_q(exp t) is differentiable: Q_E is a locally normally convergent series with termwise derivatives, and the finite shift Gram is differentiable positive definite. Difference quotients and Fatou on the positive summands prove

    d/dt A_q(exp t) >= 2 E_t[w_q(I)]
                    >= 2 Pr_t(I nonempty)
                     = 2(1-exp(-A_q(exp t))).                  (8)

No independence is involved. Equivalently the logarithmic odds log(exp A_q-1) grow at least at rate 2 for nonconstant E. Equation (6) already gives this comparison without differentiation. The diagonal marginal of s is (S_q(I+S_q)^(-1))_(s,s): scale just the s-th index by sqrt(y) in the principal-minor expansion, differentiate at y=1, and use the rank-one determinant differentiation (or finite cofactor expansion). Thus the first expectation in (8) is a true weighted omitted-column occupation, sum_(s>q)(s-q)(S_q(I+S_q)^(-1))_(s,s). Infinite differentiation can be justified first by finite compression and then by the nonnegative principal-minor formula with one scaled coordinate. In particular this sum is finite by (8). For any T,

    integral_(-infty)^T E_t[w_q(I)] dt <= A_q(exp T)/2.

For p_q=1-exp(-A_q) the unweighted derivative satisfies p_q'>=2p_q(1-p_q). As r->0, Q_E->0 and 0<=A_q<=Q_E; for nonconstant E the positive odds comparison gives p_q->1 as r->infinity. Therefore

    integral_R p_q(t)(1-p_q(t)) dt <= 1/2.

The full spectrum of this conditional prediction loss has a radial transport constraint distinct from #108's actual-Taylor row flux. This does not bound its transition locations relative to support gaps.

## 5. Simultaneous small recovery at a sparse gap: explicit sufficient budget

Use actual F=P exp G, m=deg P, rho=max root modulus, and retain #108's gap notation. For consecutive actual supported degrees n<n', choose 1<=J<=n'-n and let g=n'-n-J+1. The actual J-shift row prefix through n+J-1 and the remaining rows have positive definite Grams B and E_tail (the tail has no kernel since an entire nonpolynomial F times a nonzero polynomial cannot be polynomial). Define ell_J=log(det(B+E_tail)/det B). Let R_* be the first radius where the largest generalized tail/prefix odds is 1. Existence and uniqueness follow from the strict radial gap flow of #108: lambda_i(r exp h)>=exp(2gh)lambda_i(r), all odds continuous and positive. The same row PSD comparison gives

    ell_J(R_* exp(-h))<=J exp(-2gh).

Here the entire function is nonpolynomial, and no zero pattern is attributed to E=exp G.

Given 0<epsilon<1 and q<=J set

    H1=log(J/epsilon)/(2g),
    H2=log^+((1+L_q(R_*)) A_q(R_*)/epsilon)/(2(J-q+1)),
    H=max(H1,H2), r=R_* exp(-H).

Here log^+(x)=max(0,log x) for x>0 and log^+(0)=0. Equations (7) and the gap flow prove jointly

    ell_J(r)<=epsilon, A_J^E(r)<=epsilon.                      (9)

One may replace H2 by the smaller computable threshold using (5) or (6), if available. This is a two-budget sufficient alignment criterion. It controls both losses on the same actual function and same radius, rather than giving unrelated cofinal subsequences.

For cofinal such r and epsilon->0, transfer the zero-free factor's prediction deficit to F by the written #107 finite-root bound (at 8271a86651488373aca07d22873be101b1d17846): whenever 2m A_J^E(r)+32(rho/r)² sum_(i=1)^m i²<=1/2,

    A_J^F(r) <= (1+4m) A_J^E(r)+64(rho/r)² sum_(i=1)^m i².

That result is derived from an exact rank-m root interpolation projection identity; it needs no root separation or density preservation under division. Combining with #108's physical actual-shift determinant comparison gives for all exterior R<=r

    Q_F(r)-Q_F(R)-2 J(n-m) log(r/R)
       <= (2+4m) epsilon+64(rho/r)² sum_(i=1)^m i².           (10)

For m=0 the comparison holds directly with upper bound 2epsilon. Here Q_F uses the reflected logarithm from #106; its finite-root radial correction cancels the mixed term exactly. Equation (10) is a concrete recovery bound conditional only on the specified radius/shift alignment. The remaining problem is to extract cofinal gaps and cutoffs with H<log R_*-T for T->infinity, AND a positive log-growth excess exceeding this upper bound. Zero upper density alone has not been shown to give the needed joint budget. In particular neither existence of arbitrarily large absolute gaps nor small ell alone is asserted to supply this.

## 6. Adversarial same-function and periodic tests

First consider F(z)=exp(z^p) with J<=p, a gap from kp to (k+1)p, and amplitude a=r^p. Shift columns are supported in disjoint residue classes, so all generalized tail/prefix odds equal

    (sum_(l>k) a^(2l)/(l!)²)/(sum_(l<=k) a^(2l)/(l!)²).

At the first median crossing a=a_*(k) one has a_*>(k+1)/2: if a<=(k+1)/2, each successive ratio of weights after k is <=1/4 and the tail is at most one third of the kth weight. Also A_J=p a²-J log I(a), where I(a)=sum a^(2l)/(l!)²<=exp(2a). Thus for a>=4, A_J>=p a²/2, so A_J<=1 implies a<4. Any radius with such small prediction loss must retreat from the first crossing by at least log((k+1)/8)/p in logarithmic radius (when k+1>8). For fixed p even cofinal small-loss radii are impossible for J<=p. The upper support density is 1/p, not zero; p can be arbitrarily large. This shows why actual gap size alone cannot enforce bounded retreat.

The stronger obstruction uses the SINGLE zero-free entire F of #105 (section 6 at b0f1e1bd9cded59142788a81fa697872c5fd1229) and the #108 small-tail/divergent-deficit circles. It has radii R_j->infinity, p_j>j²(L_j+1), exact locked prefix through H_j>=p_j² equal to T_(L_j)(z) exp((z/R_j)^p_j/4), and on |z|<=2R_j,

    |G(z)-log T_(L_j)(z)-(z/R_j)^p_j/4|<=C 2^(-j).

The prefix T has degree L_j with nonzero leading coefficient and is zero-free on |z|<=4R_j. The exact gap from L_j to p_j is valid because T(0)=1. Take J_j=floor(sqrt j) and actual row cutoff L_j+J_j-1. At any r<=2R_j, for each polynomial q of degree <J_j the model's coefficient blocks w^(l p_j) T_(L_j)(rw)q(w) are mutually orthogonal. Its full Gram is I(a) times the actual retained Gram, with a=(r/R_j)^p_j/4. The actual full Gram is between exp(-2delta_j) and exp(2delta_j) times this model Gram, delta_j=C 2^(-j), because of the uniform multiplicative approximation on the whole circle. Consequently every actual generalized odds lies between exp(-2delta_j) I(a)-1 and exp(2delta_j) I(a)-1.

Since I(1/4)<=exp(1/16)<2 and I(1)>=1+1+1/4>2, the actual first median crossing R_j^* satisfies, for all sufficiently large j,

    R_j < R_j^* < 4^(1/p_j) R_j.

This newly locates the #108 observation circles relative to their actual first crossings, not an externally selected model crossing. At r_j=R_j(4/sqrt j)^(1/p_j) the #108 proven estimates give ell_(J_j)(r_j)->0 and A_(J_j)(r_j)>=(1-o(1))p_j/j ->infinity. The estimate on A_J follows from the exact old logarithmic energy plus the new frequency p_j, its old coefficient bounded by 1/j, and a summable compact log error; see #108 section 7. By the monotonicity (6), every radius r>=r_j has A_(J_j)(r)>=A_(J_j)(r_j). Thus on the ENTIRE actual near-crossing strip

    0 <= log(R_j^*/r) <= log(sqrt j/4)/p_j

small prediction loss is impossible, even though the strip extends to a circle with small actual-tail loss up to an extra log(4)/p_j of retreat. More explicitly the distance from R_j^* to r_j lies in [log(sqrt j/4)/p_j, log(sqrt j)/p_j], and the entire interval [r_j,R_j^*] has divergent prediction deficit. This upgrades the pointwise obstruction of #108 to a full one-sided radial exclusion, using actual first-crossing localization. There are arbitrarily prescribed finite sparse horizons and growing J_j on one entire function. Its upper density is one because dense repair occurs after every horizon; it is not a Fabry counterexample. No fixed-length radial exclusion or zero-upper-density obstruction is asserted.

## 7. Verification, boundaries, residual

Finite exact rational tests exercise graph homogeneity, Schur determinant factorization, PSD radial and cutoff order, weighted principal-minor transport, scalar and norm-sensitive contraction (using rational determinant/product inequalities), and the weighted derivative comparison via exact matrix derivatives. They verify finite algebra only. Local command -v lean/lake found neither; no Lean declarations changed and no independent kernel audit of the analytic argument. Dedicated exact-head Node checker uses existing pinned checkout. No external search, outside mathematical claims, GRH premises, third-party contact, public submission, merge, priority claim or solved-status change.

Exact residual: under global zero upper Taylor-support density and finite fibers, extract compatible gap/cutoff data making (9) cofinal while a log-energy increment violates (10). The two explicit sufficient budgets improve the recovery bridge; the fixed-function strip proves that pointwise local sparsity and first-crossing proximity cannot ensure the alignment. The apex remains unresolved.
