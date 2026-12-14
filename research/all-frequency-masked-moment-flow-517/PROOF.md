# All-frequency masked moment flow through actual sparse gaps

**WRITTEN supporting theorem and obstruction, not a resolution of unrestricted Erdős 517.**

## 1. Scan, pinned apex, and gaps

Canonical Svyable/formal-conjectures AGENTS.md on main read, blob 0e9ed03d43828254182649b4f99e02c3832305dd. Exact FC FormalConjectures/ErdosProblems/517.lean on main, blob 41f277cb76d31a525d257cbb79e27149207ec11a. Own Challenge.lean a8f5f31c4ca8ac8cf3e0569374ecec127e31af83 and README 8e66fb5345132acf546ea1c15dc366a03d7995cb; own root AGENTS.md returned 404. Scanned recent PRs through #113, including a focused scan of own section/entropy work. Read #113 at 547ccc70ec820366a3a6d3db02f8beac6853fd25 and the gap-crossing construction of #108 at 11bc84e5cab59b4ba37cc9c8e149b0518a81389d. Both #113 exact-head workflows succeeded (49375595614 finite arithmetic, 49375595635 ordinary Lean). These do not certify the written analytic results. Rechecked recent own PRs before opening this branch. No outside source or GRH assumption.

Apex: strictly increasing n_k with n_k/k -> infinity, all a_k nonzero, and HasSum (a_k z^(n_k)) (f z) at every z imply every complex fiber of f is infinite. Existing written equivalent target: exclude nonpolynomial entire F=P exp G, P a nonzero polynomial, G entire, whose actual support has zero upper density. Subtract a finite-fiber value, remove all zeros with multiplicities and integrate the resulting entire logarithmic derivative. Normal convergence of the sparse series follows by comparison at a larger radius with n_k>=k. Conversely enumerate the infinite zero-upper-density support of such F to get a counterexample at zero. Not newly kernel-certified.

Backward ledger: (A) exclude such F; (B) find compatible recovery lengths and radii with contradictory logarithmic pressure; (C) control actual shifted-column angular moments simultaneously in the entire weighted log-frequency space on missing prefix differences. #113 gives pointwise |M_n|<=sqrt(J eta) and finite-band bounds, but summing them over all masked frequencies introduces an unbounded harmonic factor. This cycle targets (C) by splitting cross-cut and tail-tail contributions and transporting row leverage before summation. Achieve cofinal small weighted moment leakage with no frequency horizon or outward derivative norm, and prove that small tail trace alone would not suffice. (B) remains open.

## 2. Exact actual-column definitions

For any nonpolynomial entire F=sum a_n z^n (a_n=0 for n<0), J>=1 and r>0, let C_r have rows indexed i>=0, columns j=0,...,J-1, entries a_(i-j) r^i. This is the actual Taylor-shift matrix after invertible column scaling. Let G_r=C_r* C_r and Pi_r=C_r G_r^(-1) C_r*. Full column rank follows from nonvanishing of the product of nonzero analytic functions. The row vectors and their weighted first moments are square summable by Cauchy's bound at a larger radius.

For a cut after row N, let B_r=C_prefix* C_prefix, E_r=C_tail* C_tail, and eta_r=tr(G_r^(-1) E_r). Write p_i=(Pi_r)_(i,i). Thus sum p_i=J and sum_(i>N) p_i=eta_r. The actual positive angular measure of #113, the sum of squared moduli of an orthonormal basis of the shift space, has Fourier moments

    M_n(r)=sum_(i>=0) (Pi_r)_(i,i+n), n>=1.

Parseval proves this identity with absolute convergence by |Pi_(i,j)|<=sqrt(p_i p_j). Define U to be the actual nonzero-row support of C_r, independent of r, and Bmask the positive integers absent from the difference set of U intersect [0,N]. This mask includes every n>N. No uniform difference occupancy is assumed.

For finite-fiber F=P exp G, with m=deg P, rho=max root modulus (zero for constant P), and s_n=sum alpha^n over all roots with multiplicities, take r>rho and set

    h_n(r)=g_n r^n-conj(s_n)/(n r^n),
    Q_F(r)=sum n|h_n(r)|²,
    A_J(r)=Q_F(r)-log D_J(f_r),

where f_r=F(rw)/(|leadingCoeff P| r^m exp(Re G(0))) and D_J is its J-shift Gram determinant without column scaling. Reflecting the polynomial factors gives an outer analytic exp(sum h_n w^n) with the same boundary modulus. The written determinant envelope log D_J<=Q_F from #103/#104 is used at its original hypotheses. To recall the #113 dual moment argument: the squared Vandermonde angular law represents the Gram determinant by direct expansion and integration. Multiplying f_r by exp V changes its determinant by the expectation of exp(2 Re sum_l V(z_l)); Jensen gives the tangent lower bound 2 Re sum v_n M_n for the log determinant change. Compare with the quadratic upper envelope Q_F(H+V), choose an arbitrary finite polynomial V without constant term, and minimize its coefficients. This gives

    sum_(n>=1) |n conj(h_n(r))-M_n(r)|²/n <= A_J(r).          (1)

The analytic determinant envelope is a written dependency, not a kernel-certified analytic theorem. The projection estimates in sections 3-4 below are independent of that envelope and apply even to functions with infinitely many zeros.

## 3. Whole-mask cross-cut inequality (new)

Split M_n into prefix-prefix, cross-cut and tail-tail terms. For n in Bmask the prefix-prefix term is exactly zero. Write

    C_n=sum_(i<=N<i+n) Pi_(i,i+n),
    T_n=sum_(i>N) Pi_(i,i+n).

For every n>=1, the cross diagonal has at most n possible row pairs (i must belong to [N-n+1,N] intersect N_0). It also has at most s pairs, where s=|U intersect [0,N]|. Hence by Cauchy-Schwarz, for every integer L>=0,

    sum_(n>L) |C_n|²/n
       <= min(1,s/(L+1)) sum_(i<=N,j>N) |Pi_(i,j)|²
       = min(1,s/(L+1)) (eta_r-||T Pi_r T||_HS²).           (2)

Here T is the row projection onto i>N. The equality follows by taking the tail trace of Pi²=Pi and splitting the sum of squared entries. Each ordered cross pair is counted once, for n=j-i; there is no independence assumption. In particular the entire weighted cross moment norm is at most sqrt(eta_r), even when the mask contains arbitrarily many frequencies. This bound is independent of the prefix degree N and of the gap length.

The tail-tail contribution needs separate control. The counterexample in section 6 shows that eta alone cannot uniformly bound its entire weighted norm, even for zero-free entire functions.

## 4. Radial leverage transport and all-frequency theorem (new)

Assume B_R positive definite at an outer reference R and all nonzero tail rows start at i>=N+g with integer g>=1. Let x=r/R in (0,1) and let

    q_i=(C_R row i) B_R^(-1) (C_R row i)*, i>N,
    L_R=sum_(i>N) q_i=tr(B_R^(-1) E_R),
    delta=L_R x^(2g).

The sum is finite. Because C_r=diag(x^i) C_R, B_r>=x^(2N) B_R and G_r>=B_r in PSD order. Inversion reverses this order (conjugate by a positive square root and invert eigenvalues). Consequently, row by row,

    p_i(r)<=x^(2(i-N)) q_i, i>N,
    eta_r<=delta,
    sum_(i>=N+g+n) p_i(r)<=delta x^(2n), n>=1.              (3)

By projection Cauchy-Schwarz and the absence of rows N<i<N+g,

    |T_n|² <= (sum_(i>=N+g) p_i)(sum_(i>=N+g) p_(i+n))
           <= eta_r delta x^(2n).

Summing with weights 1/n yields

    sum_(n>=1) |T_n|²/n <= eta_r delta [-log(1-x²)].          (4)

For n>L replace the logarithm factor by the explicit upper bound
x^(2(L+1))/((L+1)(1-x²)), from 1/n<=1/(L+1) and a geometric series. Combining (2), (4) and the triangle inequality in weighted l² proves

    [sum_(n in Bmask) |M_n(r)|²/n]^(1/2)
       <= sqrt(eta_r-||T Pi_r T||_HS²)
              +sqrt(eta_r delta [-log(1-x²)])
       <= sqrt(delta)+delta sqrt(-log(1-x²)).               (5)

This is a single bound on the WHOLE infinite mask, not a per-band estimate with a hidden harmonic factor. No outward supremum of F or its reciprocal is used. For an explicit finite evaluation, the omitted frequencies n>L in the mask have norm at most

    sqrt(min(1,s/(L+1)) eta_r)
      +sqrt(eta_r delta x^(2(L+1))/((L+1)(1-x²))).          (6)

All infinite sums in (2)-(6) are justified by projection traces, nonnegative summation and geometric convergence. They do not require a finite Taylor truncation to determine the actual outer leverage. The trace L_R can be bounded by actual analytic tail estimates if needed, or by the exact first crossing below.

From (1) and (5), at every exterior physical radius r,

    sqrt(sum_(n in Bmask) n|h_n(r)|²)
       <= sqrt(A_J(r)) + sqrt(delta)
                        +delta sqrt(-log(1-x²)).             (7)

This holds with the original Taylor support even for a nonempty finite zero divisor. To replace h_n by g_n r^n on the left, add at most m sqrt(-log(1-(rho/r)²)) to the right, by the geometric log series and |s_n|<=m rho^n. In particular, n>N belong to the mask: (7) controls the full infinite log tail, with no upper cutoff, conditional on the prediction deficit. It also gives the necessary lower bound on A_J by subtracting the explicit leakage term and taking the positive part before squaring. It is not an upper bound on A_J.

## 5. Cofinal whole-mask extraction from global upper sparsity

Suppose F nonpolynomial entire has zero upper Taylor-support density. For each prescribed integer J>=1, choose consecutive supported n0<n1 with n1-n0>=J, N=n0+J-1 and g=n1-N. Prefix B_r is positive definite because rows n0,...,n0+J-1 have an upper triangular minor with diagonal a_(n0) r^i. Tail E_r is positive definite: if a polynomial of degree <J times F had finite support, then F would be rational entire, hence polynomial, contradiction. Thus the largest generalized tail/prefix odds lambda_max(r)=lambda_max(B_r^(-1/2) E_r B_r^(-1/2)) is continuous and positive. For R'>R, the row scaling gives B_(R')<=(R'/R)^(2N) B_R, E_(R')>=(R'/R)^(2(N+g)) E_R. Taking the maximal Rayleigh quotient gives lambda_max(R')>=(R'/R)^(2g) lambda_max(R). It tends to zero at 0 and infinity at infinity, so there is a unique first crossing R with lambda_max(R)=1. At that radius L_R<=J. This rederives the portion of #108 needed here.

Given any sequence J_l>=1 and epsilon_l->0 positive, choose consecutive support gaps beyond all earlier chosen indices with arbitrarily large g_l (global zero upper density guarantees unbounded gaps beyond every finite cutoff). For each fixed J_l also choose the cutoff so late that lambda_max(l+1)<1 at that cutoff: as N grows, E_(l+1)->0 and B_(l+1) tends to the full positive definite Gram. Hence R_l>l+1. Pick h_l=1/sqrt(g_l), x_l=exp(-h_l), r_l=x_l R_l. Then h_l->0 and r_l->infinity. As g_l->infinity with J_l held fixed during each choice,

    delta_l<=J_l exp(-2 sqrt(g_l)),
    sqrt(delta_l)+delta_l sqrt(-log(1-exp(-2/sqrt(g_l)))) ->0.

Indeed the log factor grows at most O(log(g_l+1)), e.g. 1-exp(-2/sqrt(g_l))>=1/sqrt(g_l) for g_l>=4 using exp(-u)<=1-u+u²/2. Require the displayed sum <=epsilon_l and g_l>=l² when selecting each gap. Thus, at radii an asymptotically vanishing log retreat from actual first crossings, one simultaneously obtains

    ell_l=log det(G_(r_l))/det(B_(r_l)) <=delta_l,
    [sum_(n in Bmask_l) |M_n(r_l)|²/n]^(1/2)<=epsilon_l.     (8)

For the first inequality use B_r inverse comparison and trace log(I+B_r^(-1/2) E_r B_r^(-1/2))<=tr(B_r^(-1) E_r)<=delta_l. Both conclusions are unconditional for any globally zero-density nonpolynomial entire F. The radii and gaps are selected AFTER the prescribed J_l; no assertion for arbitrary radius-dependent J(r).

If F also has finitely many zeros, (7)-(8) require at these same radii

    A_(J_l)(r_l) >= [sqrt(Q_(Bmask_l)(H_(r_l)))-epsilon_l]_+². (9)

Any proposed small-deficit sequence at these radii therefore necessarily has vanishing total masked log energy, not just vanishing energy on every individually specified dyadic band. In particular the full high-frequency log tail above N_l vanishes in that situation. This removes the independent harmonic-factor issue in extracting whole-mask pressure. However no proof that A_(J_l)(r_l)->0 or that Q_(Bmask_l) must exceed a compatible recovery budget is obtained.

## 6. Adversarial obstruction: small trace alone does not suffice

Even with J=1, arbitrarily long blank initial Taylor windows and almost all actual circle coefficient energy in the constant term, the full weighted moment leakage need not be small.

For integers p>=2 and real 0<c<b<1 use the disk-analytic nonzero function

    f(w)=1+c w^p/(1-b w^p)
        =(1-(b-c)w^p)/(1-bw^p).

It is analytic and zero-free past the closed disk. At J=1, cut N=p-1, its mask is all positive frequencies since the only retained row is 0. Write t=c²/(1-b²). The squared circle norm is 1+t, eta=t/(1+t). Exact geometric summation of coefficient correlations gives, for integer k>=1,

    M_(kp)=(c b^(k-1)+t b^k)/(1+t),
    sum_(n>=1)|M_n|²/n >= t²/(p(1+t)²) [-log(1-b²)].       (10)

Now choose integer j>=2, p=j, k0=j^6, b=1-2^(-2k0), c=2^(-k0)/j. Then t=1/(j²(2-2^(-2k0))), eta->0, and -log(1-b²)>=(2k0-1)log 2. Hence the right side of (10) grows at least as a positive constant times j. This is not a counterexample to (5), which uses a radial leverage bound.

To get genuine zero-free ENTIRE functions, expand the analytic logarithm

    H(w)=sum_(k>=1) (b^k-(b-c)^k) w^(kp)/k

and truncate at a finite k=M. For each fixed j, exp(H_truncated) converges uniformly on the unit circle to f as M->infinity, by absolute convergence of the log series. Its L² coefficient norm and the constant coefficient (one) give convergence of eta. Its normalized correlation at every fixed n converges by Cauchy-Schwarz in L². For each j choose a finite moment prefix capturing at least half the lower bound of (10), then choose M large enough that its weighted moment energy stays at least one quarter of that lower bound and its eta is at most 2t. No interchange of a changing j with the approximation limit is required. Every H_truncated has positive coefficients at p,...,Mp and no other positive powers. Its exponential has all multiples of p supported (the first mode alone contributes positively), and no other degrees. Thus the resulting entire family has exact blank windows of length p-1, tail trace tending to zero, and whole-mask moment energy diverging. Upper support density of each member is 1/p, not zero. This rules out any uniform estimate of whole-mask energy by a function of eta tending to zero, even for zero-free entire functions with concentrated coefficient energy. It is not a Fabry counterexample. In particular the geometric retreat term in (5) cannot be simply discarded based on trace-smallness at an arbitrary circle.

## 7. Verification and remaining gap

Exact rational replay uses finite real shifted coefficient matrices and rational radial contractions. It checks projection idempotence, the row leverage comparison and cumulative bound, cross-cut trace identity, the harmonic weighted cross bound, the tail-tail geometric majorant and the full finite-mask bound using the rational upper certificate -log(1-x²)<=x²/(1-x²). It also checks exact geometric correlation formulas and truncated lower bounds from section 6. These finite tests are not certification of analytic convergence or of the determinant envelope. Local command -v lean and command -v lake returned no executable; no Lean declarations changed, no new axiom audit or kernel certification. A dedicated exact-head arithmetic workflow follows the pinned checkout used by #113.

Residual: force an incompatibility between the full masked logarithmic energy in (9) and a sufficient recovery budget from #112/#113 (or directly exclude sparse finite-fiber F). The all-frequency moment leakage is now extracted from global sparsity without a harmonic horizon, but that is not small prediction deficit. The new obstruction shows why replacing radial leverage by small tail trace alone fails. No external research, GRH premise, public submission, third-party contact, merge or priority claim. Unrestricted #517 remains open.
