# Dual prediction rectangles and cross-radius recovery

**WRITTEN supporting theorem, not kernel-certified or an unrestricted solution.**

## Pinned specification and gap ledger

Canonical Svyable/formal-conjectures AGENTS.md on main read: blob 0e9ed03d43828254182649b4f99e02c3832305dd. Exact FC 517 source: 41f277cb76d31a525d257cbb79e27149207ec11a. Own Challenge.lean: a8f5f31c4ca8ac8cf3e0569374ecec127e31af83. Own root AGENTS.md returned 404. Read own README, recent PRs through #103 and entire #103 proof at 354805e8874cc844c00718f23c018528251d8d65. Own-PR scan for partition/Schur/rectangle/compound Poisson returned no dual prediction rectangle. #103 dedicated finite and ordinary Lean workflows both completed successfully; neither certifies its analytic theorem.

Apex: if strictly increasing natural exponents n_k satisfy n_k/k -> infinity, all a_k != 0, and the series sums to f(z) at every complex z, then every complex fiber is infinite. Absolute local uniform convergence follows by bounding the terms at a larger positive radius and using n_k>=k. A finite fiber gives F=f-w with infinite support of zero upper density (at most the constant changes). Dividing out its finitely many zeros with multiplicity and integrating the zero-free quotient's logarithmic derivative on the plane gives F=P exp G with G entire. Conversely such a nonpolynomial F with zero upper density refutes the apex at zero. This is the existing written reduction, not a new certified implication.

Backward skeleton: forbid such F; charge actual Taylor and reciprocal recovery jointly across radii; use global upper density to contradict this charge. Select the joint-cutoff bridge of #103's prediction determinants. The gap is the final sparsity-to-small-recovery estimate, not another finite-jet check. Transfer only reflection, positive marginal completion and scale transport as methods; no GRH proposition or external source imported.

## 1. Exterior outer normalization

Fix r>rho, where rho is the maximum modulus of the roots alpha of P (rho=0 for constant P). Put m=deg P, s_n=sum alpha^n, c_r=|leadingCoeff(P)| r^m exp(Re G(0)), f(w)=F(rw)/c_r and A_n=[w^n]f. Define

    h_n=g_n r^n-conj(s_n)/(n r^n), H(w)=sum_(n>=1) h_n w^n,
    O=exp H, V=1/O, Q(x)=sum_(n>=1) n|h_n|^2 x^(2n).

Both O,V are analytic past the closed unit disk and have constant one. Factoring P on the circle and expanding log(1-alpha/(rw)) proves |O|=|f|. D_J(O) denotes the Gram determinant of O,wO,...,w^(J-1)O in normalized circle L2, D_0=1. It equals the Gram of f and thus retains the actual Taylor function. Define

    A_J^pred=Q(1)-log D_J(O), B_K^pred=Q(1)-log D_K(V).

In the zero-free case normalize F(0)=1, so O=F(rw). V is the reciprocal outer factor, not the meromorphic reciprocal of F when P has roots.

## 2. Actual infinite graph and reciprocal reflection

Write O=sum a_n w^n, V=sum v_n w^n. The graph of O H_- (strictly negative frequencies) over H_- in H_- plus H_+ has entries, for k>=0,s>=1,

    R_(k,s)=sum_(j=0)^(s-1) a_(k+s-j)v_j
           =-sum_(j=s)^(k+s) a_(k+s-j)v_j.              (1)

The negative projection of multiplication by O on H_- has inverse the negative projection of multiplication by V, since analytic multiplication cannot move the omitted positive-frequency part back to negative frequencies. The second equality uses OV=1. The s-th column is minus O times the shifted reciprocal tail; hence

    sum_(s>J)||R e_s||^2 <= ||O||_inf^2 sum_(n>J)(n-J)|v_n|^2. (2)

R is Hilbert-Schmidt. The negative coordinate change on the first J basis vectors is triangular of determinant one, proving D_J(O)=det(I+R_J*R_J) for the first J columns. Define D_(J,K) by retaining also the first K rows k=0,...,K-1. Zero cutoffs give determinant one. Reciprocal reflection in (1) gives

    R(V)_(s-1,k+1)=-R(O)_(k,s).                         (3)

Transposition (without conjugation) preserves singular values, so D_(J,infty)=D_J(O), D_(infty,K)=D_K(V).

For completeness the full prediction identity of own #103 follows by trace norm convergence R_J R_J* -> RR*, using (2) and the resolvent bound ||log X-log Y||_1<=||X-Y||_1 for X,Y>=I. Let U=O/conj O. Multiplication by 1/conj O preserves H_- invertibly, so the positive block of the projection onto U H_- is R(I+R*R)^(-1)R*. By unitarity this is I-TT*, T the positive Toeplitz compression of U. With L=multiplication by H on H_+, C=[L*,L] is positive trace class with trace sum n|h_n|^2 (sum squared Hankel entries). T=e^(-L*)e^L is invertible by exact analytic/coanalytic compression. Pair the eigenvalues lambda/(1+lambda) of the graph projection with the nonzero eigenvalues lambda of RR*, and use polar decomposition of T; this gives tr log(I+RR*)=-tr log(T*T).

Set M(u)=e^(uL*)e^(-uL)e^(-uL*)e^(uL). This is T_u*T_u with uniform positive lower bound for u in [0,1]. M-I and M' are trace class, continuous in trace norm, by the uniformly smooth Fourier symbols and their Hilbert-Schmidt Hankel blocks. Differentiate the log via the resolvent integral (dominated by ||M'||_1/(b+x)^2 for the uniform lower bound b), obtaining (tr log M)'=tr(M'M^(-1)). The differentiated product groups into conjugates of L*-e^(-uL)L*e^(uL) and e^(-uL*)L e^(uL*)-L. Each is a negative integral of a conjugate of C over [0,u], of trace -u tr C. Integrating -2u tr C gives -tr log M(1)=tr C. Applying the same proof to O(xw) yields

    D_(infty,infty)(x)=exp Q(x), 0<x<=1.                (4)

All limits use the actual analytic O,V; no finite-jet extrapolation. In particular both prediction deficits are nonnegative.

## 3. Joint rectangle theorem (new)

For any finite complex matrix R, split its columns as A (first J) and B (remaining), and denote projection onto the first K rows by P_K. By block elimination and the identity I-A(I+A*A)^(-1)A*=(I+AA*)^(-1),

    det(I+R*R)/det(I+A*A)=det(I+B*(I+AA*)^(-1)B).

For each vector x, completing the square gives

    x*(I+AA*)^(-1)x = min_y (||x-Ay||^2+||y||^2)
      >= min_y (||P_K x-P_K A y||^2+||y||^2).

Apply to x=Bz and compare the determinants in PSD order (conjugate by the inverse square root of the smaller positive definite matrix). This proves

    D_(infty,infty) D_(J,K) >= D_(J,infty) D_(infty,K).  (5)

For infinite R use finite blocks and pass to the Hilbert-Schmidt limit as in section 2. This is joint marginal completion without independence.

Cauchy-Binet expands D_(J,K) as the sum of squared moduli of square minors of R, including the empty minor. For O(xw), R_(k,s)(x)=x^(k+s) R_(k,s)(1) by (1). A minor on l rows I and l columns S has squared weight x^(2d), d=sum I+sum S <= l(J+K-l)<=JK. Thus

    D_(J,K)(1)<=x^(-2JK)D_(J,K)(x)<=x^(-2JK)exp Q(x).

Combining with (4)-(5), for every h>=0 and all J,K simultaneously,

    A_J^pred+B_K^pred >= Q(1)-Q(e^(-h))-2h JK.          (6)

Put M=sum n^2|h_n|^2, W=sum n^3|h_n|^2. Since 1-e^(-y)>=y-y^2/2 for y>=0, optimizing 2h(M-JK)-2h^2 W gives

    A_J^pred+B_K^pred >= ((M-JK)_+)^2/(2W).             (7)

For W=0 use zero on the right. In particular if each deficit is <=epsilon then JK>=M-2 sqrt(epsilon W). This is a product threshold for simultaneous prediction recovery, not two separate marginal estimates.

## 4. Actual Taylor tails and finite zero divisor

The trace-log estimate and (2) give A_J^pred<=||O||_inf^2 sum_(n>J)(n-J)|v_n|^2. Apply the same to V for B_K^pred. On the circle O equals f times a constant phase and a product of inverse Blaschke factors (1-conj(b)w)/(w-b), b=alpha/r. Each factor is unimodular and has only nonpositive Laurent powers:
    -conj(b)+(1-|b|^2) sum_(l>=1)b^(l-1)w^(-l).
No such multiplier moves degrees <=N above N. Projection and multiplication therefore give ||P_>N O||_2<=||P_>N f||_2. Summing for N>=K controls the weighted tail of O by that of the original f. Consequently

    ||f||_inf^2 sum_(n>J)(n-J)|v_n|^2
      + ||V||_inf^2 sum_(n>K)(n-K)|A_n|^2
       >= ((M-JK)_+)^2/(2W).                           (8)

This bound retains the actual support of F even for finite nonempty zero divisor. At fixed r a larger circle of analyticity supplies explicit Cauchy tails, e.g. sum_(n>J)(n-J)|v_n|^2<=max_|w|=t |V|^2 t^(-2(J+1))/(1-t^(-2))^2 for t>1. Such a norm cannot be inferred from a locked finite jet.

At physical R=r e^(-h)>rho, h_n(r)e^(-nh)-h_n(R)=conj(s_n)/(nR^n)(1-e^(-2nh)). The weighted l2 triangle bound gives |sqrt(Q_r(e^(-h)))-sqrt(Q_R(1))|<=m sqrt(sum_(n>=1)(rho/R)^(2n)/n). This finite-root error vanishes for constant P.

## 5. Exact support mask and counting obstruction

For zero-free F let S,T be the actual degree supports of F,1/F (including 0). The original Gram D_J is the sum of squared J-row minors of its shifted coefficient columns. Each nonzero product in such a minor has total degree sum of selected row degrees minus J(J-1)/2 in the J-fold sumset JS. All terms in that minor have the same homogeneous degree. The graph expansion equals this convergent power series at each radius contraction, so by uniqueness its degree support is contained in JS too. The rectangle is a nonnegative subseries of both marginals; by (3) its degree support lies in B=[0,JK] intersect JS intersect KT. Writing exp Q(x)=sum_l c_l x^(2l), c_l>=0, the full graph expansion dominates every rectangle coefficient. Therefore

    A_J^pred+B_K^pred >= Q(1)-log(sum_(l in B)c_l).      (9)

The normalized c_l/exp Q(1) are an exact probability distribution, with mean M and variance W by differentiating its generating series. No independence of actual Taylor coefficients assumed. The mask is claimed only for zero-free F; (6)-(8) hold for all P.

Pure sumset counting cannot finish this route: take S the union of binary numbers with digits allowed only in even positions and those with digits allowed only in odd positions. Each subset has O(sqrt(N+1)) elements <=N (count allowed binary digits). Yet 2S=N_0 by splitting every binary expansion. Thus global zero upper density does not imply holes in even the two-fold sumset. This is a set-theoretic falsifier, not a Fabry counterexample; actual reciprocal compatibility and minor sizes matter.

## 6. Adversarial controls and remaining exact gap

For F=exp(A z^p) at r=1, A>0,p integer>=1, O and V differ by rotation, so their prediction deficits coincide. Q(1)=pA^2, M=p^2 A^2,W=p^3 A^2. For JK<=c p^2 A^2 with c<1, (7) forces joint cost >=p A^2(1-c)^2/2. At equal recovery lengths J=K and deficits <=epsilon, J^2>=p^2 A^2-2 sqrt(epsilon p^3 A^2). Actual energy on pk has successive weight ratio A^2/(k+1)^2, which gives relative concentration k/A->1 as A grows: at any fixed positive relative distance from A, the ratios over half that distance are uniformly separated from one, giving exponentially small tails versus the term at floor A by geometric summation. Thus arbitrarily concentrated energy and arbitrarily long blank windows p-1 are compatible with this charge and small positive density 1/p.

For F_L=exp(-sum_(n=1)^L z^n/n), F_L=1-z+O(z^(L+1)), while the reciprocal agrees with 1/(1-z) through L. Q(1)=sum 1/n, M=L, W=L(L+1)/2. Original blank jets can coexist with occupied reciprocal jets. Own #98/#99 same-function arbitrary-horizon controls also fall under (6)-(8); they have upper density one, and no new property of their recovery lengths is asserted.

Exact residual: find cofinal exterior radii and J,K with JK<M at which the sum of the actual weighted Taylor and reciprocal tails on the left of (8) is smaller than its right side, or exploit the sharper actual minor mask (9). There is no proof that global zero upper density supplies this choice. Neither local sparsity nor the sumset test does. The bridge is a written necessary inequality, not a Lean-certified reduction. No independence, lower-density substitution or uniform residue-return assumption.

## 7. Verification

Exact BigInt finite replay executed in the tool runtime: 960 Gram/graph comparisons, 1,296 rectangle determinant inequalities, 5,904 minor coefficient comparisons, 1,296 radial cutoff comparisons, 5,810 dual graph identities, 6,290 support mask comparisons, 1,304 outer-tail comparisons, 4,096 binary additive basis checks, plus 136,878 exact Bareiss divisions. These cover finite real integer instances only, not the infinite analytic proof. Local Lean and Lake absent; no Lean declarations changed and no new axiom audit. Dedicated exact-head finite replay planned using #103's pinned checkout. No external research, submissions, merge, third-party contact, priority claim or solved-status change. Unrestricted #517 remains open.
