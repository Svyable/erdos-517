# Actual-shift determinant recovery through a finite zero divisor

**WRITTEN supporting inequality and obstruction; unrestricted Erdős 517 remains open.**

## 1. Pinned specification and selected gap

Canonical Svyable/formal-conjectures AGENTS.md on main read in this cycle: blob 0e9ed03d43828254182649b4f99e02c3832305dd. Exact FC 517 source: 41f277cb76d31a525d257cbb79e27149207ec11a. Own Challenge.lean: a8f5f31c4ca8ac8cf3e0569374ecec127e31af83; README: 8e66fb5345132acf546ea1c15dc366a03d7995cb. Own root AGENTS.md returned 404. Read current own PR inventory through #105 and full #105 proof at b0f1e1bd9cded59142788a81fa697872c5fd1229. Both #105 exact-head workflows succeeded: finite 49294279462 and ordinary Lean 49294279050. These do not certify its analytic argument. Own PR scan for shift determinants, Hankel rank and matching found no actual-shift finite-divisor recovery theorem of the form below. No external literature or GRH premise.

Apex: strictly increasing n_k with n_k/k -> infinity, all a_k nonzero, and the series sums to f(z) for each complex z imply every complex fiber of f is infinite. The existing written reduction is equivalent to excluding nonpolynomial F=P exp G with polynomial P nonzero, G entire, and actual Taylor support of zero upper density. A finite fiber gives this factorization after subtracting the value, removing finitely many zeros and integrating the zero-free quotient's logarithmic derivative. The series is locally normally convergent by comparison at larger radius; the support condition is equivalent to the Fabry enumeration condition. This cycle does not newly kernel-certify either direction.

Backwards skeleton: exclude such F; obtain contradictory upper and lower recovery bounds from its actual support; preserve the finite zero divisor without replacing actual Taylor support by the outer support. #105's exact matching mask does not directly apply to the original Taylor coefficients when P has roots away from zero. Its remaining gap is a global small-recovery estimate. Selected bounded target: replace the outer graph's row mask by a finite matrix of actual shifted Taylor columns, transport its determinant in physical radius with the finite-root normalization included exactly, and give an explicit preconditioned tail charge. Attack the opposite side by testing whether zero density alone can decrease even the actual minor-degree capacity.

## 2. Exterior normalization and prediction dependency

Write F(z)=sum c_n z^n=P(z) exp G(z), m=deg P, rho=max modulus of its roots (0 if none). Write s_n=sum alpha^n and G(z)=sum g_n z^n. For r>rho, r>0, set c=|leadingCoeff(P)| exp(Re G(0)), f_r(w)=F(rw)/(c r^m), and A_n(r)=c_n r^(n-m)/c. Let

    h_n(r)=g_n r^n-conj(s_n)/(n r^n),
    O_r=exp(sum_(n>=1) h_n(r) w^n), V_r=1/O_r,
    Q_r=sum_(n>=1) n|h_n(r)|².

O_r and V_r are analytic past the unit circle, with constant one. On that circle |O_r|=|f_r| by factoring P, reflecting each factor, and expanding log(1-conj(alpha) w/r). Their circle Gram matrices of shifted columns coincide. We reuse the written infinite prediction identity of #103/#104 (full proof at 60a907f3a503e4b42578faca12305bf0b4965825, section 2):

    log D_J(f_r) <= Q_r, lim_(J->infinity) log D_J(f_r)=Q_r,
    D_J(f_r)=det Gram(f_r,w f_r,...,w^(J-1) f_r).

In that proof the graph over strictly negative frequencies has entries sum_(j=0)^(s-1) a_(k+s-j) v_j for O_r=sum a_n w^n and V_r=sum v_n w^n. The columns have square-summable norms by the analytic reciprocal tail estimate. Finite graph determinants converge in trace norm; the Toeplitz compression of O_r/conj O_r equals exp(-L*) exp(L), with L multiplication by log O_r. Its positive commutator has trace Q_r; the trace-log derivative along exp(uL*) exp(-uL) exp(-uL*) exp(uL) equals -2u Q_r by conjugation and integration of the commutator. Integration gives the stated determinant identity. This is an existing written dependency, not a Lean-certified analytic theorem.

Let A_J^pred=Q_r-log D_J(f_r). The same graph/trace-log argument gives the explicit bound

    0<=A_J^pred<=U_J:=||O_r||_inf² sum_(n>J)(n-J)|v_n|².     (1)

Indeed the omitted graph columns are negatives of O_r times shifted reciprocal tails, and trace-log loss for positive trace class additions is at most their trace. No external determinant theorem is used. All circle norms below refer to r unless another radius is specified.

## 3. Actual-shift support capacity with physical radial transport

For J>=1,K>=0 put N=J+K-1. Form the actual coefficient matrix C with row i>=0, column j=0,...,J-1, entry A_(i-j)(r), taken as zero for negative indices. Let C_0 retain rows 0,...,N, C_1 the remaining rows, and set

    G_J=C* C, B=C_0* C_0, E=C_1* C_1, G_J=B+E.

All columns lie in circle L² and G_J is positive definite: a nonzero polynomial of degree <J times the nonzero f_r cannot vanish identically. Define a finite matching graph on these J columns and N+1 rows with edge (i,j) precisely when i-j belongs to the ACTUAL Taylor support of F. For each matching covering every column, use degree sum_i(i-j-m). Let d_* be the maximum of these degrees; if no such matching exists the truncated matrix is singular, a separately handled case. We may tighten d_* to the maximum over nonzero J-row minors, independent of physical radius by their homogeneity.

Every nonzero J-row minor contains a matching covering all columns. For a fixed row set I its determinant is homogeneous in r of degree sum_(i in I)i-J(J-1)/2-mJ, including negative degrees when m>0. Cauchy-Binet expresses det B(r) as a finite sum of nonnegative terms each proportional to r^(2d), d<=d_*. This is the actual coefficient matrix, not a mask on O_r. In particular

    d_* <= J(K-m).

For R=r exp(-h)>rho, h>=0, the exact physical-radius comparison is

    det B(r) <= exp(2h d_*) det B(R)
             <= exp(2h d_*+Q_R).                          (2)

The last inequality uses B(R)<=G_J(R) and section 2, with determinants increasing in PSD order (or add epsilon I then take a limit). If the actual prefix has no supported n>L through N, every matching edge has i-j<=L, so d_*<=J(L-m). There is no assumption about a matching for every possible residue. Negative d_* is permitted.

For m=0, normalized F(0)=1, triangular elimination of the first J rows by the truncated reciprocal multiplication matrix transforms C_0 into the identity stacked over the first K rows of the prediction graph (with columns reversed relative to s). Thus det B is exactly the rectangular graph determinant of #104 in the zero-free normalization. For m>0 this triangular identification need not hold; (2) does not need it.

## 4. Exact tail probability and reciprocal preconditioner

Define the normalized removed-row trace

    eta=tr(G_J^(-1) E).

The matrix G_J^(-1/2) E G_J^(-1/2) is PSD and <=I. Write eigenvalues t_i in [0,1]. Then

    det B/det G_J=prod_(i=1)^J (1-t_i) >= 1-sum_i t_i=1-eta.

The product inequality follows by induction; it remains valid when eta>=1 because its right side is nonpositive. If eta<1 the truncated determinant is positive, and (2) gives

    A_J^pred - log(1-eta) >= Delta,
    Delta=Q_r-Q_R-2h d_*.                                (3)

Equivalently, including eta>=1,

    eta >= max(0,1-exp(A_J^pred-Delta))
        >= max(0,1-exp(U_J-Delta)).                      (4)

When no covering matching exists, B is singular and at least one t_i=1, so eta>=1 without assigning a finite d_*.

We now avoid the global inverse-minimum-modulus factor in this trace. Let T_J(O_r) be the lower triangular J-by-J coefficient matrix of multiplication by O_r truncated to rows and columns 0,...,J-1. Its inverse is exactly T_J(V_r), by convolution. Since G_J is also the Gram of shifted outer columns,

    G_J >= T_J(O_r)* T_J(O_r),
    G_J^(-1) <= T_J(V_r) T_J(V_r)*.

The inverse order follows by conjugating by the smaller positive definite matrix's square root, then inverting its eigenvalues. Hence

    eta <= Z_(J,K):=||C_1 T_J(V_r)||_HS²
         = sum_(s=0)^(J-1) sum_(i>=J+K)
              |sum_(j=s)^(J-1) A_(i-j)(r) v_(j-s)|².     (5)

This is a true mixed Taylor/reciprocal recovery tail, including cancellations and retaining original coefficient zeros. No independence of the coefficients. It is computable with finite data plus analytic tails. In particular

    Z_(J,K) <= ||V_r||_inf² sum_(n>K) min(J,n-K)|A_n(r)|²,

because truncated multiplication by V_r has operator norm at most its sup norm, and the squared Hilbert-Schmidt norm of C_1 counts exactly min(J,n-K) occurrences of each n>K. Formula (5) may be sharper than this norm bound.

Combining (4)-(5) gives the new necessary inequality

    Z_(J,K) >= [1-exp(U_J - Q_r + Q_R + 2h d_*)]_+.      (6)

If Z<1, equivalently U_J-log(1-Z)>=Delta. Thus simultaneous small U_J and mixed tail Z require a lower bound on the actual matching capacity, with finite polynomial zero divisors included. An exact determinant deficit A_J^pred may replace U_J. This is an actual-support refinement of a *necessary* joint recovery condition, not a proof that global Fabry sparsity makes either tail small. If no matching exists, Z>=eta>=1.

For rigorous finite evaluation of (5), truncate rows at i=L>=J+K and retain exact coefficients through L. For omitted i>L, the bound using ||T_J(V_r)||² gives at most

    ||T_J(V_r)||² sum_(n>L-J+1) min(J,n-(L-J+1)) |A_n(r)|².

This follows by applying the same row-count identity with the enlarged cutoff K'=L-J+1. Cauchy's estimate from any larger circle bounds the remaining series by a geometric tail. The reciprocal tail in (1) likewise admits a geometric majorant from any circle of analyticity past 1. These norm inputs must come from actual analytic control, not finite jets alone.

## 5. Exact finite-root correction

Crucially, the physical-radius difference has no mixed log/root term:

    Q_r-Q_R = sum_(n>=1) n|g_n|² (r^(2n)-R^(2n))
              -sum_(n>=1) |s_n|²/n (R^(-2n)-r^(-2n)).   (7)

Expand squares; the mixed term -2 Re(g_n s_n) is independent of r and absolutely summable since G is entire. The second sum is nonnegative and at most

    m² sum_(n>=1) (rho/R)^(2n)/n = -m² log(1-(rho/R)²),

zero if rho=0. Thus (6) preserves the original support exactly, and the only finite-root correction to physical log-energy transport is explicit and tends to zero at exterior radii R->infinity. It does not require recovering exact outer zeros from original zeros, which was the missing finite-divisor bridge in #105.

## 6. Strict finite-divisor and same-function tests

Take F(z)=(z-b) exp(z^p/4), 0<b<1/2 fixed, p a positive multiple of 3, r=1, R=1/2, J=K=p/3. Its actual prefix through J+K-1 is z-b. All matching edges have i-j<=1, and the monomial shift i=j+1 attains total degree zero after subtracting mJ=J. Thus d_*=0. By (7),

    Delta >= (p/16)(1-2^(-2p)) + log(1-4b²).

The lower bound grows as p/16-O(1). By contrast M_r=sum n² |h_n(r)|² satisfies M_r/p²->1/16 (the root correction has bounded weighted l² norm), so #104's unmasked quadratic lower bound vanishes since JK=p²/9. The original support lies in the two residue classes 0 and 1 mod p, with positive density 2/p for p>=3. This is a finite-fiber control with long exact blank windows, not a counterexample.

For the fixed-function test reuse precisely the #105 entire zero-free exp G constructed with r_j->infinity, p_j divisible by 3, L_j/p_j->0, h_(p_j)=g_(p_j) r_j^p_j->1/4 and M_j/p_j²->1/16, with locked actual prefix through H_j>=p_j² of the form T_(L_j) exp((z/r_j)^p_j/4). Multiply it by z-b, where b is real in (0,1/2) avoiding the countably many ratios c_(n-1)/c_n for nonzero c_n of exp G. Then every supported coefficient of exp G remains supported, and the new support is contained in the union of its support and the support shifted by one. Thus dense recovery still gives upper density one, while the sparse horizons give lower density zero (shrink their upper endpoint by one if desired). Its only zero is b. The prefix through J_j+K_j-1 for J_j=K_j=p_j/3 has degree <=L_j+1; therefore d_*<=J_j L_j. There is a covering matching because the new constant is nonzero. Choose

    h_j=1/sqrt(p_j(L_j+1)), R_j=r_j exp(-h_j).

Then h_j p_j->infinity, and 2 h_j J_j L_j/p_j->0. By retaining just frequency p_j in the nonnegative first sum of (7), and bounding the root correction,

    liminf Delta_j/p_j >= 1/16.

The outer M_r/p_j² still tends to 1/16 by the bounded root correction to the logarithmic derivative, so the old unmasked quadratic charge remains zero. This is the same genuine entire function at all observation radii, with one finite zero, exact arbitrarily long sparse horizons and dense recovery. It satisfies (6); it does not give simultaneous small U_J and Z, and is not a Fabry counterexample. We do not claim these are regular energy-mean circles.

## 7. Global capacity-only obstruction (even exact minors)

The actual graph capacity cannot be forced small by zero upper density alone. For any support S containing some n<=K, selecting the J rows n,n+1,...,n+J-1 gives a covering matching by i=n+j, total degree J(n-m). Hence for S with relative gaps tending to zero, this purely combinatorial lower bound nearly attains J(K-m). For S={0,1,4,9,...}, if n=floor(sqrt K)² then K-n<=2 sqrt K. Consequently even though A_S(K)=O(sqrt K), for every J>=1 and K>=1 the matching capacity is at least J(K-m-2 sqrt K).

One can strengthen this to a wall for exact nonzero minor degrees, not merely structurally allowed ones. Choose a_0=1 and positive real a_n<1/n! for positive square n, algebraically independent over the rationals. Inductively the field generated by the finitely many preceding choices is countable (rational expressions in finitely many values); its algebraic elements in R are countable as each polynomial has finitely many roots. Every nonempty interval contains uncountably many reals, so choose the next outside this set. Then the whole sequence is algebraically independent. Set remaining coefficients zero. The entire function sum a_n z^n converges absolutely on each compact disk by the exponential series bound and has global zero upper support density.

For any square n>0 and any J, the shifted coefficient minor on rows n,...,n+J-1 is a polynomial in finitely many of those a's. Its diagonal gives the monomial a_n^J with coefficient +1. Only diagonal entries use a_n; no other permutation can yield this monomial, even after specializing a_0=1. The determinant polynomial is nonzero, and algebraic independence ensures the actual minor is nonzero. Thus the maximum exact unnormalized degree for J shifts through row J+K-1 lies between J floor(sqrt K)² and JK for every J,K with K>=1. The relative loss is O(1/sqrt K), uniformly in J. This obstruction is unconditional for the degree-capacity-only strategy. We make no finite-fiber assertion for this entire function and do not apply (6) to it with a fictional finite divisor. It shows global sparsity alone, even for actual noncancelling minors, cannot supply a fixed-fraction capacity reduction. Analytic finite-fiber constraints and coefficient magnitudes must enter.

## 8. Certification and exact residual

Finite exact integer replay checks actual-shift Cauchy-Binet determinants, matching degree masks, two-radius determinant scaling, removed-row trace bound and triangular reciprocal preconditioning for reflected one-root polynomial fixtures. These verify finite algebra only; the analytic identity is reused at its written scope. Local Lean/lake not found (command -v); no Lean declarations changed and no new transitive axiom audit or independent analytic proof certification claimed. Dedicated exact-head finite checker uses the existing pinned checkout. No external search, third-party contact, submission, merge, priority claim or solved-status change.

Residual: under global zero upper Taylor-support density AND the finite-fiber condition, find cofinal r,R,J,K such that U_J and Z_(J,K)<1 are small enough to contradict (6), using magnitude-sensitive actual minors or a summable inter-scale budget. Section 7 rules out obtaining a fixed-fraction capacity loss from density alone; section 6 rules out finite-horizon sparsity alone. The finite-divisor support transfer is addressed at the level of physical-radius matching and recovery inequalities, not at the level of #105's exact compound-Poisson mask. Unrestricted #517 remains open.
