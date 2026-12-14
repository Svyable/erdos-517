# Finite-divisor prediction deficit as a model-space projection loss

**WRITTEN supporting theorem and obstruction. Not a resolution of unrestricted Erdős 517.**

## 1. Pinned specification and dependency ledger

Read canonical Svyable/formal-conjectures AGENTS.md on main, blob 0e9ed03d43828254182649b4f99e02c3832305dd, and exact FC 517 statement, blob 41f277cb76d31a525d257cbb79e27149207ec11a. Own Challenge.lean blob a8f5f31c4ca8ac8cf3e0569374ecec127e31af83 and README blob 8e66fb5345132acf546ea1c15dc366a03d7995cb. Own root AGENTS.md returned 404. Scanned recent own PRs and read #105 at b0f1e1bd9cded59142788a81fa697872c5fd1229. Concurrent #106 appeared during this cycle; read its entire proof at e2d3624caf95dd34fe430a313e41a28cb947831a and redirected to avoid duplicating its actual-shift mask. Both #105 exact-head workflows (49294279462, 49294279050) and both #106 workflows (49300502426, 49300502381) succeeded; these are finite arithmetic and ordinary Lean checks, not analytic theorem certification. No external search or GRH premise.

Apex: strictly increasing natural n_k with n_k/k -> infinity, all a_k nonzero and HasSum (a_k z^(n_k)) (f z) at every complex z imply every complex fiber is infinite. The existing written reduction excludes nonpolynomial F=P exp G with polynomial P nonzero, G entire and zero upper density of the actual Taylor support. Subtract a finite-fiber value, remove its finite zero divisor, integrate the remaining entire logarithmic derivative. Normal convergence follows by bounding terms at a larger radius. Conversely enumerate the infinite zero-density support of such F to obtain a counterexample at zero. Neither direction is newly kernel-certified.

Backward gaps: (1) global sparsity-to-contradictory-recovery estimate, (2) transfer prediction deficits through a finite zero divisor without an uncontrolled inverse modulus or a false preservation of support under division, (3) identify the precise finite-root correction at finite prediction length. #106 handles actual support in physical-radius determinant inequalities, but its reciprocal preconditioner still needs quantitative recovery. We attack (3), prove a two-sided cutoff transfer, and combine it with the existing actual-shift recovery inequality. The decisive global gap (1) remains open.

## 2. Definitions and finite determinant identity

Let F=P exp G, with P of degree m and roots alpha_1,...,alpha_m counted with multiplicities. For r>rho=max |alpha_i| (rho=0 when m=0), put

    b_i=alpha_i/r, p(w)=prod_i(w-b_i),
    E(w)=exp(G(rw)-G(0)), V=1/E, f(w)=p(w)E(w).

E(0)=1. The f here differs from the geometric-mean-normalized F(rw) of #106 only by a constant unit phase. All Gram determinants and actual coefficient support agree. Use normalized circle L² and analytic Hardy space H², equivalently square-summable Taylor coefficient sequences. Define

    D_j(A)=det Gram(A,w A,...,w^(j-1) A), D_0=1,
    Q_E=sum_(n>=1) n|g_n|² r^(2n),
    Q_F=sum_(n>=1) n|g_n r^n-conj(s_n)/(n r^n)|²,
    s_n=sum_i alpha_i^n,
    A_j^E=Q_E-log D_j(E), A_j^F=Q_F-log D_j(f).

We use the written prediction determinant limit from #103/#104 (full argument at #104, 60a907f3a503e4b42578faca12305bf0b4965825, section 2): log D_j(E) -> Q_E and log D_j(f) -> Q_F. Its prerequisites hold because E,V and the reflected outer factor and reciprocal are analytic past the circle. That proof uses the Hilbert-Schmidt reciprocal prediction graph, trace-norm convergence of its finite Gram determinants, and the trace-class commutator path for multiplication by the analytic logarithm. It is not a Lean-certified dependency.

Assume m>=1 and let J>=0, L=J+m. Let H_L=E times the polynomials of degree <L, with orthogonal projection Pi_L in H². For an analytic function q, let rem_p q be the unique polynomial of degree <m with the same derivatives through multiplicity minus one at every root b_i. Existence and uniqueness: the jet map on m-dimensional polynomials is injective, since a polynomial in its kernel is divisible by p; the target has dimension m. This also handles repeated and zero roots. Identify rem_p q with its coefficient vector in C^m.

Define C:H² -> C^m by C h=rem_p(V h), a bounded map by bounded interior derivative evaluation and bounded analytic multiplication. Put

    K_L=C Pi_L C*, K_inf=C C*.

K_L is positive definite: C maps E times the first m monomials onto the coordinate basis. If A:C^L->H_L sends polynomial coefficients q to E q and G_L=A*A, its matrix of remainders W has columns rem_p w^j and C A=W. Thus K_L=W G_L^(-1) W*.

The change of polynomial basis from monomials to

    1,...,w^(m-1), p,wp,...,w^(J-1)p

has determinant one: its lower-right block is upper triangular with diagonal one because p is monic. Its remainder matrix is [I_m,0]. In the new basis G_L has determinant D_L(E) and lower-right block equal to the Gram of f,...,w^(J-1) f. By block elimination, the determinant of the top-left m-by-m block of its inverse equals the determinant of that lower-right block divided by det G_L (invert the Schur complement). This top-left block is K_L. Therefore the exact finite identity is

    D_J(f)=D_(J+m)(E) det K_L.                                (1)

For J=0 the same identity follows from W=I_m, and all determinants of empty matrices are one.

## 3. Infinite kernel and exact finite-root correction

The spaces H_L increase densely to H²: for any h in H², Vh lies in H², its Taylor polynomials converge in H², and multiplication by E is bounded. Consequently K_L increases to K_inf entrywise. One may identify its determinant directly:

    det K_inf = prod_i |E(b_i)|^(-2)
                 / prod_(i,j)(1-b_i conj(b_j)).               (2)

For distinct roots let T be the m-by-m Vandermonde evaluation matrix of monomials at b_i. The rows of T C are evaluation of Vh at b_i. The Gram of evaluations on H² is [1/(1-b_i conj b_j)], since the evaluation vectors are the corresponding geometric series. Thus det K_inf is det of this Gram times prod |V(b_i)|² / |det T|². To derive the needed determinant identity, multiply det[1/(1-x_i y_j)] by the product of all denominators. The resulting polynomial is alternating in each list and of degree <=m-1 in each individual variable, hence is a constant times the two Vandermonde products. The constant is one by expanding each geometric series when all x_i are small and keeping the first nonzero determinant degree (powers 0,...,m-1, by Cauchy-Binet). This proves (2) for distinct roots.

For coincident roots, the remainder map is continuous in the monic polynomial coefficients locally when all roots are in the disk. Indeed on a fixed circle |zeta|=t between the roots and the unit circle it is the coefficient vector of

    (1/(2 pi i)) integral h(zeta)
      (p(zeta)-p(w))/(p(zeta)(zeta-w)) d zeta.

The expression is polynomial in w of degree <m. Subtracting it from h(w) by Cauchy's formula shows divisibility by p inside the integration circle. Uniform evaluation bounds |h(zeta)|<=||h||_2/sqrt(1-t²) and the uniform lower bound on |p(zeta)| show operator-norm continuity for nearby polynomials. Apply to Vh and pass to the limit in the distinct-root formula. No separation of roots is needed.

Since E(b_i)=exp(G(alpha_i)-G(0)), (2) and the absolutely convergent expansion of -log(1-b_i conj b_j) give

    log det K_inf
      = -2 Re sum_i (G(alpha_i)-G(0))
          +sum_(n>=1)|s_n|²/(n r^(2n))
      = Q_F-Q_E.                                             (3)

The mixed term is independent of r. Alternatively (3) follows by taking the limit in (1) using the two written prediction identities. Thus the finite root correction to the *finite prediction deficit* is exactly

    A_J^F = A_(J+m)^E + log det K_inf - log det K_L.            (4)

All matrices in (4) are positive definite. In particular A_J^F>=A_(J+m)^E for every exterior radius and J, including coincident roots.

## 4. Model-space angles and uniform bound from prediction minima

Define the elementary inner factor B_b(w)=(w-b)/(1-conj(b)w) and B=prod_i B_(b_i). Multiplication by B_b is an isometry of H²: first use its unit circle modulus on polynomials and then density. Its range is exactly the functions vanishing at b. For the latter assertion, divide a function vanishing at b by B_b; the quotient is analytic, its radial L² norms near the unit circle are bounded since |B_b| is uniformly bounded away from zero there, and the Hardy norm is unchanged in the limit (uniform convergence of |B_b| to one). Hence

    K_B=H² orthogonal complement of B H²

is m-dimensional, with orthonormal basis

    u_i(w)=prod_(j<i) B_(b_j)(w) * sqrt(1-|b_i|²)/(1-conj(b_i)w),
    i=1,...,m.

Indeed the normalized geometric-series evaluation vector spans the complement for a single factor, and iterating the isometric decompositions gives the formula, including repeated b_i.

Since V is nowhere zero, ker C=B H². The normalized adjoint U=C* K_inf^(-1/2) is an isometry onto K_B. Therefore K_inf^(-1/2) K_L K_inf^(-1/2)=U* Pi_L U. Its eigenvalues are 1-t_i with 0<=t_i<1. They quantify exactly the failure of root interpolation vectors to lie in the weighted polynomial space. Define

    eta=sum_i t_i=sum_i ||(I-Pi_L)u_i||_2².

Then (4) becomes the exact positive rank-m identity

    A_J^F=A_(J+m)^E + sum_(i=1)^m -log(1-t_i).                 (5)

In particular the extra loss is at least eta; if eta<1 it is at most -log(1-eta), since prod_i(1-t_i)>=1-sum_i t_i by induction. This does not assume that the errors are independent.

Let e_j(E)=min_(deg q<=j,q(0)=1)||E q||_2². Its minimum exists by positive definiteness of the finite Gram. The squared norm of the constant-coefficient functional on H_(j+1) is 1/e_j; equivalently

    ||(I-Pi_(j+1))1||_2²=1-1/e_j.

Since w^(i-1) H_(L-i+1) is contained in H_L, isometry of the monomial shift implies

    ||(I-Pi_L) w^(i-1)||_2²
       <=1-1/e_(L-i)<=1-1/e_J.

Here e_j is nonincreasing. Schur complement of the Gram of E,...,w^j E gives D_(j+1)(E)/D_j(E)=e_j(E) (minimize the norm of the first vector plus the span of the last j vectors; their Gram is D_j by shift isometry). Every e_j>=1 by the constant coefficient. The determinant limit gives A_J^E=sum_(j>=J) log e_j, hence 1-1/e_J<=1-exp(-A_J^E).

Put b=rho/r. For b<=1/2, the normalized geometric-series evaluation vector k_bi satisfies ||k_bi-1||²=2(1-sqrt(1-|b_i|²))<=2b². On the circle |B_bi(w)-w|<=2b/(1-b). Telescoping the product of the unit-modulus factors and using the triangle inequality gives

    ||u_i-w^(i-1)||_2 <= sqrt(2)b+2(i-1)b/(1-b)<=4 i b.

Minkowski in the finite vector of projection residual norms therefore yields

    sqrt(eta)<=sqrt(m(1-exp(-A_J^E)))+4b sqrt(sum_(i=1)^m i²)
             =: sqrt(eta_*).                                  (6)

Whenever eta_*<1 we obtain the uniform two-sided comparison

    A_(J+m)^E <= A_J^F
               <= A_(J+m)^E-log(1-eta_*).                     (7)

This does not depend on root separation or on the huge circle minimum of E. For example if 2m A_J^E+32 b² sum i²<=1/2, then eta_*<=that bound, and -log(1-x)<=2x for 0<=x<=1/2. It follows that

    A_J^F <= (1+4m) A_J^E +64 b² sum_(i=1)^m i².

In particular for any cofinal r_j and arbitrary integers J_j>=0, A_(J_j)^E->0 implies A_(J_j)^F->0, while A_(J_j)^F->0 implies A_(J_j+m)^E->0. For m=0 these statements are identities. Thus small prediction deficits transfer through finite roots with at most a fixed cutoff offset in one direction and an explicit vanishing penalty in the other.

## 5. New actual-support recovery consequence

Retain the exact actual-shift notation of #106: the columns of the coefficient matrix C_full represent f,w f,...,w^(J-1) f (J>=1), truncated at row J+K-1. Let G=C_full* C_full, B0 be the Gram of retained rows and E_tail=G-B0. Set eta_tail=tr(G^(-1) E_tail). A covering matching in the actual shift graph has physical degree sum(i-j-m); let d_* be their maximum. If no matching exists, det B0=0 and eta_tail>=1.

For R=r exp(-h)>rho the squared-minor expansion gives det B0(r)<=exp(2h d_*) det B0(R)<=exp(2h d_*+Q_F(R)). Also det B0/G determinant ratio is >=1-eta_tail by the eigenvalue product bound. Combining these yields

    eta_tail >= [1-exp(A_J^F-Delta)]_+,
    Delta=Q_F(r)-Q_F(R)-2h d_*.

The mixed actual-Taylor/outer-reciprocal tail Z_(J,K) of #106 bounds eta_tail above, by the same triangular inverse-Gram preconditioner: G>=T_J(O)*T_J(O), so G^(-1)<=T_J(1/O)T_J(1/O)*. Inserting (7), if eta_*<1,

    Z_(J,K) >= [1-exp(A_(J+m)^E-Delta)/(1-eta_*)]_+.          (8)

This is an actual-support recovery inequality driven by the zero-free prediction deficit and an explicit finite-dimensional root penalty, rather than the sup-norm reciprocal bound U_J alone. Equation (5) supplies the exact root penalty whenever its finite Gram kernel is computed. Neither the capacity d_* nor the shift-tail matrix uses a fictitious zero pattern for E or O. The residual is to prove small zero-free prediction deficits and small actual mixed tails at compatible cutoffs from global sparsity. We have not proved this.

## 6. Adversarial tests and scope

(a) If p=w^m all roots are at zero. D_J(f)=D_J(E) by shift isometry and Q_F=Q_E. Thus the extra penalty in (5) is exactly sum_(j=J)^(J+m-1) log e_j(E), providing a boundary calibration for the finite-cutoff loss.

(b) If E=1, m=1, p=w-b, then H_L is the space of degree <L polynomials, and the compression of the evaluation vector has squared norm 1-|b|^(2L). The penalty is exactly -log(1-|b|^(2(J+1))). This illustrates the additional geometric decay when E has no prediction deficit.

(c) Small scaled roots ALONE do not make the finite-length penalty small. Fix p0>=2, a nonzero real alpha, E(z)=exp(z^p0) and F=(z-alpha)E, a genuine finite-fiber entire function. At radius r>|alpha|, E(w)=exp(r^p0 w^p0), b=alpha/r. For 0<=J<p0 the L=J+1 shifts of E are orthogonal because their supports lie in distinct residues modulo p0. All have squared norm E_circle=sum_(n>=0) r^(2p0 n)/(n!)². With the normalized evaluation vector k_b, exact projection onto these shifts yields

    ||Pi_L k_b||²=|E(b)|² (1-|b|^(2L))/E_circle.

Consequently the extra penalty in (5) is log E_circle-2 Re(alpha^p0)-log(1-|b|^(2L)), which diverges as r->infinity (E_circle>=r^(2p0)). The scaled root tends to zero. Thus the correction cannot simply be discarded at a finite cutoff based on r. The example has actual support in residues 0 and 1 mod p0 and arbitrarily long blank windows as p0 varies. Its upper density is 2/p0, not zero. No Fabry counterexample or growing-cutoff divergence claim is made.

(d) Polynomial division need not preserve zero upper density for entire functions, even with an exact zero at the division point. Take F(z)=sum_(j>=1)(z^(j²)-1)/(j²)!; it is entire by absolute geometric/factorial comparison, has support {0} union squares, and has a simple zero at 1 (derivative there positive). The entire quotient F/(z-1)=sum_(j>=1)(1+...+z^(j²-1))/(j²)! has every coefficient positive; local normal convergence follows by comparison on any larger disk. This is not asserted to have only finitely many zeros, and it is not a counterexample to #517. It explains why the recovery bound retains the actual F mask and does not replace the density hypothesis by sparsity of its zero-free factor.

## 7. Verification and residual

Exact finite rational regression checks (1), the infinite evaluation kernel via an exact finite companion/Stein equation, formula (2) including repeated roots, the PSD and trace-product comparison in (5), the squared rational version of (6), and periodic one-root projection fixtures. Finite tests verify algebra on rational polynomial fixtures, not the infinite Hardy-space argument. Local lean/lake absent (command -v checked). No Lean declarations changed; no new transitive axiom audit or kernel certification of this analytic theorem. Dedicated exact-head arithmetic replay uses the pinned checkout of earlier PRs.

Remaining decisive gap: at cofinal radii, find actual shifts satisfying a contradictory bound in (8), or a different global estimate forcing density recovery. Finite roots are now isolated as an exact finite-rank loss, but no proof that sparsity of F gives small A_J^E or Z_(J,K) has been obtained. No full resolution, external research, GRH assumptions, public submission, third-party contact, merge or priority claim.
