# Exact shifted phase-Hankel deficit and critical-cutoff variance transport

**WRITTEN supporting theorem; unrestricted Erdős 517 remains open.**

## 1. Specification and selected obligation

Read canonical Svyable/formal-conjectures AGENTS.md on main (blob 0e9ed03d43828254182649b4f99e02c3832305dd), exact FC 517 statement (41f277cb76d31a525d257cbb79e27149207ec11a), own Challenge.lean (a8f5f31c4ca8ac8cf3e0569374ecec127e31af83), README (8e66fb5345132acf546ea1c15dc366a03d7995cb). Scanned recent own PRs through #116, read full #116 at 0de5e6cdaa827e74c386c0dd8d1af6b6fa445685 and #104 at 60a907f3a503e4b42578faca12305bf0b4965825. Own PR searches for boundary/predictor, Hankel tail determinant and commutator did not locate the shifted phase-Hankel identity and critical variance transport below. Both #116 workflows completed successfully (49410979706 arithmetic; 49410979290 ordinary Lean). These do not certify the analytic theorem.

Exact apex: strictly increasing n_k with n_k/k -> infinity, all coefficients a_k nonzero, and the series sums to f(z) at every complex z, imply each complex fiber is infinite. Equivalent written target: exclude nonpolynomial F=P exp G, P nonzero polynomial, G entire, with zero upper density of actual Taylor support. Normal convergence follows by comparison at a larger positive radius and n_k>=k; after subtracting a finite-fiber value, divide out its finitely many roots with multiplicities and integrate the zero-free quotient's logarithmic derivative. Conversely enumerate the infinite zero-density Taylor support of such F and use the fiber at zero. No new kernel certification of either direction.

Backward gap ledger: global rigidity; force incompatible actual and logarithmic recovery at a comparable cutoff; quantify the cost of negative reflected phase energy at that same cutoff even if the whole angular determinant law is not close in absolute trace. The selected target is a direct finite-cutoff phase identity and a quantitative comparison between its phase band and actual shift variance, with only the endpoint prediction deficit as error. No assumption of small earlier-cutoff deficits or uniform residue return. This avoids extrapolating #116's preassigned-J tuple extraction into J comparable to the modulus.

## 2. Normalization and exact graph

Fix exterior radius r>rho=max root modulus, with rho=0 for constant P, r>0. As in #104, normalize F(rw) by its geometric mean, call the result f. Put h_n=g_n r^n-conj(s_n)/(n r^n), where s_n=sum roots alpha^n, H=sum_(n>=1) h_n w^n, O=exp H, V=1/O. Both O,V are analytic past the closed unit disk, O(0)=V(0)=1. Factor P and expand log(1-conj(alpha)w/r) to see |f|=|O| on the circle. Multiplication by f/O is unimodular there, commutes with all circle shifts, and maps the outer shifted space onto the actual shifted space. Thus shift overlap and its variance are the same for both, even though their Taylor supports need not coincide.

Use normalized circle L², H_+ the nonnegative Fourier subspace, H_- the strictly negative one, and P_+, P_- their orthogonal projections. Let U multiply by w, theta=O/conj O (a smooth unimodular function), and theta_k its Laurent Fourier coefficients. D_J is the Gram determinant of the first J shifted O (or f) columns, D_0=1, Q=sum n|h_n|², A_J=Q-log D_J.

Let T=P_+ theta|H_+ and H_0=P_- theta|H_+. T=T_(1/conj O) M_O is invertible: the first factor is the adjoint of invertible multiplication by 1/O on H_+, the second is invertible multiplication by O. H_0 is Hilbert-Schmidt, with squared norm sum_(n>=1) n|theta_-n|², finite by analyticity on an annulus. Unitarity of theta yields T*T=I-H_0*H_0.

The positive-coordinate graph of theta H_+ is K=H_0 T^(-1). To see its exact entries, use theta H_+=(1/conj O)H_+ and invert its positive projection by T_(conj O). If O=sum a_n w^n and V=sum v_n w^n,

    K_(s,k)=conj(sum_(j=s)^(k+s) a_(k+s-j) v_j)
           =-conj(sum_(j=0)^(s-1) a_(k+s-j)v_j), s>=1,k>=0.

This follows by convolution OV=1. The last sum without conjugation or minus sign is the (k,s) entry R_(k,s) of #104's graph of O H_- over H_-. For completeness, on the first J negative columns the negative-coordinate multiplication by O is triangular of determinant one; its inverse is the negative-coordinate multiplication by V. Thus the original first-J shifted Gram determinant is det(I+R_J*R_J), with R_J the first J columns of R. These entries are square-summable by the reciprocal analytic tail bound. In particular, for K_[1,J] retaining the first J negative output rows,

    det(I+K_[1,J]* K_[1,J]) = D_J.

The equality is finite-rank determinant equality for the adjoint-transpose graph (or use the nonzero singular values of a matrix and its adjoint).

We use the written full determinant identity -tr log(T*T)=Q from #104 section 2. Its proof is the following: for multiplication L by H on H_+, T=exp(-L*)exp L, and C=[L*,L] has trace Q by the squared Hankel entries. The positive path exp(uL*)exp(-uL)exp(-uL*)exp(uL) has uniform positive lower bound, trace-class difference from I and trace-class derivative, by the analytic symbols. Differentiate its trace-log using the resolvent integral; group the derivative into the two conjugated commutator integrals of trace -u tr C each. Integrating from zero to one gives -tr log(T*T)=Q. This is reuse of a written derivation, not a new Lean-certified analytic dependency.

## 3. Exact endpoint shifted Hankel determinant

Define

    H_J=P_- w^J theta|H_+, L_J=||H_J||_HS²
       =sum_(n>J)(n-J)|theta_-n|².

The matrix H_J is H_0 with its first J negative rows deleted and its remaining rows relabeled, so

    I-H_J*H_J=T*T+H_[1,J]*H_[1,J].

Here H_[1,J] denotes the deleted rows of H_0; all positive operators above have uniform positive lower bound T*T. Write M(t)=T*T+t H_[1,J]*H_[1,J] for 0<=t<=1. Since H_[1,J]=K_[1,J]T, the derivative of tr log M(t) equals

    tr(H_[1,J]*H_[1,J] M(t)^(-1))
     =tr(K_[1,J]* K_[1,J] (I+t K_[1,J]* K_[1,J])^(-1)).

The trace-log derivative follows by the resolvent integral and cyclic trace, justified by the finite-rank perturbation and uniform positive bound. Integrate to obtain

    tr log(I-H_J*H_J)-tr log(T*T)=log D_J.

Consequently the exact endpoint identity is

    A_J = -tr log(I-H_J*H_J)
        = sum_i -log(1-sigma_i(H_J)^2),                  (1)
    L_J <= A_J.

The compact positive eigenvalues are summable and bounded away from one because T is invertible. The last inequality is -log(1-x)>=x for 0<=x<1. This is the precise phase tail at the endpoint J, rather than the full unshifted phase energy or an estimate requiring small deficits at earlier prediction lengths.

## 4. Projection approximation and critical variance transport

Let Pi_J be the projection onto O times the polynomials of degree <J (the zero subspace if J=0). Put b=w^J theta, W:H_+ -> L² multiplication by b (an isometry), and Q_b=WW*. Let A=P_+ W, B=P_- W=H_J. Since A=T_(1/conj O) M_(w^J O), it is injective with closed range. Its orthogonal complement inside H_+ is exactly the Pi_J space: f in H_+ is orthogonal to range A iff P_+(w^-J conj O (f/O))=0. Multiplication by 1/conj O preserves H_-; hence this iff w^-J (f/O) is in H_-, iff f/O is polynomial of degree <J. This proves both directions, including J=0.

Set Z=A(A*A)^(-1/2), an isometry, and S=ZZ*=P_+-Pi_J. Then A*A=I-B*B. Compute S-Q_b in H_+ plus H_- blocks:

    S-AA*=Z B*B Z*, off-diagonal -AB*, -BA*, lower block -BB*.

The squared Hilbert-Schmidt norm is exactly

    2 tr((B*B)^2)+2 tr(B*B (I-B*B))=2 L_J.

The products are trace class by the Hilbert-Schmidt property of B and boundedness of A,Z. Thus

    ||Pi_J-(P_+-Q_b)||_HS² = 2 L_J.                       (2)

This finite-rank approximation needs no small earlier-cutoff prediction deficit. Both sides are actual operators; no finite jet is treated as an infinite function.

For an integer p>=1 define complex angular variance

    V_(J,p)= J-||Pi_J U^p Pi_J||_HS²
           = (1/2)||Pi_J-U^p Pi_J U^-p||_HS².

The first expression is also the variance E|sum_l w_l^p-E sum_l w_l^p|² for the angular determinant law, by its one- and two-point determinant expansions (the second is the elementary trace expansion of two rank J projections). Only the operator expression is required here. Let P_p project onto 1,w,...,w^(p-1). Since U commutes with multiplication by b,

    (P_+-Q_b)-U^p(P_+-Q_b)U^-p=P_p-b P_p conj b.

The squared Hilbert-Schmidt norm of this difference divided by 2 is p-C_(J,p), where

    C_(J,p)=||P_p b P_p||_HS²
           =sum_(|k|<p)(p-|k|)|theta_(k-J)|².

Apply the reverse triangle inequality to the two projection differences, using (2) twice, to get the new band transport estimate

    |sqrt(V_(J,p))-sqrt(p-C_(J,p))| <= 2 sqrt(L_J)
                                            <= 2 sqrt(A_J). (3)

It holds for every p>=1, not only p<J or for residue-injective rows. For p<=J the exact intersection of the shifted spaces is w^p O times polynomials of degree <J-p; the resulting forced overlap is J-p, but no artificial rank loss is imposed in (3). For finite zero divisors the actual f/O multiplier commutes with U, so V_(J,p) is exactly that of the original shifted Taylor columns, whereas theta is the normalized outer phase. The correction is already included in h_n; no assertion that O and f have identical Taylor support.

## 5. Global negative-frequency pressure at the critical cutoff

Let C_act=||Pi_J U^J Pi_J||_HS² computed on the actual columns, and E_-=sum_(n>=1) n|theta_-n|². At p=J, J>=1, C_(J,J) has weights min(n,2J-n) for 1<=n<2J. For every n>=1,

    n <= (J-|n-J|)_+ + 2(n-J)_+.

Hence E_- <= C_(J,J)+2 L_J. Equation (3), V_(J,J)=J-C_act, implies

    C_(J,J) <= C_act+4 sqrt(J L_J).

Indeed if sqrt(V)>2sqrt(L_J), expand the lower bound (sqrt(V)-2sqrt(L_J))² for J-C_(J,J); otherwise V<=4L_J and V<=4sqrt(J L_J) (use V<=J and sqrt(V)<=2sqrt(L_J)). Therefore

    E_- <= C_act +4 sqrt(J A_J)+2 A_J.                   (4)

The actual phase of a finite-divisor function includes winding m; (4) uses the outer phase, whose winding is zero. Parseval applied to theta=e^(H-conj H) and its angular derivative gives sum_k k|theta_k|²=0 by integrating D H + conj(D H), whose mean is zero. Thus E_+=E_- exactly and (4) controls the entire reflected weighted Fourier pressure. All sums converge absolutely since theta is analytic on an annulus about the circle.

In particular, if eta is the normalized leverage discarded by an actual support row projection R for which R U^J R=0, and Phi is the actual orthonormal column map, then

    ||Phi* U^J Phi||_HS
       <= ||Phi*(I-R) U^J Phi||_HS + ||Phi* R U^J (I-R)Phi||_HS
       <= 2 sqrt(eta).

This follows from ||Phi||=||R||=||U||=1 and ||(I-R)Phi||_HS²=eta. Hence

    E_-/J <= 4 eta/J +4 sqrt(A_J/J)+2 A_J/J.              (5)

Only relative, not absolute, recovery and collision budgets enter. This is a same-circle necessary condition: a uniformly positive reflected pressure E_-/J at a low-collision critical cutoff forces a positive relative prediction deficit. Conversely relative small A_J and relative small collision imply the entire weighted reflected spectrum divided by J vanishes. At a noncritical p, (3) retains its exact triangular band. No extraction of the required cofinal critical cutoffs follows from the present proof. In particular earlier fixed-J gap selection does not guarantee low collision at p=J.

## 6. Adversarial tests

(a) Exact stable reciprocal polynomial O=1/P, P(0)=1, all zeros outside the closed disk, degree m. Then theta=conj P/P has no frequencies below -m. For J>=m, H_J=0 and (1) gives A_J=0; (2) becomes an exact projection identity and (3) an exact variance formula for every p. These rational tests are analytic disk fixtures, not entire candidates; no claim of sparse entire functions from their finite jets. They show why an endpoint identity is stronger than a comparison through the sum of earlier predictor deficits, which need not vanish.

(b) Genuine entire concentrated/blank-window model F=exp(A w^p) with A=1/4, integer p>=2J. The actual shifted columns have disjoint residues modulo p and equal squared norm I(A)=sum A^(2k)/(k!)². Their shift-J overlaps vanish because J+j-i is in [1,2J-1], strictly between zero and p. Thus C_act=0 exactly, regardless of absolute tail leverage. A_J=p A²-J log I(A)<=p A². The phase coefficient theta_-p equals -A times the alternating series sum_(k>=0)(-1)^k A^(2k)/(k!(k+1)!). Terms decrease, hence |theta_-p|>=A(1-A²/2). Consequently E_->=p A²(1-A²/2)². Taking p/J->infinity shows that (4) cannot uniformly discard its linear A_J term while retaining only O(sqrt(J A_J)) and C_act. Large A instead concentrates the Taylor weights near degree pA by their successive ratio A²/(k+1)²; the overlap is still zero. The support of every such model has upper density 1/p, not zero. Arbitrarily long exact blank windows and zero critical overlap are not enough to give small relative A_J.

(c) The fixed-function sparse-horizon controls from #105 have dense recovery after each locked horizon; no claim of critical-cutoff alignment for those radii is made. Equations (1)-(5) apply to their actual analytic functions, including any finite-root multiplication, and do not bypass the global density condition.

## 7. Verification and residual

Exact rational finite tests use stable reciprocal polynomial outer factors. Their negative phase Hankel has finite size, while the infinite Taylor Gram autocorrelations are computed exactly by a stable recurrence/Stein equation, not by truncating the analytic function. Verify determinant ratio (1), shift-overlap variance (3) with squared radical comparisons, weighted pressure (4) with L_J in place of A_J, and equality when J>=m. Separate periodic fixtures stress p>2J and the linear-loss obstruction. Local command -v lean and lake found no executable; no Lean declarations changed, no new transitive axiom audit or kernel-certified analytic theorem. All analytic passages above are written; finite replay is algebraic regression, not a proof of the operator limits.

Residual highest leverage: use global zero upper Taylor-support density plus finite fibers to produce cofinal J comparable to the actual energy scale, with low critical overlap and E_-/J bounded below while A_J/J tends to zero, or obtain a contradictory global cost from (4). Previous #101/#102 phase pressure and #116 curvature provide potential inputs; their hypotheses are not asserted to align. Exact shifted phase-Hankel identity replaces the unknown phase-to-prediction endpoint bridge but does not solve that global alignment. No outside search, GRH premise, third-party contact, submission, priority claim or merge.
