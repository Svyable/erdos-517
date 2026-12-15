# Linear nested-phase transport at all prediction cutoffs

**WRITTEN supporting theorem. Unrestricted Erdős 517 remains open.**

## 1. Pinned specification and selected gap

Read canonical Svyable/formal-conjectures AGENTS.md on main (blob 0e9ed03d43828254182649b4f99e02c3832305dd), exact FC 517 (41f277cb76d31a525d257cbb79e27149207ec11a), own Challenge.lean (a8f5f31c4ca8ac8cf3e0569374ecec127e31af83), README and NOTES on main. Scanned own recent PRs through #117 and searched own PRs for nested phase, linear phase, overlap trace and stride methods. Read #117's full proof at 2e2c7dbe5a9748d5393f94586e7a54662e1cfcb2 and relevant #101/#102/#104/#105/#97/#99 records. Both #117 exact-head workflows report success; those checks are not a Lean certification of its written analytic result. Own main has no AGENTS.md at the queried path; follow the canonical file and explicit campaign instructions.

Exact apex: for strictly increasing n_k with n_k/k -> infinity, nonzero a_k and a series summing to f(z) at every complex z, every fiber is infinite. The equivalent written rigidity target excludes nonpolynomial F=P exp G, P nonzero polynomial, G entire, with zero upper Taylor-support density. Normal convergence follows by bounding at a larger positive radius; subtracting the finite-fiber value alters at most the constant coefficient. Divide out the finitely many roots with their multiplicities, then integrate the entire logarithmic derivative of the nonvanishing quotient to obtain G. Conversely enumerate the infinite zero-density support of such an F and use its zero fiber. This is the same target as #117; no new kernel certification of the equivalence.

Backward skeleton: rigidity <- global contradictory phase and recovery costs <- a same-circle phase-vs-actual-overlap inequality plus a global extraction. Selected obligation: remove the square-root error involving the full shift dimension J in #117. This matters because the inverse-density phase pressure of #101 may be much smaller than J. The new target is a *linear absolute* error uniformly in both shift J and comparison p. No assumption of uniform return from qualitative residues, independence, or finite-jet control.

## 2. Definitions and nested subspaces

Use the normalized outer factor O=exp H from #117, H(0)=0, analytic on a neighborhood of the closed unit disk. For F=P exp G on an exterior radius r, this is the same H with h_n=g_n r^n-conj(sum alpha^n)/(n r^n), where alpha runs through the finite roots with multiplicity. Expansion of the polynomial factors gives the same boundary modulus up to normalization; the actual/outer multiplier is unimodular and commutes with all circle shifts. Thus the actual shift overlaps below are unchanged by this normalization even though Taylor support need not agree.

On circle L² let H_+ be nonnegative frequencies, H_- strictly negative, P_+ and P_- the projections, U multiplication by w. Write theta=O/conj O and b=w^J theta, J a nonnegative integer. Let W:H_+ -> L² be multiplication by b (an isometry), Q_b=WW*, A=P_+ W and B=P_- W. The positive projection A is injective with closed range: A=T_(1/conj O) M_(w^J O), the first factor invertible by the adjoint of multiplication by 1/O, the second bounded below since O and 1/O are bounded. Its orthogonal complement inside H_+ is exactly O times the polynomials of degree <J: f in H_+ orthogonal to A H_+ iff w^-J conj O (f/O) belongs to H_-, iff w^-J (f/O) belongs to H_- (multiply by the bounded coanalytic 1/conj O, which preserves H_-), iff f/O is a polynomial of degree <J. Thus if Pi is the rank-J projection onto those columns, S=P_+-Pi is the range projection of A. In particular Pi Q_b=0, because Pi is in H_+ and orthogonal to A H_+.

Define Z=A(A*A)^(-1/2), an isometry with ZZ*=S. Write
    L=L_J=tr(B*B)=sum_(n>J) (n-J)|theta_-n|².
This is finite by annular analyticity. A*A=I-B*B, and the positive block of Q_b is AA*. There are two exact nonnegative trace identities:
    S-AA*=Z B*B Z*,                 tr(S-AA*)=L;
    Z*(I-Q_b)Z=B*B.                (1)
For the second identity, W*Z=W*P_+W(A*A)^(-1/2)=(A*A)^(1/2). These calculations use bounded inverses and trace-class positive products; no finite rank approximation to the entire analytic function is assumed.

## 3. Exact linear transport for every shift

For integer p>=1 define
    S'=U^p S U^-p, Q'=U^p Q_b U^-p, Pi'=U^p Pi U^-p,
    P_p=projection onto 1,w,...,w^(p-1),
    C_(J,p)=tr(Pi Pi')=||Pi U^p Pi||_HS².

The decisive structural fact is nesting: Q'<=Q_b since w^p H_+ is a subspace of H_+ and multiplication by b commutes with U. Hence Pi Q'=0 exactly. From (1), writing Z'=U^p Z,
    0 <= D2=tr(Pi S')=tr(Z'^* Pi Z') <= tr(Z'^*(I-Q')Z')=L.
Also P_p<=P_+, so
    0 <= D1=tr(P_p(S-Q_b)P_p)=tr(P_p(S-AA*)P_p)<=L.

Using Pi'=P_+-P_p-S', and Pi=P_+-S, obtain the exact identity
    C_(J,p)=J-p+tr(P_p Q_b P_p)+D1-D2.            (2)
Both D1,D2 are bounded by L individually, not merely by a Hilbert-Schmidt distance times sqrt(J). In particular their signed difference is in [-L,L].

Define the positive phase stop-loss
    T_k=sum_(n>k) (n-k)|theta_n|², k any integer.
This converges absolutely. The diagonal of Q_b at row i is sum_(l>=0)|b_(i-l)|², so 1-(Q_b)_(i,i)=sum_(n>i)|b_n|². Summing over i>=0 gives sum_(n>=1)n|b_n|². The phase theta has winding zero: differentiate exp(H-conj H) on the circle, integrate its logarithmic angular derivative, and apply Parseval to get sum_(n in Z)n|theta_n|²=0. The b phase has winding J, so sum_(n>=1)n|b_n|²=J+L. Thus
    J-p+tr(P_p Q_b P_p)
      =J-sum_(i=0)^(p-1)(1-(Q_b)_(i,i))
      =sum_(i>=p)(1-(Q_b)_(i,i))-L
      =T_(p-J)-L.
Combining with (2) proves, simultaneously for all J>=0 and p>=1,
    0 <= T_(p-J)-C_(J,p) <= 2 L_J.                (3)

This is linear absolute transport, uniform in the ambient shift dimension and comparison shift. In particular at p=J>=1, zero winding gives T_0=E_-=sum_(n>=1)n|theta_-n|², and
    0 <= E_- - C_(J,J) <= 2 L_J <= 2 A_J.        (4)
The last step uses the written endpoint identity of #117 (A_J=-tr log(I-B*B), so L_J<=A_J). Inequality (3) itself does not require that determinant identity. It only uses the nested subspaces and zero-winding identity proved above. #117's earlier error 4 sqrt(J A_J)+2 A_J is therefore replaced by 2 A_J and the previously unproved reverse inequality C_(J,J)<=E_- is also obtained.

For comparison with the previous triangular band, set
    C_band=sum_(|k|<p)(p-|k|)|theta_(k-J)|²,
    N_p=sum_(n>J) min(p,n-J)|theta_-n|².
Splitting Q_b into its first p input columns and remaining columns gives tr(P_p Q_b P_p)=C_band+N_p, where 0<=N_p<=L. Equation (2) gives
    -L <= C_(J,p)-(J-p+C_band+N_p) <= L,
also uniform for all p. This form admits finite exact negative-mode verification.

## 4. A weaker global extraction requirement, not its proof

If R is an actual support-row projection with R U^J R=0, let eta=||(I-R)Phi||_HS² for the actual orthonormal column map Phi. Expand Phi* U^J Phi by splitting on R and use operator norms at most one to obtain C_(J,J)<=4 eta. Thus
    E_- <= 4 eta+2 A_J.                            (5)
More generally no row mask is necessary if the actual overlap is computed directly.

The contradiction target now needs only C_(J,J)=o(E_-) and A_J=o(E_-) at cofinal radii with E_->0, or eta+A_J=o(E_-) under the row mask. It does not require E_-/J bounded below or J A_J=o(E_-²), as the old square-root comparison did. This relaxes the compatibility requirement with inverse-density phase lower bounds. There is no proof here that global zero upper Taylor-support density forces those relative costs. In particular the prior fixed-J extraction cannot simply be used with a radius-adapted J.

A further exact interpretation: for a fixed circle, the actual overlaps recover the positive phase stop-loss profile uniformly in p with error at most 2L_J, which tends to zero as J grows. Since the discrete second difference of T_k is |theta_k|², one can recover every positive phase squared coefficient from second differences of the shifted overlap profile with absolute error at most 8L_J (use the three error terms and triangle inequality). This is a same-circle statement, not uniform in an unbounded radius.

## 5. Sharpness and adversarial tests

(a) Exact analytic disk model O=1/(1-a w^(2J)), 0<a<1. The only strictly negative Fourier mode of theta is theta_(-2J)=-a: expand (1-a w^(-2J))/(1-a w^(2J)). The shifted columns have disjoint residues and C_(J,J)=0, because J+j-i is between 1 and 2J-1. Therefore E_-=2J a² and L_J=J a², proving the constant 2 in (4) is exactly sharp for L. This model is not entire.

(b) Genuine entire model F=exp(a w^(2J)), a>0. Again C_(J,J)=0 by disjoint residues, with Taylor coefficients a^k/k! at multiples of 2J. At fixed J and small a, theta=exp(a(w^(2J)-w^(-2J))) gives theta_(-2J)=-a+O(a³) and all higher negative modes have total weighted square O(J a⁴). The latter follows from the Taylor remainder in a uniformly on a fixed annulus and geometric Cauchy bounds. Hence E_-=2J a²+O(J a⁴), L_J=J a²+O(J a⁴). Direct Gram calculation gives Q=2J a² and D_J=I(a)^J, I(a)=sum_(k>=0)a^(2k)/(k!)²=1+a²+O(a⁴). Thus A_J=J a²+O(J a⁴); E_-/A_J tends to 2 as a decreases to zero. No uniform smaller coefficient of A_J in (4) is possible even among zero-free entire functions. These examples have arbitrarily long exact blank windows as J grows; large amplitude instead concentrates Taylor weights near k=a by the ratio a²/(k+1)². Each member has positive support density 1/(2J), not a Fabry counterexample. They show why the prediction deficit term cannot be removed even with zero overlap.

(c) #105's same-function sparse-horizon controls remain admissible adversarial tests of (3) on each circle, including finite-divisor normalization. They do not satisfy global zero upper support density; we do not claim an adaptive cutoff for them.

## 6. Verification and residual

The checker extends #117's exact stable reciprocal polynomial fixture method. Infinite Taylor Gram autocorrelations come from a stable Stein equation, and the positive phase stop-loss is computed independently via two additional exact Stein equations. For state x_n=T^n e0 and theta_n=c x_n for n>=0, solve Y=c*c+T*YT, Z=Y+T*ZT. Then x_(k+1)* Z x_(k+1)=sum_(n>k)(n-k)|theta_n|² for k>=0. For negative k add the finite negative and zero frequencies plus the unweighted positive sum. All rational operations are exact. This directly cross-checks the negative-band and independent positive-tail formulas before comparing the actual overlap. Six extra disk fixtures attain equality. The exact leading-coefficient periodic controls are not full analytic verification of the exponential asymptotics.

Executed checker in tool JavaScript runtime: 42 fixtures, 42 Stein residuals, 236 determinant ratios, 236 phase traces, 1164 variance bands, 708 exact model-space equalities, 194 critical energy checks, 582 forced-intersection checks, 424 periodic leading-coefficient controls, 1164 independent positive-tail identities, 1164 linear stop-loss comparisons, 6 sharp disk equalities. Dedicated Node CI configured separately; do not infer a passing receipt from configuration. Local command -v lean and lake found no executables; no Lean declarations changed, no new transitive axiom audit, no kernel-certified analytic theorem. The proof uses the first-principles nested projection calculation, not a numerical or literature shortcut.

Highest-leverage residual: extract eta+A_J=o(E_-) (or the actual overlap version) under global zero upper support density at common radii and cutoffs, or derive an incompatible summable cost. The linear error makes an inverse-density phase scale potentially sufficient without normalizing by J, but does not establish such extraction. No external research, GRH premises, third-party contact, priority claim, submission, merge, or solved-status change.
