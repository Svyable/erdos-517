# Prediction root-moment pressure and necessary gap-alignment budgets

**WRITTEN supporting theorem, not an unrestricted solution or kernel-certified analytic proof.**

## 1. Pinned target and gap ledger

Canonical Svyable/formal-conjectures AGENTS.md on main read at blob 0e9ed03d43828254182649b4f99e02c3832305dd. Exact FC 517 source blob 41f277cb76d31a525d257cbb79e27149207ec11a. Own Challenge.lean a8f5f31c4ca8ac8cf3e0569374ecec127e31af83 and README 8e66fb5345132acf546ea1c15dc366a03d7995cb; own root AGENTS.md returned 404. Read current PR inventory through #109, full #109 proof at 1f67ace66eecf259678312262e3c56550d702e38, and scanned own Jensen, prediction, Toeplitz and power-sum PRs. Both #109 exact-head workflows succeeded (finite 49325976901 and ordinary Lean 49325976380). Neither certifies the analytic argument. No outside source or GRH hypothesis.

Apex: strictly increasing natural n_k with n_k/k -> infinity, every a_k nonzero, and HasSum (a_k z^(n_k)) (f z) for all complex z imply every complex fiber is infinite. Existing written equivalent reduction: exclude nonpolynomial F=P exp G with polynomial P nonzero, G entire, and actual Taylor support of zero upper density. Subtract a finite-fiber value, remove its finite zeros, and integrate the remaining entire logarithmic derivative; normal convergence follows by bounding terms at a larger radius. Conversely enumerate the actual infinite support. No new kernel certification of this reduction.

Backward gaps: (A) global sparsity forces a contradiction to a finite fiber; (B) compatible prediction recovery, actual-tail loss and log-growth excess on cofinal support gaps; (C) lower as well as upper budgets for the radius/cutoff retreat in #109. The previous conditional spectral theorem gives a sufficient retreat budget, not a necessary one. Select (C): use the roots of the actual optimal polynomial predictors, derive positive finite Toeplitz moment constraints from first principles, and sum the per-cutoff penalties to obtain a cubic rather than square-root moment error for bounded total prediction deficit. Then bridge to actual Taylor energy mean even through finite roots. This is independent of rectangle matching capacity and requires no reciprocal sup norm. Test actual exponential models and the single entire locked-horizon function of #105. Gap (B) remains open.

## 2. Root reflection and the prediction residual

For an analytic outer function O=exp H with H(0)=0 analytic past the closed unit disk, put H(w)=sum_(n>=1) h_n w^n and

    e_j = min_(deg p<=j, p(0)=1) ||O p||_2²,

with normalized circle L² norm. The minimum exists and is unique by positive definiteness of the polynomial Gram matrix. Also e_j>=1 by its constant coefficient.

Factor the optimal p_j as prod_(l=1)^j (1-beta_l w), padding with beta_l=0 if its degree is smaller. Every |beta_l|<=1: if |beta|>1, replace 1-beta w by 1-w/conj(beta). On the circle the original factor has modulus |beta| times the replacement, and the constant term is unchanged, strictly decreasing the norm. Thus O p_j is zero-free in the open disk, and admits a logarithm L_j with L_j(0)=0. Write c_n=n h_n and u_(j,n)=sum_l beta_l^n. The exact coefficients are

    n [w^n] L_j = c_n-u_(j,n).                                  (1)

For any 0<t<1, the mean of Re L_j(t e^(i theta)) is zero by analyticity. Since log^+ |z| <= |z-1|, Cauchy-Schwarz and Parseval give

    mean |Re L_j(t e^(i theta))|
      =2 mean log^+ |O(t e^(i theta)) p_j(t e^(i theta))|
      <=2 sqrt(e_j-1).

No boundary logarithm estimate is needed, so boundary roots of p_j are permitted. Fourier orthogonality gives t^n [w^n] L_j=2 mean(Re L_j(t e^(i theta)) exp(-in theta)). Let t increase to 1. Hence, simultaneously for all n>=1,

    |c_n-u_(j,n)| <= 4 n sqrt(e_j-1).                           (2)

This is a comparison with power sums of actual disk points, not arbitrary signed moments.

## 3. Positive root-moment tests and cumulative prediction loss

For d>=1 and v=(v_0,...,v_(d-1)) in C^d nonzero define

    gamma_n(v)=sum_(i=0)^(d-1-n) conj(v_i) v_(i+n),
    kappa(v)= -2 Re sum_(n=1)^(d-1) c_n gamma_n(v)/||v||²,
    B(v)= 8 sum_(n=1)^(d-1) n |gamma_n(v)|/||v||².

For any beta in the closed unit disk the Hermitian Toeplitz matrix with diagonal 1 and upper diagonals beta^n is PSD. For |beta|<1, expand the nonnegative density (1-|beta|²)/|1-beta exp(i theta)|² by geometric series; its Fourier moments give the matrix (or its transpose, equally PSD). For |beta|=1 the matrix is rank one. At beta=0 it is the identity. Summing these j matrices proves

    j ||v||² + 2 Re sum_n u_(j,n) gamma_n(v) >= 0.

Subtract (2) tested against the same vector. Thus for B(v)>0,

    e_j >= 1 + ((kappa(v)-j)_+/B(v))².                           (3)

If B=0 then kappa=0 and the test is trivial. This uses full compatibility of the power sums via PSD, not just |u_(j,n)|<=j. A rational test vector suffices; no numerical eigenvalue oracle is necessary.

Let D_j=det Gram(O,wO,...,w^(j-1)O), D_0=1. Schur complementation against the last j columns (their Gram is D_j by shift isometry) gives D_(j+1)/D_j=e_j. Consequently for any finite L>=J, without invoking an infinite determinant identity,

    D_L/D_J >= prod_(j=J)^(L-1) (1+((kappa-j)_+/B)²).           (4)

For the infinite prediction deficit A_J=Q-log D_J, Q=sum n|h_n|², use the existing written determinant identity of #103/#104 (full argument at 60a907f3a503e4b42578faca12305bf0b4965825, section 2): log D_L increases to Q. Its hypotheses hold for O analytic and zero-free past the circle; the proof uses the Hilbert-Schmidt reciprocal graph and trace-class commutator differentiation, not an outside determinant theorem. It is not kernel-certified. In particular A_J=sum_(j>=J) log e_j. From (4),

    A_J >= sum_(j>=J) log(1+((kappa-j)_+/B)²).                   (5)

This sum has finite support, regardless of the infinitely many coefficients of O. One may maximize over finitely many witnesses separately at each j. All finite product tests in (4) can be done with exact rational arithmetic when the log jets and witness are rational (use an upper rational bound on B for complex inputs).

Write d0=(kappa-J)_+. If d0>0, the integers j=J,...,J+floor(d0/2) have gap kappa-j>=d0/2, and there are at least d0/2 of them. Hence

    A_J >= (d0/2) log(1+d0²/(4B²)).                             (6)

If A_J<=epsilon, log(1+y)>=y/(1+y) gives d0³<=8 B² epsilon+2 epsilon d0². If d0>=4 epsilon, d0³/2<=8 B² epsilon. Thus the necessary budget is

    kappa <= J + Psi(B,epsilon),
    Psi(B,epsilon)=max(4 epsilon,(16 B² epsilon)^(1/3)).        (7)

This is a cumulative improvement over the individual error B sqrt(exp(epsilon)-1). In particular if B=O(p), epsilon bounded and p->infinity, the error is o(p). It does not require epsilon to tend to zero or a bound on high-frequency logarithmic moments. For epsilon=0 it reads kappa<=J. The same cumulative argument works for any nonnegative e_j lower bound of the form (3).

A two-coordinate witness at positions 0,p, with equal magnitudes and relative phase opposite to c_p, has kappa=|c_p| and B=4p. Therefore

    |p h_p| <= J + max(4 epsilon,(256 p² epsilon)^(1/3))
            whenever A_J<=epsilon.                             (8)

Unlike a fixed cutoff test, this uses the whole tail of prediction minima. It follows as well from the elementary disk-point bound |u_(j,p)|<=j and (2) summed over j. More than two coordinates give genuinely stronger Toeplitz constraints, as in section 6.

## 4. Actual F and exact nested-truncation data

For F=P exp G, m=deg P, rho=max |alpha_i|, r>rho, and G(z)=sum g_n z^n, use exterior outer normalization

    O_r=exp H_r, h_n(r)=g_n r^n-conj(s_n)/(n r^n),
    s_n=sum_i alpha_i^n.

Its boundary modulus is that of the actual F(rw) divided by its geometric mean, so D_J(O_r) is the actual normalized shifted Gram and A_J^F=Q_F-log D_J(O_r). Equations (2)-(8) apply directly to this A_J^F, without assuming that the outer factor or zero-free quotient retains Taylor sparsity. Root correction to c_n is exactly -conj(s_n)r^(-n), bounded by m(rho/r)^n. At a gap crossing R_*, a retreat r=R_* exp(-h)>rho with A_J^F(r)<=epsilon must satisfy

    p |g_p| R_*^p exp(-p h)
       <= J + Psi(4p,epsilon)+m(rho/r)^p.                      (9)

In particular, when the denominator is positive,

    h >= (1/p) log^+(
        p |g_p| R_*^p / (J+Psi(4p,epsilon)+m)).

The numerator is any nonzero actual logarithmic mode; if it is zero the bound is trivial. If the denominator vanishes and the numerator is positive there is no finite admissible retreat. This is a necessary counterpart to #109's sufficient budget H2. It also caps the p-th contribution to Q_E at the retreated radius by (J+Psi(4p,epsilon)+m)^2/p, so a retreat that cures prediction failure can eliminate the very growth needed for the previous log-energy test. No assertion that this mode dominates total growth is made.

The low c_n are exact stabilized root data. First remove any zero at the origin by a monomial shift (which preserves zero upper support density). Normalize the remaining F at zero. For Taylor section T_N, N>=n, the coefficients of log(T_N/T_N(0)) agree with those of log(F/F(0)) through degree N, by the formal log power series. Factoring T_N shows

    n [z^n]log(F/F(0)) = -sum_(zeta root of T_N) zeta^(-n).

The finite zero divisor contributes -sum_(alpha_i != 0) alpha_i^(-n) to this left side, so adding that sum recovers n g_n. Multiply by r^n and subtract conj(s_n) r^(-n) to obtain the exact moment c_n(r) above. All low moments can equally be computed by triangular coefficient recursion n a_n=sum_(k=1)^n c_k a_(n-k) for the normalized log series. This is exact nested-truncation transport, not an extrapolation of finite jets to control Q or the reciprocal. The actual roots of P must be known to perform the finite-root correction.

## 5. Bridge to actual Taylor-energy mean

A point evaluation of (2) supplies a second test, useful even without a single large log coefficient. For |w|=x in (0,1),

    D H(w)=sum_(l=1)^j beta_l w/(1-beta_l w)+D L_j(w),
    |D L_j(w)| <=4 sqrt(e_j-1) x/(1-x)²,

where D=w d/dw. For |z|<=x, Re(z/(1-z)) lies between -x/(1+x) and x/(1-x). For example, on |z|=x its real part is (x cos(theta)-x²)/(1-2x cos(theta)+x²), increasing in cos(theta); inside use the harmonic maximum principle. Thus the two nonnegative witnesses

    kappa_x^+ = (1-x)/x max_theta Re D H(x exp(i theta)),
    kappa_x^- = (1+x)/x max_theta (-Re D H(x exp(i theta)))

satisfy the same per-cutoff inequality (3) with B_x^+=4/(1-x) and B_x^-=4(1+x)/(1-x)², respectively. Nonnegativity follows from zero angular mean. Consequently (5)-(7) hold for these witnesses too, with B independent of the number of modes.

Take now the actual normalized outer logarithm at r and the inner physical radius R=xr>rho. Write F(z)=sum a_n z^n and define the true energy mean degree

    mu_F(R)=sum n |a_n|² R^(2n) / sum |a_n|² R^(2n).

Parseval, using actual entire coefficients, identifies this with the angular mean of Re(z F'/F) weighted by |F|²; at R>rho all terms are continuous. The polynomial factor has zP'/P=m+sum alpha_i/(z-alpha_i); the extra outer root term in D H_r(x exp(i theta)) has modulus at most m rho R/(r²-rho R). Hence pointwise on the circle

    Re D H_r(x exp(i theta))
       >= Re(z F'/F)-m-m rho/(R-rho)-m rho R/(r²-rho R).

Its maximum is at least the weighted mean of the right-hand side, and we obtain the actual-support/energy necessary condition

    (1-x)/x (mu_F(R)-m-m rho/(R-rho)-m rho R/(r²-rho R))
       <= J + Psi(4/(1-x),epsilon),                            (10)

whenever A_J^F(r)<=epsilon. No energy-spread or independence hypothesis. For a zero-free F with x=1/2 the clean bound is

    mu_F(r/2) <= J + max(4 epsilon,(1024 epsilon)^(1/3)).

For fixed m and r->infinity the finite-root corrections beyond m are o(1). This rules out the simultaneous-recovery regime J<=g0=o(mu_F(r/2)) with bounded deficit, where g0 is the actual gap length available for shifting, without having to estimate conditional Schur odds or reciprocal sup norms. More generally (10) is necessary at EVERY inward ratio x with xr>rho. It is not a statement that global Fabry sparsity forces the ruled-out gap regime; gaps and energy means can grow at very different rates. The actual-tail extraction of #108 alone is insufficient to obtain (10)'s converse. This is a distinct bridge to the actual Taylor energy, not a new capacity-only estimate.

## 6. Adversarial controls and strict gain

For E(z)=exp(A z^p), A>0 at r=1, c_p=p A and all other c_n vanish. With two coordinates the bound (8) forces J/p>=A-o(1) if p->infinity, A fixed and A_J bounded. For an alternating witness of length d on coordinates 0,p,...,(d-1)p, normalized to have norm one, gamma_(kp)=(-1)^k (d-k)/d. Thus

    kappa=2 p A (d-1)/d,
    B= (4/3) p (d²-1).

For each fixed d>=2, (7) forces liminf J/p>=2A(d-1)/d along any sequence p->infinity with bounded prediction deficit. Let d->infinity after this limit: liminf J/p>=2A. This exhibits a strict gain over the one-mode modulus test, not a sufficient recovery length. The model has initial blank window p-1 and positive density 1/p. For large A its actual energy weights on kp have successive ratio A²/(k+1)², so arbitrarily strong relative concentration around k=A follows by geometric comparison outside any fixed relative interval (take the half-interval between the mode and the tail to bound ratios uniformly). Thus relative spectral concentration does not invalidate the new test. No Fabry counterexample is claimed.

For the single zero-free entire function constructed in #105 (b0f1e1bd9cded59142788a81fa697872c5fd1229, section 6), reuse exactly its proven properties: radii R_j->infinity, p_j->infinity, g_(p_j) R_j^p_j->1/4, arbitrarily prescribed finite sparse horizons and dense recovery (upper density one). At any r>=R_j exp(-a/p_j), fixed a>=0, the magnitude |g_(p_j)|r^p_j is at least e^(-a)(1/4-o(1)). For all integer J<=e^(-a) p_j/8, the gap in (6) with B=4p_j is at least e^(-a)p_j/16 for sufficiently large j. Therefore (6) gives A_J(r)>=c_a p_j with c_a>0 uniformly over that entire range of cutoffs and radii. This conclusion does not require the exact locked gap pattern or any assertion about small actual-tail loss at those larger cutoffs. It strengthens the exclusion of bounded recovery to a linear range of J on those observation scales by a different argument. The dense-recovery construction is not a Fabry counterexample.

For a nonempty finite zero divisor, e.g. F=(z-alpha) exp(A z^p) with fixed |alpha|<1, (9) has root error at most |alpha|^p at r=1, so the two-coordinate asymptotic necessary cutoff is unchanged. The actual support of F lies in two residue classes for p>=2; no division-preservation assumption. These tests calibrate scope; none yields the global missing extraction.

## 7. Verification and residual

Exact finite rational regression tests compute Gram-minimizing predictors for polynomials zero-free past the circle, the formal log power-sum recursion, their predictor-root Toeplitz PSD minors, moment-error comparisons, finite determinant product bounds, and the actual energy-mean bridge for rational exterior-root fixtures. These are finite algebraic tests, not certification of the analytic estimate. Local command -v lean/lake found neither. No Lean declarations changed and no new transitive axiom audit; dedicated exact-head arithmetic CI follows the existing pinned checkout. No external source, GRH assumption, submission, merge, third-party contact or priority claim.

Next decisive gap: find cofinal actual support gaps and radii where the necessary budgets (7), (9), (10) conflict with the upper recovery budget and a log-growth excess, or prove a different global density recovery estimate. Equations (9)-(10) identify an explicit obstruction to automatic alignment: a sparse gap with J too small compared with inward actual energy mean cannot give bounded prediction deficit, even if its removed-row loss is tiny. There is no proof that all Fabry-sparse finite-fiber functions fall into a contradictory regime. Unrestricted #517 remains open.
