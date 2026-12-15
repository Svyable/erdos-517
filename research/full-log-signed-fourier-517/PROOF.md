# Full-log signed Fourier transport and weighted two-shift obstruction

**WRITTEN supporting inequality and obstruction. Unrestricted Erdős 517 remains open. No novelty or kernel-certification claim.**

## 1. Scan, pinned spec, and gap ledger

Read canonical Svyable/formal-conjectures AGENTS.md on main, blob 19f84f57875843da5acdab4b03d264e073ba605c, before research. Exact FC statement FormalConjectures/ErdosProblems/517.lean blob 41f277cb76d31a525d257cbb79e27149207ec11a; own Erdos517/Defs.lean blob 63197edf79ccb63958dc8e5515a92b76c4de302f. Own main 63694ece9ec11d2afb2df712e711b5bdfb64c859; own root AGENTS.md returns 404. Read own README, recent PR inventory through #123, targeted own PR inventories for entropy, Mahler, difference, Toeplitz, Hankel, minor, weighted collision and stop-loss routes, and full #123 proof at d6d21d138ea258416f670f7b7d258cb396294873. Both #123 exact-head workflows completed successfully (49473545380 and 49473545446); neither certifies its written analysis. #123 is draft and GitHub reported mergeable. No external searches or proof inputs.

Exact target: for StrictMono n with n_k/k -> infinity, all a_k != 0 and HasSum (a_k z^(n_k)) (f z) for every complex z, every complex fiber of f is infinite. Equivalently in writing, every nonpolynomial entire F=P exp G (nonzero polynomial P, entire G) has positive upper Taylor-support density. A finite fiber permits dividing by its finite zero divisor with multiplicities, then integrating the entire logarithmic derivative of the zero-free quotient on C; the exponential recovers that quotient up to a constant. The supplied series converges normally on compact disks: bound its terms at a larger radius and sum a geometric majorant using n_k>=k. Subtracting a constant changes at most one support index. Conversely an infinite support of zero upper density enumerates with n_k/k -> infinity. These translations are not newly kernel-certified.

Backward gaps, in leverage order:
1. Prove the rigidity target or construct a genuine entire counterexample of global zero upper density.
2. Extract cofinal actual shifted-row cutoffs and nontrivial logarithmic pressure with a contradictory collision/tail budget. #123's clipping test still requires simultaneous T*delta control and a nonlinear clipped-symbol Fourier collision bound.
3. Selected target: use signed bounded Fourier multipliers of the full logarithm in place of positive clipping. Derive a simultaneous weighted difference-graph obstruction for the p and 2p shifts when the logarithmic symbol is near monochromatic. Derive its exact band incidence and exceptional-set bounds.
4. Residual: actual log-active frequencies must intersect good weighted collision regimes, or persistent exceptional frequencies must force a global density rebound. Neither is supplied by sparsity alone. No qualitative Borel residue occupancy upgraded to a uniform return; no GRH theorem or assumption transferred.

## 2. Full logarithm and absolute marginal floor (rederived)

Let r>rho=max modulus of roots alpha_i of P, m=deg P, c its leading coefficient. If P constant set rho=0. Normalize f(w)=F(rw)/(c r^m exp G(0)). On probability Haar measure of the unit circle,

    |f|=|exp H|, H(w)=sum_(n>=1) h_n w^n,
    h_n=g_n r^n-conj(sum_i alpha_i^n)/(n r^n),
    X=-2 Re H, integral X=0.

This follows from |w-alpha/r|=|1-conj(alpha)w/r| and the convergent logarithm series. At fixed exterior r all symbols here are bounded. Use the actual column map Psi=(f,wf,...,w^(J-1)f), J>=1, B=Psi*Psi positive definite, Phi=Psi B^(-1/2). Let C=Phi*X Phi, a=tr(C_+)/J, b=tr(C_-)/J, d=log det B/J. Exact cancellation gives K=Phi*exp(X)Phi=B^(-1). Also d>=0: B is the Gram for the same shifts of exp H and its first J Taylor rows give a triangular determinant 1, so B dominates a positive matrix of determinant 1. (All matrix norms used below are finite-rank or finite-dimensional.)

For every real t, choose an orthonormal eigenbasis of K. In its i-th vector the angular probability expectation E_i satisfies E_i exp X=lambda_i(K)>0. Pointwise y_+<=log(1+exp y) and concavity of log give E_i(X-t)_+ <= (log lambda_i-t)_+ + log 2. Scalar Jensen gives log lambda_i>=E_i X. Since C>=-C_-, sum_i (-log lambda_i)_+<=tr C_-. The sum of log lambda_i is -Jd. Thus at t=0,

    b >= d + E_Phi X_+ - log 2,
    E_Phi Z=tr(Phi*Z Phi)/J,
    3b >= 2d+a+E_Phi |X|-2 log 2.                 (1)

The last line follows from E_Phi X=a-b. No fourth moment or independent prediction budget.

## 3. Signed multiplier transport without clipping

Write U for finite retained actual Fourier rows, R_U for their projection, A=R_U Phi, V=(I-R_U)Phi, delta=||V||_HS^2/J. A,V are contractions and ||A||_HS^2=J(1-delta). In the intended use U is the actual nonzero row set through N, not the support of exp H.

Define leverage ell_i=||row_i A||_2^2, and the reflected weighted overlap

    W_d=J^(-1) sum_(i,j in U, i-j=d) sqrt(ell_i ell_j).

Thus W_-d=W_d, W_0=1-delta. For any bounded complex symbol Z define its Fourier coefficient z_d=integral Z exp(-id theta), and

    L(Z)^2=sum_(i!=j in U)|z_(i-j)|^2,
    B(Z)=sum_(d!=0) W_d |z_d|,
    R(Z)=min(L(Z)/sqrt(J), B(Z)),
    xi_A=||XA||_HS/sqrt(J), xi_V=||XV||_HS/sqrt(J),
    tau=2 min(sqrt(delta) xi_A,sqrt(1-delta) xi_V)+sqrt(delta) xi_V.

For any measurable complex multiplier psi with |psi|<=1, put Z=X psi and M=|integral Z|. The main new inequality is

    (1-delta) M + 2d+a
      <= 3 R(X) + min(sqrt((1-delta)/J) L(Z), B(Z))
         +4 tau+2 log 2.                                      (2)

In particular this works for psi=exp(-ip theta), for which M=|x_p| and the collision weights of the test are |x_(p+d)|. No nonlinear clipping threshold or factor T*delta is required. One uniform actual weighted tail bound serves **all** such multipliers.

Proof: the compression of Z to U has entries z_(i-j). Its off-diagonal HS norm is L(Z); its diagonal is z_0 I. The trace norm of A*(Z-z_0)A is at most sqrt(J) L(Z), by contraction and rank, and also at most sum_(i!=j)|z_(i-j)| sqrt(ell_i ell_j). For the latter expand into rank-one outer products of the actual rows; a rank-one operator u v* has trace norm ||u|| ||v||. Dividing by J gives R(Z). For the trace alone, pair the off-diagonal matrix with AA*, whose HS norm is <=sqrt(J(1-delta)) because 0<=AA*<=I; this improves the HS alternative to sqrt((1-delta)/J) L(Z).

Expand Phi*Z Phi as A*ZA+A*ZV+V*ZA+V*ZV. Since |psi|<=1, ||Z A||_HS and ||Z* A||_HS are <=||X A||_HS, and similarly for V. Each cross term has trace norm at most min(||A||_HS ||XV||_HS, ||XA||_HS ||V||_HS). Tail-tail at most ||V||_HS ||XV||_HS. The trace-norm product bound follows from the dual characterization of trace norm by unitaries and HS Cauchy-Schwarz. Hence

    b <= R(X)+tau,  (mean X=0),
    |E_Phi Z-(1-delta) z_0|
       <= min(sqrt((1-delta)/J) L(Z),B(Z))+tau.

As |E_Phi Z|<=E_Phi |X|, insert these two estimates into (1). This proves (2) with no independence or relation-exclusion premise. It holds for arbitrary finite row projections, including empty U. Weighted tails can also be bounded by (2 sqrt(delta(1-delta))+delta)||X||_inf but the actual weighted expression is retained.

Two useful choices:
- A single character gives direct linear log-coefficient transport, with shifted collision L_p^2=sum_(i!=j)|x_(p+i-j)|^2 and B_p=sum_(d!=0) W_d |x_(p+d)|. If along cofinal radii |x_p|->infinity, delta=o(1), R(X)=o(|x_p|), min(sqrt((1-delta)/J)L_p,B_p)=o(|x_p|), tau=o(|x_p|), then (2) is impossible.
- To recover the whole absolute Haar mass without clipping, let psi be the Fejer convolution of sign X with K_L(theta)=|sum_(j=0)^(L-1) exp(ij theta)|^2/L. It is a real trigonometric polynomial with |psi|<=1. Expanding the square, its multiplier on frequency n is (1-|n|/L)_+. By symmetry, integral X psi=integral (K_L*X) sign X >= integral |X|-epsilon_L, where epsilon_L=(sum_n min(|n|/L,1)^2 |x_n|^2)^(1/2) by Parseval and Cauchy-Schwarz. At fixed r, epsilon_L->0 by summability. The shifted collisions of this single signed test can be computed by finite convolution, or bounded by sum_p |psi_hat(p)| L_p <= (sum_(|p|<L)L_p^2)^(1/2) using Parseval. The latter coarse bound is not claimed small; the exact mask may be preferable. In particular the approach does not trade clipping for an assumed uniform cutoff in L.

## 4. Near-monochromatic logarithm forces actual weighted row overlap

For p>=1 write

    X=x_p exp(ip theta)+conj(x_p) exp(-ip theta)+Q,
    A_p=|x_p|>0,
    Q_hat(p)=Q_hat(-p)=0.

The unshifted test for the harmonic alone has B=2 A_p W_p and L=A_p sqrt(2 m_U(p)), where m_U(d) is the ordered difference multiplicity in U. The modulated test exp(-ip theta) has diagonal x_p and a single off-diagonal frequency -2p, giving B=A_p W_(2p), L=A_p sqrt(m_U(2p)). Both identities follow immediately by Fourier orthogonality, including the reflection symmetry. For the remainder (mean zero for either test, since X has mean zero), its compressed trace norm divided by J is <= (1-delta)||Q||_inf. Applying (1) and the same decomposition directly to the harmonic plus remainder yields

    (1-delta) A_p + 2d+a
      <= A_p(6 W_p+W_(2p)) +4(1-delta)||Q||_inf
         +4 tau+2 log 2.                                   (3)

The corresponding unweighted variant replaces 6 W_p+W_(2p) by
3 sqrt(2 m_U(p)/J)+sqrt((1-delta)m_U(2p)/J). These formulas require no residue injectivity at higher multiples.

Consequently, on any sequence where A_p->infinity, delta->0 and ||Q||_inf/A_p->0, the actual weighted overlaps necessarily satisfy

    liminf (6 W_p+W_(2p)) >= 1,
    liminf (W_p+W_(2p)) >= 1/6.                             (4)

Here tau/A_p->0 by the elementary sup norm bound above. The unweighted consequence is liminf (m_U(p)+m_U(2p))/J >= 1/19 by Cauchy-Schwarz; weighted (4) is more informative for tiny retained coefficients. Indeed W_d <= sqrt(L_d^+ L_d^-), where L_d^+=J^(-1) sum_(i in U, i+d in U) ell_i, L_d^-=J^(-1) sum_(i in U, i-d in U) ell_i. Thus a constant overlap requires positive normalized leverage at both ends, not merely one nominal collision with tiny coefficients.

For actual rows through N, U subset S_N+[0,J-1], where S_N is actual supported Taylor degrees through N. Counting all representations of row pairs gives

    m_U(d) <= sum_(s,t in S_N) (J-|d-(s-t)|)_+.

When p>=J a forced p or 2p collision needs two distinct actual Taylor coefficients at a nearby difference. It does not require many such pairs, and a single pair of J-row blocks could suffice.

## 5. Deterministic comparable-band transport and its exact missing alignment

Reflection and Cauchy-Schwarz give 0<=W_d<=1-delta. Summing all differences counts every ordered pair exactly:

    sum_d W_d=(sum_i sqrt(ell_i))^2/J <= |U|(1-delta).

Consequently for any positive integer band I,

    sum_(p in I) (6 W_p+W_(2p))
        <= (7/2)(|U|-1)(1-delta)                         (5)

when U is nonempty; empty U gives zero. Both p and 2p are injective in positive integers, and positive differences carry half the nonzero sum. If H=6W_p+W_(2p), then 0<=H<=7(1-delta) and its band second moment is bounded by 7(1-delta) times the right side of (5). Markov, or the second-moment bound, controls exceptional moduli without any independence. For example the number with H>=eta>0 is at most (7/2)(|U|-1)(1-delta)/eta.

Independently the exact unweighted shifted energy incidence for any finite integer band I is

    sum_(p in I) L_p^2
       =sum_n |x_n|^2 sum_(d!=0) m_U(d) 1_(n-d in I).

Every term is nonnegative; the identity is just reindexing. In particular the log energy of active p in I having L_p>=epsilon sqrt(J)|x_p| is at most sum_(p in I)L_p^2/(epsilon^2 J). This bounds energy-weighted exceptional mass when the latter sum is controlled, without probabilistic independence. No smallness claim is made for it under Fabry alone.

If support has zero upper density, |U|<=J |S_N|. With J=J(N) such that J|S_N|/N->0, most p in a band of length comparable to N have H=o(1), for example at threshold sqrt(|U|/N) when nonzero. This is a finite statement at any chosen radius and cutoff; it does not prove the near-monochromatic active p falls in that band or the good subset, that delta is small there, or that the logarithm is near monochromatic. The precise remaining high-leverage question is to force active-log mass outside this exceptional weighted difference set on cofinal radii, or show that the repeated forced weighted overlap in (4) rebounds the **global upper density**. Merely refining clipping or treating all moduli as independent cannot discharge it.

## 6. Adversarial controls and infinite-limit interface

(a) For F(z)=exp(A z^q), A>0, integers q>J>=1, at r=1, X=-2A cos(q theta) is exactly monochromatic with A_q=A. Taylor support is q*N, initial degrees 1,...,q-1 are blank, and the J shifts are mutually orthogonal since their rows lie in distinct residue classes. Normalize by E=sum_(k>=0) A^(2k)/(k!)^2. At successive q-multiples the energy ratio is A^2/(k+1)^2, so its mass concentrates in any fixed relative band about k=A as A->infinity (geometric comparisons away from the band). With complete rows, W_q=sum_(k>=0) A^(2k+1)/(k!(k+1)!)/E ->1: use concentration of the probability weights A^(2k)/(k!)^2/E and the ratio A/(k+1), then Cauchy-Schwarz gives the upper bound 1. Similarly W_(2q)->1 using A^2/((k+1)(k+2)). For retained prefixes with delta->0 these overlaps differ from the complete ones by at most 2 sqrt(delta), by Cauchy-Schwarz applied to the omitted vector of square-root leverages. Thus (4) can be satisfied even with arbitrarily sparse local windows. Also if N<q+J-1, retained normalized energy is at most (1+A^2)/E->0, so a cutoff of small delta must contain at least the first two whole q-separated blocks and m_U(q)>=J. These are genuine zero-free functions with density 1/q, not a single fixed zero-density counterexample. In fact log-active q need not be comparable to the actual Taylor energy scale Aq. This is a concrete barrier to inferring active alignment from comparable-modulus incidence.

(b) #123's concentrated Fejer model X=A(K_m(q theta)-1) has |x_q|=A(1-1/m)>=A/2, whereas integral X_+<=A since X>=-A and integral X=0. Hence one signed character captures at least half the positive Haar log mass, even where a fixed multiple of A as clipping level captures vanishing fraction. This is a genuine advantage over clipping. It does not imply a small collision budget. The corresponding exponent is a polynomial of degree q(m-1), so its derivative recurrence prevents runs of that many consecutive zero coefficients: a zero block would propagate forever, and a nonzero polynomial F cannot satisfy F'=G'F for nonconstant polynomial G by degree comparison. Thus positive upper density, no Fabry counterexample.

(c) Stabilized finite jets: strip the zero at zero, take a degree-M Taylor section of the remaining function, with nonzero roots beta_j counted with multiplicity. Formal logarithm of normalized constant-one series and root factorization give n g_n= -sum_j beta_j^(-n)+sum_(alpha_i!=0) alpha_i^(-n), 1<=n<=M. This controls exact coefficient inputs, not the infinite tail. At fixed exterior r, Cauchy estimates at any larger R0>r and the reflected finite-divisor series bound the uniform X truncation error after L by

    2 [ M_G(R0)(r/R0)^(L+1)/(1-r/R0)
        + m(rho/r)^(L+1)/((L+1)(1-rho/r)) ].

The second term is zero for rho=0. Thus bounded multipliers preserve the uniform symbol error, and all retained collision estimates are finite algebra with explicit fixed-radius remainders. Actual shifted columns converge in HS norm from Taylor truncations by normal convergence; Gram matrices converge to positive definite B and inverse square roots converge by continuous functional calculus on a compact positive spectral interval. For the infinite overlap in (a), absolute convergence follows from Cauchy-Schwarz. None of these fixed-radius passages claims a uniform cofinal rate. Existing Borel residue classification and adaptive-doubling work remain available as open alignment tools, not assumptions of quantitative returns.

## 7. Verification and scope

Executed the exact BigInt bodies of check.js and weighted-check.js before writing those same sources to the research branch. First checker: 72 rational orthonormal frames, 82,944 retained Fourier trace comparisons, 331,776 cross-term comparisons (both weighted routes), 82,944 tail comparisons, 1,764 exact integer-band energy incidences and 1,260 harmonic collision identities. It includes all 16 row masks, zero-tail and empty-row cases, pure character and averages of two characters. Second checker: 4,096 nonnegative integer square-root-leverage fixtures, 135,168 reflection/endpoint/cap comparisons, 8,192 pair-sum and support-incidence checks and 40,960 band-total/exceptional-count checks. The tests concern exact finite algebra, not cofinal analytic extraction or proof of the general theorem.

Replay: node research/full-log-signed-fourier-517/check.js && node research/full-log-signed-fourier-517/weighted-check.js. Dedicated PR exact-head arithmetic workflow. Local command -v lean and lake returned no executable. No new Lean declarations, warning-fatal build, or transitive axiom audit for this analytic theorem; existing Lean workflow is not certification of the note. No external literature search, monitoring, submission, third-party contact, GRH premise, merge or solved-status change.

Next flip: derive a same-radius weighted log-active selection with small actual tails and collisions as in (2), or prove a density rebound in the complementary regime (4). The removal of clipping and the two-shift leverage constraint are written supporting results, not a certified reduction or resolution.
