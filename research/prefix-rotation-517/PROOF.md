# Prefix-rank compressed rotation pressure (517)

2026-12-13 UTC. WRITTEN analytic supporting inequality. No resolution or priority claim.

## Spec and gap ledger

Canonical AGENTS.md main blob 0e9ed03d43828254182649b4f99e02c3832305dd; exact source 517.lean blob 41f277cb76d31a525d257cbb79e27149207ec11a; HasGaps.lean blob 9e417ea87f7cc04b88e7e509d35db0f19eba90fb. Own main 5cf834053745f20239324e5d5ca9f10b33d66ce3. Target: strictly increasing n_k with n_k/k -> infinity, a_k nonzero and HasSum at every complex z imply every fiber infinite. Subtract value, remove initial monomial and scalar, factor remaining finitely many zeros, integrate entire logarithmic derivative of quotient: a counterexample gives transcendental F=P exp G with P(0)=1, G(0)=0 and zero upper Taylor-support density. Conversely such F refutes target at zero. Fixed shifts preserve density; counting between consecutive supported exponents proves Fabry equivalence. This normalization is written, not newly kernel-certified.

Scanned current open PRs through #64, read #63 and #64 proofs. #64 exact-head dedicated CI 49067769547 and baseline 49067769403 at c9a22acb0eb1ba3eb2905af131cc8652ee979384 succeeded (finite cores only). #64 full rotation determinant needs every first residue return. Selected gap: eliminate that dependency while retaining a quantitative pressure estimate and genuine tail energy. Backward ledger: (1) contradiction for fixed globally sparse F; (2) compare pressure and energy at adaptive radii; (3) remove first-return determinant costs. This note closes (3) for a DIFFERENT filter, compressed rotations interpolating a finite prefix. It does not supply a uniform moving-modulus result for the exact residue filter or close (1)-(2). No external claims or GRH assumptions.

## 1. Exact prefix compression and second moment

Let F=sum a_n z^n, a_0=1, and let 0=n_1<...<n_k<=N be ALL supported degrees through N. Choose q>N, omega=exp(2 pi i/q), and the q by k matrix V with V_(s,j)=omega^(s n_j), 0<=s<q. Its columns are orthogonal with squared norm q, by the finite geometric sum. For each k-element row subset I in increasing order define V_I and d_I=det V_I. Expansion of det(V* V) by multilinearity gives sum_I |d_I|^2=q^k: terms with repeated row index cancel, and the terms with distinct rows group into the two determinants. This same expansion works for det(V* W) with a second matrix W. Thus p_I=|d_I|^2/q^k defines a finite probability, ignoring singular I.

For nonsingular I let w_I be row 1 of V_I^(-1), and put H_I=sum_(s in I) w_(I,s) F(omega^s z). Its coefficient is a_n c_I(n), where c_I(n)=w_I v_I(n), v_s(n)=omega^(sn). In particular H_I=1 modulo z^(N+1), and sum_s w_(I,s)=1. Cramer's rule gives c_I(n)=det W_I/d_I where W replaces column 1 of V by v(n). Mixed determinant expansion yields

    sum_I p_I c_I(n) = 1_(q divides n),
    sum_I p_I |c_I(n)|^2 <= 1.                         (1)

Indeed the first sum is det(V*W)/q^k, diagonal except the replaced column, giving the indicated residue. The second sum is bounded by det(W*W)/q^k, since singular V_I may contribute to the latter but not the former. W's columns are either repeated (det zero) or orthogonal (det q^k); this includes n congruent 0 where c=1 identically. No independence of subsets, residues, or degrees is assumed.

For S>R>0 let E=sum_(n>N)|a_n|^2 S^(2n), E_I=sum_(n>N)|a_n c_I(n)|^2 S^(2n). Both finite by entire convergence and each fixed finite weight vector. Interchange the finite average and nonnegative sums to obtain E_p E_I<=E. By Cauchy-Schwarz,

    M_(H_I)(R)<=1+sqrt(E_I B), B=(R/S)^(2(N+1))/(1-(R/S)^2).

Consequently E_p log^+ M_(H_I)(R)<=log(1+sqrt(E B)) by concavity of log and Cauchy-Schwarz for the finite probabilities. This is an actual entire-tail bound, not an estimate of E from the prefix. The log mean may also be bounded using actual support in B.

The determinant cost has a matching entropy estimate:

    E_p [-log |d_I|] = (entropy(p)-k log q)/2
        <= (log binom(q,k)-k log q)/2 <= -log(k!)/2.      (2)

For completeness entropy<=log number of all row subsets by concavity of log applied to the positive-probability values 1/p_I. The factorial bound follows from binom(q,k) k!<=q^k. No independent determinant-good and tail-good choices are necessary.

## 2. Wronskian compression

Suppose F=P exp G as above. Put T(r)=mean (Re G(re^(i theta)))_+, choose 1<=r<R<S, Delta=R-r, and define

    B_P=max(1,M_P(R)),
    delta=min(Delta/2,1/(1+16 T(R) R/Delta^2)),
    C=k! (e B_P)^k prod_(h=0)^(k-1) h! delta^(-h),
    v=sum_j n_j-k(k-1)/2,
    L=(prod_j |a_(n_j)|) prod_(i<j)(n_j-n_i).

All depend on the fixed prefix/radii, not first residue returns. For each nonsingular I write f_s=F(omega^s z), G_s=G(omega^s z), and A_(h,s)=exp(-G_s) f_s^(h). The leading term of D_I=det A is of order v and magnitude L |d_I|: use the inverse constant basis V_I to produce analytic basis functions with respective leading terms a_(n_j) z^(n_j); factor z^(n_j) by columns and z^(-h) by rows in their Wronskian. The determinant of the monic falling factorial polynomials evaluated at n_j is their Vandermonde by elementary row operations. Multiplying back by det V_I and exp(-sum G_s), whose constant is one, gives the formula. Thus D_I nonzero without any independence theorem.

Fourier orthogonality and mean Re G=0 give |g_m|R^m<=4T(R) for m>=1. Summing the derivative series bounds |G_s'|<=16 T(R)R/Delta^2 on |z|<=r+Delta/2. On the delta disk centered at |z|=r, the exponent difference has modulus<=1. Cauchy's integral bounds |A_(h,s)|<=e B_P h! delta^(-h). For the replacement column H_I^(h) the bound is h! delta^(-h) max(1,M_HI(R)). Determinant expansion bounds |D_I|<=C and the replacement determinant by C max(1,M_HI(R)). The equation A(z)(w_s exp G_s(z))_s=(H_I^(h)(z))_h now gives Cramer's bound for one weight with |w_s|>=1/k (sum weights=1). This is why zero or tiny other weights introduce NO product-of-weights penalty. All rotations have the same T. Average positive logarithms to obtain

    T(r) <= log^+ M_HI(R) + 2 log C + log k
                     - log L - log |d_I| - v log r.       (3)

Specifically the mean of log^+(1/|D_I|) is bounded by log C - log(L |d_I|)-v log r: factor zeros inside the disk, use the harmonic mean for the nonzero factor and the convergent logarithm series for each interior root after extracting r/|alpha|. For circles through zeros take inner limiting circles. The constants converge and T is continuous. This reproduces the analytic steps of #64 for the new unweighted determinant.

Average (3) with the SAME p_I, then (1)-(2):

    T(r) <= log(1+sqrt(E B)) + 2 log C + log k - log L
           - v log r + (log binom(q,k)-k log q)/2.        (4)

In particular the last term can be replaced by -log(k!)/2. This is a q-independent pressure inequality whose Wronskian dimension is exactly the actual supported prefix count k, NOT q. For global Fabry sparsity k=o(N); no first supported degree beyond N occurs anywhere in the determinant penalty. One can take q=N+1; any q with prefix residues distinct works. The inequality is unconditional under the finite-fiber normalization; the proof does not assume GRH, Borel independence or a bounded return time.

## 3. Sharp obstruction and next gap

The compressed filter is NOT the exact Fourier projection at high degrees. For k=2, n_1=0,n_2=1, q>=3, every two-row minor is nonzero (distinct roots of unity). For n=2 the mean c_I(2)=0 but E_p |c_I(2)|^2=1 exactly by the determinant identities, since the replaced columns remain orthogonal. Thus the same coefficient can spend a full copy of its energy even when the exact residue filter would annihilate it. This is a variance obstruction, not an independence assumption. It occurs in genuine zero-free entire functions: prescribe T=1+z+c z^2, c!=0, and lock any blank window through M>=2 by taking F=exp([log T]_(<=M)). Formal composition gives precisely that jet. With N=1 and fixed q>=3, as S tends to zero the ratio E_p E_I(S)/E(S) tends to one by absolute convergence and the first nonzero tail degree. The fixed low jet and arbitrarily long following blanks do not force a vanishing variance factor. These functions are not Fabry counterexamples. The example does not assert sharpness of every analytic constant in (4).

Ranked residual: force (4) to fail at adaptive radii for a fixed globally sparse F, controlling the corrected prefix cost 2 log C - log L - v log r and genuine E; or combine compressed pressure with exact residue-band transport without spending a fresh tail budget per modulus. In particular k=o(N) alone does NOT imply k^2 log(1/delta)=o(T(r)), nor control the scaled product of actual prefix coefficients. Nor can (4) be substituted for the exact Fourier lower pressures in #63: (1) gives an unbiased estimator, not a lower bound on the modulus of its mean. No unconditional density conclusion.

## 4. Evidence

Executed exact Gaussian-integer determinant replay in tool runtime: {"mass":196,"mixed":4361,"energy":4361,"sharp":183,"lowerDet":196}. Fourier fixtures q=1,2,4 and auxiliary real Hadamard frames q=4,8 test mass, mixed determinant, second moment including singular exclusions, sharp cases and factorial bound. The latter frames are algebraic checks, not rotations of an entire function. Local lean/lake absent. New Lean candidates only finite scalar probability/energy consequences, not the analytic inequality. Dedicated CI uses existing pinned toolchain, strict warning policy and named transitive axiom audits. No kernel claim until exact-head replay, no submission or solved-status change.
