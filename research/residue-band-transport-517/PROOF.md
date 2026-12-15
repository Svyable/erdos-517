# Uniform multi-modulus residue-tail transport and adaptive-return collision wall

2026-12-12. WRITTEN supporting theorem and sharp obstruction. Unrestricted Erdős #517 remains open.

## Scan, specification, and backwards gap list

Read canonical Svyable/formal-conjectures main AGENTS.md blob 0e9ed03d43828254182649b4f99e02c3832305dd, unrestricted 517.lean blob 41f277cb76d31a525d257cbb79e27149207ec11a and HasGaps.lean blob 9e417ea87f7cc04b88e7e509d35db0f19eba90fb. Own main 5cf834053745f20239324e5d5ca9f10b33d66ce3; toolchain Lean v4.35.0-rc2. Exact apex: for strictly increasing n_k with n_k/k -> infinity, nonzero a_k and HasSum at every complex z, every complex fiber is infinite. Existing written equivalence: exclude transcendental entire F=P exp G, normalized P(0)=1 and G(0)=0, with zero upper Taylor-support density. Subtract the target value, remove initial monomial/scalar, factor the remaining finitely many zeros and integrate the entire logarithmic derivative of the zero-free quotient. Fixed shifts and degree-zero changes preserve zero upper density. Counting at and between consecutive support exponents proves equivalence with Fabry. Conversely any such finite-zero F falsifies the apex at zero.

Reviewed own open PR inventory through #62, especially #43 (log-sampling variance), #44-45 (cyclic product and single-modulus repair), #56 (nested-root covariance), #61 (harmonic mass), #62 (exact joint phase-sensitive interpolation), and own BOREL-RESIDUE-RIGIDITY.md. #62 dedicated exact-head CI 49057967486 and baseline 49057967398 at 414f4a6a4c20b7a9ebc4991b0cdb349e043a8f5e succeeded. These certify the named finite cores, not the analytic argument. The residue ledger is motivation only: no Borel independence claim is used as a premise here.

Ranked gap: (1) convert the global sparsity mask to simultaneously small, phase-sensitive Fourier repair budgets for a growing number of moduli, without an N-fold energy loss; (2) extract positive lower pressures for those same residues from the actual logarithmic jets and harmonic mass of a fixed finite-fiber function; (3) force violation with its actual entire-tail energy. This note attacks (1), with an explicit joint inequality uniform in the number of moduli and the common blank-return length. It also proves why a tempting adaptive normalization in (1) is false, even for globally zero-density support with all residue classes occupied infinitely often, and for one zero-free entire function with locally sparse batches. It does not settle (2) or (3). No literature search, external proof input, or GRH premise.

## 1. Exact Fourier filter and common-layer transport

Let F(z)=sum_(n>=0) a_n z^n be entire. Fix integers N>=1, 0<=b<N, L>=0, and any subset Q of the integers in [N,2N]. Assume for every q in Q,
    a_(b+kq)=0 for 1<=k<=L.
No assumption on the anchor a_b is required. Fix radii 0<r<R and allow an INDEPENDENTLY chosen point z_q on |z_q|=r for each q. Let omega_q=exp(2 pi i/q). The exact residue filter is
    R_(b,q) F(z)=(1/q) sum_(h=0)^(q-1) omega_q^(-bh) F(omega_q^h z)
               =sum_(k>=0) a_(b+kq) z^(b+kq).
The equality follows by geometric summation and absolute convergence on compact circles. Since b<q, no negative k occurs.

Write B_q=b+(L+1)q, B=b+(L+1)N, t=r/R, rho=t^N, c_n=a_n R^n and E=sum_(n>=B)|c_n|^2. This energy is finite: the Taylor series converges absolutely at R. Define the normalized complex residue defect
    D_q=(R/z_q)^B_q (R_(b,q) F(z_q)-a_b z_q^b).
The phase of z_q is retained exactly. Expanding the filter, using the common blank assumption and removing the initial factor gives
    D_q=sum_(j>=0) c_(b+(L+1+j)q) (z_q/R)^(jq).             (1)
For each fixed j put E_j=sum_(q in Q)|c_(b+(L+1+j)q)|^2. The degree map q -> b+(L+1+j)q is injective since L+1+j>0, and its image lies above or at B. Hence E_j<=E. Importantly this uses injectivity WITHIN a multiplier layer, not across different j.

**Uniform band transport theorem.**
    (sum_(q in Q)|D_q|^2)^(1/2)
       <= sum_(j>=0) rho^j sqrt(E_j)
       <= sqrt(E)/(1-rho).                                (2)
Proof: for each j, the vector in (1) has squared Euclidean norm <=rho^(2j) E_j, since q>=N. Apply the triangle inequality to a finite sum of these vectors, and let the cutoff increase. The geometric bound ensures absolute convergence in the finite-dimensional sample space. This is a deterministic shared-energy estimate; neither the degree layers nor the moduli are assumed independent. It even holds for any l2 coefficient vector with the stated mask, by Cauchy-Schwarz, without entire convergence of that witness outside R.

A useful fully quadratic version, by Cauchy-Schwarz with weights rho^j, is
    sum_(q in Q)|D_q|^2
       <= (1/(1-rho)) sum_(j>=0) rho^j E_j.                (3)
This retains actual support and repeated degree use at its correct multiplier weight. For an individual degree n, the weighted multiplicity in the last sum is
    W(n)=sum_(q in Q, q|(n-b), (n-b)/q>=L+1)
                rho^((n-b)/q-(L+1)).
Each distinct q determines a distinct integer multiplier and hence a distinct nonnegative power of rho, so W(n)<=1/(1-rho) independently of n, N, L. The exchange of the nonnegative sums is justified by finite partial sums and monotone limits. Exact finite matrices and a geometric remainder certify the weighted capacity; no divisor-distribution estimate is needed.

In particular, for any eta>0,
    #{q in Q: |R_(b,q)F(z_q)-a_b z_q^b| >= eta t^B_q}
        <= E/(eta^2(1-rho)^2).                             (4)
This follows by summing eta^2 on the exceptional set in (2). The inequality is a second moment with independently chosen sample phases, not a probabilistic independence statement. If t=exp(-c/N) for any fixed c>0, then rho=exp(-c), so the transport constant is uniform as radii approach each other at the inverse-degree scale. Separate one-modulus Cauchy bounds followed by summation could spend E once per modulus; (2) spends it only with a constant depending on rho. The leading constant cannot be below 1, even for a single coefficient at B and q=N.

A mask known only through a cutoff M can use all higher degrees as possible support. The normalized contribution of the unknown multiplier layers j>=J has Euclidean norm at most rho^J sqrt(E)/(1-rho), by exactly the same proof. To bound E itself from genuine entire-function information, any larger circle S>R gives
    sum_(n>=B)|a_n|^2 R^(2n) <= (R/S)^(2B) M_F(S)^2
by integrating |F(S exp(i theta))|^2 and using Fourier orthogonality. This is a rigorous infinite passage with an explicit cutoff; no finite jet is claimed to supply M_F(S).

## 2. Fabry supplies almost every modulus for every fixed common layer

Let S_F be the actual Taylor support and K(X)=#(S_F intersect [0,X]). For q in [N,2N] to fail the blank condition, at least one of b+kq, 1<=k<=L, lies in S_F. For each k the map q -> b+kq is injective. A union bound yields
    #bad <= L K(b+2LN).
For fixed b,L and zero upper density, this is o(N) (L=0 has no bad moduli). Thus (2)-(4) apply simultaneously to all but o(N) of a band. One can also use a growing L(N) provided the exact bound L(N) K(b+2L(N)N)=o(N) is independently established. No uniform first-return claim follows. With |Q| asymptotic to N, the mean normalized squared defect is at most E/(|Q|(1-rho)^2). This explicitly transports the Fabry mask to a growing-dimensional near-null Fourier family.

## 3. Coupling to actual log-phase pressure, without independent log energy

Suppose F=P exp G and choose an intermediate radius r<R0<R with R0 larger than all roots of P. Let G_p be the exact Taylor jet of G through degree p, with G(0)=0, recovered from F'/F-P'/P by formal division and integration. If A>=max Re G on |z|=R0, the Fourier coefficient of the nonnegative density A-Re G(R0 exp(i theta)) gives
    |g_m| R0^m <= 2A, m>=1.
Indeed the mean of the density is A, and its m-th complex Fourier coefficient is -g_m R0^m/2, so its modulus is <=A by triangle inequality. Therefore
    |G(z)-G_p(z)| <= eps := 2A (r/R0)^(p+1)/(1-r/R0)
uniformly on |z|=r. With F_p=P exp G_p, the elementary exponential series gives |F-F_p|<=M_(F_p)(r)(exp(eps)-1)=:e0 on that circle. The same bound holds for the difference of any residue projections because their averaging weights have modulus 1/q. Define
    d_q = max(0, |R_(b,q) F_p(z_q)-a_b z_q^b|-e0).
Then d_q<=|R_(b,q)F(z_q)-a_b z_q^b|, and (2) implies the explicit joint necessary pressure bound
    (1-rho)^2 sum_(q in Q) t^(-2B_q) d_q^2 <= E.          (5)

There is no independent unknown log-energy budget. Given a genuine upper bound U>=E, a known exact prefix through B-1, and b_P=prod_(beta root of P)(R0/|beta|-1)>0 (empty product 1), one can take
    A=max(0,log((sum_(n<B)|a_n| R0^n + sqrt(U C))/b_P)),
    C=(R0/R)^(2B)/(1-(R0/R)^2).
This follows by the triangle inequality, Cauchy-Schwarz on the tail, and the normalized factorization of P. The harmonic bound and interpolation of #61-62 can supply sharper pressure lower bounds in place of d_q; (5) applies to ANY valid pointwise pressure lower bounds, including joint phase information, at these independent choices of z_q. If the left side computed from U and certified lower bounds exceeds U, the proposed finite-fiber model is impossible. All error terms must be enclosed with strict margins. This is an explicit joint specialization of #62's exact Gram, not a stronger test than its fully joint positive-semidefinite condition. It avoids solving an increasing-dimensional Gram optimization and has a dimension-free multiplier-layer proof.

The hard residual is that d_q may vanish, and U may be very large at a moving radius. The normalized upper bound itself is not a positive lower pressure. No quantitative positive-density or unconditional resolution is inferred from (5).

## 4. Adaptive first-return normalization is false

It is tempting to replace the common layer L+1 by the individually first supported return k_q of each modulus. The degree map within a fixed offset layer j then need not be injective. In fact the corresponding normalized operator can have squared norm >=|Q|, even when every modulus has arbitrarily long blank-return windows.

For Q=[N,2N], let H=b+M where M is a sufficiently large positive multiple of the least common multiple of all q in Q. Suppose the only supported degree at or above N and through H is H, and a_b!=0 with b<N. Then the first supported return in every anchor class is the SAME H. For the normalized operator using B_q=H (i.e. adaptive first returns), the column indexed by H is the vector of ones, regardless of the phases z_q. Testing the unit coefficient vector at H gives squared norm at least |Q|. No absolute gap, large return index, or disjointness of moduli makes this normalization dimension-free. In contrast the common-layer proof always uses distinct baseline degrees b+(L+1)q. This is an exact collision of degree labels, not a near-collision numerical issue.

**Fixed globally sparse support obstruction.** Fix b=1. Construct integers N_j>all previous block endpoints, increasing to infinity, and H_j=1+M_j where M_j is a multiple of every integer in [N_j,2N_j], chosen so H_j>=j^4 and H_j>2N_j. Take S={0,1} union all integer blocks [H_j,H_j+j]. Choose N_j>=2 and H_j increasing. At stage j no earlier support above N_j exists; the first supported return from 1 for every q in its band is H_j. Every residue class modulo every fixed positive q occurs in infinitely many blocks, since j>=q eventually. The total number of supported exponents through a block j is at most 2+sum_(i<=j)(i+1)=O(j^2). Dividing by H_j>=j^4, and using the preceding block's bound throughout the intervening gap, proves zero upper density. For example a_n=2^(-n^2) on S and zero elsewhere gives an entire F with that exact support by the root test. No finite-fiber claim for this F is made. Thus global Fabry sparsity plus even full qualitative residue occupancy does not rule out simultaneous adaptive first-return collisions.

**One fixed zero-free entire adversary with locally sparse batches.** The same collision occurs for unbounded bands within one F=exp G with F(0)=F'(0)=1. This time global upper density is deliberately one, not zero. Start with G_1=z, lock through degree 1. At stage j>=2, let G_prev be the previous polynomial log, N_prev the locked degree, and Hprev=exp G_prev. On |z|<=2j, Hprev has strictly positive minimum modulus. Choose a polynomial A approximating Hprev there with |A/Hprev-1|<delta_j, preserving its jet through N_prev and with every coefficient at N_prev<n<=M=deg A nonzero. Choose M arbitrarily large compared with N_prev so (M-N_prev)/(M+1)>=1-1/j; this is possible by Taylor truncation and arbitrarily small perturbations of finitely many new zero coefficients. Choose N_j>M with (M+2)/N_j<=1/j, N_j>=j, and choose H_j=1+M_j as above, with H_j>2N_j and M_j arbitrarily large. Add exactly one monomial c z^H_j to A, c nonzero small enough that its modulus on |z|<=2j is <delta_j min|Hprev|. Call the result T.

Then |T/Hprev-1|<2delta_j, so for delta_j<=2^(-j-8) the convergent local log series defines L=G_prev+log(T/Hprev) on the disk with |L-G_prev|<=4delta_j. The old log jet is preserved through N_prev because the Taylor jet of T is. Truncate L through any chosen locked degree J_j>=H_j with an arbitrarily long final blank window, defining G_j. By Cauchy's coefficient estimate on radius 2j,
    sup_(|z|<=j)|G_j-G_prev|<=8delta_j.
Also exp G_j agrees with T through J_j, by formal power-series composition. Since the sum of the displayed bounds converges, the G_j converge locally uniformly to entire G, every locked jet survives by coefficient convergence, and F=exp G is entire and zero-free. Infinitely many distinct H_j are supported, so F is transcendental. Every q in [N_j,2N_j] has first supported return from b=1 exactly H_j. The support fraction is at most 1/j at every cutoff in [N_j,J_j]; at the dense repair prefix M it is >=1-1/j. Hence upper density one. This is not a Fabry counterexample. The normalized operator obstruction is exact for its actual support, irrespective of its other coefficients. The construction does not claim that the operator norm lower bound is attained by the actual Taylor vector of this F or that positive log-phase pressure survives these adversarial stages.

## 5. Verification and residual target

Exact BigInt rational checker was executed in the tool runtime: {"joint":1200,"exactGram":1200,"injective":60789,"returnMasks":11700,"adaptiveCollision":493,"leadingSharp":228}. Tests include independent rational complex phases, actual finite masks, per-layer injectivity, exact weighted second-moment inequalities, common-return divisibility and the sharp leading baseline. These are finite regressions, not machine proofs of the analytic or infinite construction. The Lean file contains arithmetic candidates for injectivity of a positive multiplier, distinct baseline ordering, and the two-row collision identity. Local lean/lake not installed; the dedicated workflow uses the repository's pinned setup, warning-as-error and named transitive axiom audit. No certification is claimed before exact-head replay.

Decisive remaining gap: prove that one fixed hypothetical transcendental F=P exp G with zero upper Taylor-support density must, for some fixed anchor b and a common return mask on a band [N,2N], produce genuine lower residue pressures and a genuine U violating (5), or produce a different unconditional contradiction. In particular an adaptive first-return normalization may not be used without paying its exact collision multiplicity. The proof route now has a uniform phase-sensitive shared tail upper bound for almost all moduli, but no all-scale positive lower pressure. Unrestricted #517 remains open. No external submission or solved-status change.
