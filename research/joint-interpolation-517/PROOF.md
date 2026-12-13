# Joint analytic interpolation and phase-sensitive repair certificates

2026-12-12. WRITTEN unconditional supporting theorem, finite-window exclusion and strict improvement over separate root magnitudes. Unrestricted Erdős #517 remains open.

## 1. Scan and exact specification

Read canonical Svyable/formal-conjectures main AGENTS.md blob 0e9ed03d43828254182649b4f99f02c3832305dd, unrestricted 517.lean blob 41f277cb76d31a525d257cbb79e27149207ec11a and HasGaps.lean blob 9e417ea87f7cc04b88e7e509d35db0f19eba90fb. Own main 5cf834053745f20239324e5d5ca9f10b33d66ce3, Lean v4.35.0-rc2. Apex: strictly increasing n_k with n_k/k -> infinity, nonzero coefficients and HasSum at every complex z imply every complex fiber is infinite. The existing written equivalent exclusion is a transcendental entire F=P exp G with P polynomial, P(0)=1, G(0)=0 and zero upper Taylor-support density. Subtract a finite-fiber value, remove initial monomial and scalar, factor the remaining finite zeros and integrate the entire logarithmic derivative of the zero-free quotient. Fixed shifts and degree-zero changes preserve zero upper density. Counting at successive supported exponents and between them proves equivalence to Fabry. Conversely a transcendental finite-zero F with zero upper support density falsifies the apex at zero.

Scanned own main research inventory and open PRs through #61, especially #54, #56, #60, #61 and Borel residue ledger. #61 dedicated exact-head CI 49052310649 and baseline 49052310264 at 04d76f75fbb64c66da24eae99e54c4f5a627411b succeeded, certifying its named finite cores only. #61 uses one nonnegative harmonic deficit measure to obtain individual lower envelopes, then a row-norm Taylor budget. Remaining gap: simultaneous feasible pressure and actual Taylor upper bound from all-scale sparsity. Selected attack: replace separate marginal envelopes and operator norm relaxation by exact joint disk interpolation and exact coefficient-energy interpolation. Their compatibility is a stronger, phase-sensitive necessary condition. It does not replace F=P exp G by a weaker conjecture or claim the unrestricted contradiction. No literature or GRH assumption used.

## 2. Exact joint log-jet and node interpolation at one harmonic mass

Fix R>0, A>0, and normalized complex coordinates z=original variable/R. Suppose Re G(Rz)<=A on the unit disk and G(0)=0. Put

    h(z)=G(Rz)/(2A-G(Rz)).
    G(Rz)=2A h(z)/(1+h(z)).

The identity |2A-g|^2-|g|^2=4A(A-Re g) proves |h|<=1, and h(0)=0. By the Schwarz lemma, |h(z)|<=|z|. For clarity, that lemma follows by applying the maximum modulus principle to the removable quotient h(z)/z on circles of radius r<1 and taking r to one. Thus the inverse formula has no pole in the disk. Conversely any analytic h on the disk with |h|<=1 and h(0)=0 gives an analytic G with Re G<=A. If A=0, the maximum principle and zero mean force G=0; that case cannot give a transcendental F. No hidden bound on the size of Im G is used.

For a point a in the unit disk, let b_a(z)=(z-a)/(1-conj(a)z). The elementary identity
    |1+conj(c)v|^2-|c+v|^2=(1-|c|^2)(1-|v|^2)
proves that L_c(v)=(c+v)/(1+conj(c)v) maps the disk into itself for |c|<=1; the denominator is nonzero for |v|<1. When |c|=1 the map is constant c. The same identity with c=-a shows that b_a is a disk automorphism with inverse L_a. If h(a)=c and |c|<1, then
    h_next(z)=(h(z)-c)/(b_a(z)(1-conj(c)h(z)))
extends analytically across a and has modulus <=1. Indeed compose (h-c)/(1-conj(c)h) with L_a and use the just-proved Schwarz lemma. The converse formula is
    h(z)=L_c(b_a(z)h_next(z)).
If |c|=1, maximum modulus makes h constant and the converse formula still works with arbitrary h_next bounded by one. This includes all saturated boundary cases.

Let p>=1, known exact logarithmic jet g_0=0,...,g_(p-1) (scaled by R^m where appropriate), and a finite list of distinct normalized nonzero nodes w_1,...,w_N in the disk. Construct a sequence of points a_j consisting of p copies of zero, then w_1,...,w_N. Let L=p+N and take parameters c_0,...,c_(L-1) in the closed unit disk, with c_0=0. Define rational functions by backward recursion
    h_L=0,
    h_j(z)=L_(c_j)(b_(a_j)(z) h_(j+1)(z)).
Every denominator is nonzero for |z|<1, since |b_a(z)|<1. Then G_c(Rz)=2A h_0(z)/(1+h_0(z)) is analytic, has Re <=A and constant zero.

**Exact finite joint interpolation theorem.** A list of complex log values gamma_i and the prescribed jet through p-1 are realized by some analytic G on |z|<R, with Re G<=A and G(0)=0, if and only if some such finite parameter list produces those same jet coefficients and node values.

Proof of necessity: strip any feasible h successively at the chosen points, using the formula above with c_j=h_j(a_j). In a saturated case all further parameters may be zero. At the end replace its residual by zero. For two analytic residuals u,v, the exact difference formula is
    L_c(b u)-L_c(b v)
      = (1-|c|^2)b(u-v)/((1+conj(c)b u)(1+conj(c)b v)).
Each lift preserves all existing zeros of the difference and adds a zero at its own interpolation point, counting multiplicity. A saturated lift annihilates the difference. Therefore replacing the final residual leaves a difference at the original level divisible locally by z^p and vanishing at every w_i. Applying 2A h/(1+h) preserves these vanishing conditions because the denominators are nonzero. Sufficiency follows from the construction. All jet matching is exact, not numerical root approximation.

The parameter domain is compact. At every node and at zero, denominators are uniformly nonzero over it: each b_a has modulus strictly less than one on a fixed compact subdisk, and h_0(0)=0 implies |h_0(z)|<=|z|. Rational jet and node maps are continuous; the feasible image is compact. With all but one node omitted this is an exact marginal envelope. Keeping all nodes captures joint phase and magnitude constraints. One may use multiple radii and masses as additional simultaneous necessary tests, not assume separate disk witnesses glue to a single G.

Entire sharpness with arbitrary mass slack: any feasible analytic G in the disk can be approximated at its nodes and jet by polynomials G(qz) truncated on the closed disk, with q increasing to one. For each q<1 the dilated series converges uniformly on the closed disk, and Re G(qz)<=A there. Select truncations with uniform errors tending to zero. The finite jet and node mismatches tend to zero. Correct these by a polynomial of degree <p+N: the linear map taking that polynomial to p coefficients and N node values is injective, since a kernel polynomial has a zero of order p at zero and N distinct other zeros, and hence is bijective in equal dimensions. Its fixed inverse is continuous, so the correction tends uniformly to zero on the disk. This produces entire polynomial logarithms with exact prescribed jet and nodes and mass <=A+epsilon, for every epsilon>0. It does not claim exact mass A at an extremal boundary or any Taylor support restriction beyond the fixed jet.

## 3. Exact joint coefficient-energy interpolation

Keep exact nested Taylor sections T_n of F, common Taylor energy radius r_F exceeding all nodes and R<=r_F, and one nonempty list of node indices v (repeated root occurrences allowed) with alpha_v a root of T_(n_v), not a zero of P. Write n_* = min_v n_v, S for actual support >n_*, c_m=a_m r_F^m and E=sum |c_m|^2. For a proposed vector y_v of omitted-tail values, let
    U_(v,m)=1_(m>n_v) (alpha_v/r_F)^m,
    K_(v,w)=sum_(m in S, m>max(n_v,n_w)) (alpha_v conj(alpha_w)/r_F^2)^m.
Rows are square-summable by geometric comparison. K=UU* is the exact finite Hermitian Gram. At a section root y_v=F(alpha_v)=P(alpha_v) exp G(alpha_v).

**Exact energy interpolation theorem.** There is a square-summable c on S with Uc=y and sum |c_m|^2<=E if and only if
    [ K   y ]
    [ y*  E ]
is positive semidefinite (E>=0). Equivalently |x* y|^2<=E x* K x for every finite complex vector x. Necessity follows by Cauchy-Schwarz. For sufficiency define a conjugate-linear functional on the span of the row vectors U*x by U*x -> x*y. The inequality makes it well-defined even if K is singular, and bounds its norm by sqrt(E). In a finite orthonormal basis of the row span, its coefficients define a vector c of squared norm <=E (apply the functional to the vector of its own coefficients); extend by zero on the orthogonal complement. Then <U*x,c>=x*y for every x, so Uc=y. The equivalence with block positivity follows by completing the square in its scalar coordinate for E>0; for E=0 positivity forces y=0. All sums are convergent by Cauchy-Schwarz. This is exact interpolation in l2, not a claim of entire convergence of the interpolating Taylor tail or equality to P exp G away from the nodes.

For unknown support above cutoff M, replace S by a known superset of the actual support (e.g. all unknown exponents >M). Adding columns adds a positive semidefinite Gram term, so rejection remains sound. The full integer unknown tail contributes the explicit entry z^(max(M,n_v,n_w)+1)/(1-z), z=alpha_v conj(alpha_w)/r_F^2. Alternatively, with K_M the exactly known partial Gram,
    0 <= K-K_M <= eps I,
    eps=sum_v (|alpha_v|/r_F)^(2(M+1))/(1-(|alpha_v|/r_F)^2).
For the second inequality bound each omitted rank-one column operator norm by its squared Euclidean length, and sum. These are rigorous tail envelopes independent of the unknown coefficients. Finite support masks and strict eigenvalue or quadratic-form margins give reproducible certificates.

## 4. Joint Taylor-only finite relaxation

For U_0 an actual upper bound on E at r_F, choose R<r_F enclosing the nodes and P roots, put
    B=sum_(m<=n_*) |a_m| R^m,
    C=sum_(m>n_*,m in S) (R/r_F)^(2m),
    b=prod_(beta root of P)(R/|beta|-1).
The reverse triangle inequality gives min|P|>=b on the circle, and Cauchy-Schwarz gives M_F(R)<=B+sqrt(C U_0). Thus use
    A=max(0,log((B+sqrt(C U_0))/b)).
C may be replaced by a rigorously known support superset. Since actual G has mean zero, A is admissible. If A=0, the actual transcendental case is excluded.

At this A solve the finite parameter constraints of Section 2 with the known exact log jet, obtainable from Taylor coefficients by formal division of F'/F-P'/P and integration. For each parameter list let y_v=P(alpha_v) exp(G_c(alpha_v)); if a node repeats, reuse its log value. Impose the block positivity of Section 3 with E=U_0 and the actual or conservatively enlarged support Gram. Every genuine hypothetical F yields at least one feasible parameter list, by the two exact interpolation theorems. Hence infeasibility certifies contradiction for that finite input. The finite domain is compact and the block positivity test closed; strict infeasibility can be certified by rational interval enclosures covering the parameter domain, bounding jet residuals and negative quadratic forms with a strict margin. No such general interval solver is claimed here. Log, exp and root locations must be rigorously enclosed when actually used; unbounded unknown tails cannot be guessed.

This simultaneously retains all logarithmic phase information and exact shared repair covariance; no independence, separate log energy, maximal row norm or inverse matching premise. It implies the previous #61 scalar floor for the same admissible data: any joint witness satisfies its harmonic marginal lower bounds, and the coefficient-energy witness obeys the previous operator norm budget. It may be strictly stronger, as the next section demonstrates. The converse to the original entire-function problem is NOT claimed: the two interpolation witnesses may differ as analytic functions away from the constraints, and the l2 tail need not be entire. Thus this is a necessary finite relaxation, not an equivalence of the original problem.

A small strict marginal example: A=R=1, known g_1=i, at w=1/2, p=2. Strip the zero at the origin: h(z)=z h_1(z), h_1(0)=i/2, so h(w)=w L_(i/2)(w xi), |xi|<=1. This disk has center i/5 and radius 1/5 by direct expansion of the Möbius disk equation. Under G=2h/(1+h) it maps to the disk of center 2i/5 and radius 2/5 (expand |h-i/5|<=1/5 after substitution h=G/(2-G)). Thus Re G(w)>=-2/5 exactly, while #61's taper gives -2/3 since the tapered real jet is zero. This uses the phase of the known logarithmic coefficient, not an assumed cancellation.

## 5. Strict joint improvement: a finite residue-window exclusion

This worked contradiction uses the exact finite prefix and an explicit energy bound, NOT an assumption of global residue occupancy. Normalize P=1 and take
    T_2=1-4z^2, alpha_+=1/2, alpha_-=-1/2,
    g_1=0, g_2=-4.
Require a_4=0; all odd degrees >=3 and even degrees >=6 may be supported, with no other exclusions. Suppose the Taylor tail energy at r_F=2 satisfies E<=U_0=12000. Use R=1. B=5 and a support-superset capacity
    C=sum_(odd m>=3)(1/2)^(2m)+sum_(even m>=6)(1/2)^(2m)
      =1/60+1/3840.
Then B+sqrt(C U_0)<39/2<exp(3): the first follows from C U_0<(29/2)^2, the second from the first eight terms of exp(3). So max Re G on |z|=1 is <3.

By the nonnegative harmonic measure A-Re G (or directly integrating its Fourier series) |g_m|<=2A for every m>=1. With g_1=0, for the pair of nodes
    |G(1/2)-G(-1/2)| <= 4A sum_(odd m>=3)(1/2)^m =2A/3<2.
Furthermore h(z)=G(z)/(2A-G(z)) has a zero of order at least two, so repeated Schwarz lemma gives |h(±1/2)|<=1/4 and |G(±1/2)|<=2A/3<2. Consequently the two exponentials have moduli >exp(-2) and phases differing by less than 2 radians. Rotate by the midpoint of their arguments as supplied by Im G. Both projections on the resulting positive real axis are >exp(-2) cos(1). Since cos(1)>=1-1/2=1/2 (integrate sin x<=x on [0,1]), we obtain
    |F(1/2)+F(-1/2)| > exp(-2).
All odd Taylor repair contributions cancel in that sum, and T_2 vanishes at both nodes. Hence Cauchy-Schwarz in the even repair subspace gives
    |F(1/2)+F(-1/2)|^2
        <=4 U_0 sum_(even m>=6)(1/4)^(2m)
        =4 U_0 / 16711680 <1/81 < exp(-4).
Here exp(1)<3 follows from sum 1/k!<1+1+sum_(k>=2)2^(-(k-1))=3. This contradicts the strict lower bound. Only a finite missing coefficient a_4 plus the proposed genuine energy upper bound is required; all higher even coefficients are allowed. No function with this data and E<=12000 exists.

In contrast the #61 one-section scalar root budget passes at U_0 for p=3 and both nodes (and p=1 or 2). With direct pointwise repair envelope Gamma=sum_(m in allowed support)(1/4)^(2m)>=1/4080, Lambda=1 and d=2, the two terms of the left side total <=1/Gamma<=4080<U_0: J<=0 at each node because the known g_2 alpha^2=-1 and the taper is nonnegative; W<=1 and the mass factor <=1. Thus the scalar necessary test does not reject these data, while the phase-sensitive joint test rejects them. This comparison concerns these fixed radii, jet and energy budget, not every possible choice of #61 certificates. The exact joint theorem contains the residue cancellation as a quadratic form on the two sample rows. The example is not a Fabry counterexample or a proof of density rebound: a real zero-free entire extension could have E>12000.

## 6. Adversarial boundary and remaining gap

Any finite normalized polynomial T with T(0)=1 can be locked through arbitrarily large M>=deg T by F=exp([log T]_(<=M)), with optional arbitrary polynomial log correction in degrees >M. This is an entire zero-free extension of the jet by the formal log/exp identities; it can be made transcendental by a nonconstant high log correction. Thus the finite missing-coefficient contradiction is genuinely conditional on an upper bound of the actual entire energy. The arbitrary-mass-slack interpolation result in Section 2 is also a sharpness boundary: no stronger joint restriction on the same log jet and nodes follows solely from one harmonic mass in the class of analytic logs. The Taylor mask and global exponential compatibility are essential additional information. Neither finite-jet evidence nor local density substitutes for all-scale Fabry density.

Backward gap list after this work: (1) exact finite compatibility and strict phase-sensitive improvement established as written mathematics; (2) extract radii, nodes, support masks and actual upper energy bounds from one hypothetical zero-upper-density F so that finite compatibility fails, or exploit the global off-node exponential identity; (3) compose the contradiction and certify the full reduction. Step (2) remains the decisive open wall. The pair example suggests searching for near-null directions of the actual support Gram with coherent logarithmic phases, rather than only marginal positive pressure. Residue filtering is exact algebra and no GRH transfer or independence is assumed.

## 7. Verification

Serialized exact rational regression was executed in the tool runtime: {"diskIdentity":64,"automorphism":40,"strip":25,"lockedNode":320,"lockedJet":400,"gram":816,"gramCS":384,"projection":285,"mask":4,"negative":1}. This checks disk-defect and inverse identities (including saturated parameters), locked node/jet invariance using complex rational truncated series, Hermitian Gram and quadratic Cauchy identities, positive projections, exact finite mask arithmetic and strict marginal disk example. It does not certify the analytic theorem, exponent/log estimates by kernel, or infinite entire-function conclusion. Local lean/lake not installed; the three finite arithmetic Lean declarations are candidates. Dedicated CI runs the checker and warning-as-error named transitive axiom audits. No external literature search, public submission, priority claim, merge or solved-status change.
