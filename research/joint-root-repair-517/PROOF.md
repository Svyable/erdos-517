# Joint nested-root repair budget (Erdős 517)

2026-12-12. WRITTEN supporting theorem, not the unrestricted resolution. Exact rational regression and Lean scalar/finite candidates are separate verification layers.

## Scan, pinned specification, backward gap list

Read canonical Svyable/formal-conjectures main AGENTS.md blob 0e9ed03d43828254182649b4f99e02c3832305dd, unrestricted 517.lean blob 41f277cb76d31a525d257cbb79e27149207ec11a and HasGaps.lean blob 9e417ea87f7cc04b88e7e509d35db0f19eba90fb. Own main 5cf834053745f20239324e5d5ca9f10b33d66ce3, Lean v4.35.0-rc2. Exact source target: for strictly increasing natural exponents n_k with n_k/k -> infinity, all coefficients nonzero and HasSum at every complex z, every complex value has infinite preimage. A finite fiber gives a nonpolynomial normalized entire F=P exp G: subtract the value, factor the finitely many zeros, remove an initial monomial, normalize the constant, and integrate the entire logarithmic derivative of the remaining zero-free factor. Thus P(0)=1 and G(0)=0. Fixed shifts and changes at degree zero preserve zero upper Taylor-support density; counting between consecutive supported exponents shows equivalence with Fabry gaps. Conversely such a nonpolynomial F with finitely many zeros and zero upper support density falsifies the exact statement at zero.

Reviewed own open PRs through #55, especially #54 direct root-sample transport (f66ccdb36b206df4bb9ff6892efc9ea069adf337), #55 localized frame (f28fb2ba8022ee2d7e420bd9fc530b21f15efbf1), #43 radial/phase Fourier transport, #52 normalized elimination, and own Borel-residue ledger. Previous single-section transport only takes the maximum of separate tail-energy requirements. It may spend the same high coefficient energy at each cutoff. Ranked gap: (1) transport simultaneous defects across nested sections without assuming independence; (2) extract a family of sufficiently separated adaptive cutoffs with comparable normalized pressures from one fixed hypothetical Fabry F; (3) make the resulting joint energy lower bound contradict that F's actual entire tails. This note closes (1) quantitatively, with exact covariance and a counterexample to using absolute degree separation alone. It does not close (2) or (3). The analytic arguments below are derived directly; no external independence theorem, Borel theorem, or GRH hypothesis is invoked. The residue classification is only motivation, not a premise.

Previous #55 dedicated CI 49024056293 ran the rational checker successfully and printed standard axioms for all four names, but failed warning-as-error due to an unreachable tactic at line 46. Patched only that tactic on its own branch at 22de3ed4aac40d17c08d815912aff565937f3527; replay pending when this note was written.

## 1. Exact root sample and block capacities

Fix any finite family of supported cutoffs n_1<...<n_M in one normalized nonpolynomial entire F=P exp G. In T_(n_i), select d_i>0 roots alpha_(i,a), with multiplicity, none a zero of P. All selected roots have modulus at most R_i<r for a COMMON r>0, with no restriction on unselected roots. Write x_(i,a)=alpha_(i,a)/R_i and t_i=R_i/r in (0,1). Each section has constant 1. Choose positive integer p_i (block length); define a directly computable frame constant C_i by the maximum absolute row sum of the finite p_i by p_i Gram matrix
    D_i[j,k]=mean_a x_(i,a)^j conjugate(x_(i,a)^k), 0<=j,k<p_i.
Then for any c_0,...,c_(p_i-1),
    mean_a |sum_j c_j x_(i,a)^j|^2 <= C_i sum_j |c_j|^2.
Indeed expand the square, take absolute values and apply 2|c_j||c_k| <= |c_j|^2+|c_k|^2; the absolute matrix is symmetric. C_i>=1 by its constant diagonal entry. Any independently valid smaller frame bound (e.g. the written #55 angular bound with H=p_i-1) can replace it. This proof does not depend on #55 or its Lean status.

Let S be the actual positive Taylor support of F. For any n>=n_1, greedily partition S intersect (n,infinity) into blocks of diameter at most p_i-1: the first start is the least element, then the next start is the least element at least p_i beyond the preceding start. Define K_i(n)=sum_b t_i^(2b) over these starts. If J(n) is the first supported degree >n, then
    K_i(n) <= t_i^(2J(n))/(1-t_i^(2p_i)).
For any coefficient vector c in l2(S intersect (n_1,infinity)), apply the finite frame to each block of sum_(m>n) c_m (alpha/r)^m, writing m=b+j and extracting x^b t^b. The triangle inequality for normalized RMS, followed by scalar Cauchy-Schwarz, gives
    mean_a |sum_(m>n) c_m (alpha_(i,a)/r)^m|^2
      <= C_i K_i(n) sum_(m>n) |c_m|^2.                         (1)
The same proof applies to arbitrary finitely supported vectors and passes to the infinite limit: Cauchy-Schwarz against sum t_i^(2m) gives absolute uniform convergence at the selected points, and the geometric bound gives finite K_i. Empty blocks contribute zero.

## 2. Nested-tail packing, no independence

For each i choose Gamma_i>0 bounding C_i K_i(n_i). For i<j choose Gamma_ij>=C_i K_i(n_j). Put
    q_ij=q_ji=min(1,sqrt(Gamma_ij/Gamma_i)),  q_ii=1,
    Lambda=max_i sum_j q_ij.
With U_i the evaluation of the tail >n_i at the selected points, as in (1), use normalized sample norm on the target vector space and ordinary l2 on the common coefficient space. Set V_i=U_i/sqrt(Gamma_i). Then ||V_i||<=1, and on vectors supported >n_j, ||V_i||<=q_ij. To prove the latter use (1) and the global norm bound; it uses both bounds, not a supposed disjointness of samples.

For finite truncations, V_j* has support >n_j. Thus for arbitrary target vectors y_i,y_j and i<j,
    |<V_i* y_i,V_j* y_j>| <= q_ij ||y_i|| ||y_j||.
This follows by projecting V_i* y_i onto >n_j, whose norm is bounded by q_ij ||y_i|| using the restricted operator bound and finite-dimensional duality (or Cauchy-Schwarz and the defining supremum of norm). Expanding the squared norm of sum_i V_i* y_i and using 2uv<=u^2+v^2 on each pair yields
    ||sum_i V_i* y_i||^2 <= Lambda sum_i ||y_i||^2.
Taking the supremum of the inner product against y of total squared norm 1 proves the simultaneous bound
    sum_i ||V_i c||^2 <= Lambda ||c||^2.                      (2)
Infinite passage follows by truncating c and using (1) or pointwise absolute convergence. No probabilistic statement or independence is used.

For c_m=a_m r^m, define E_F=sum_(m>n_1)|a_m|^2 r^(2m), and X_i=mean_a |F(alpha_(i,a))|^2/Gamma_i. At selected roots of T_(n_i), F is exactly the omitted tail; none of these values is zero by the finite-fiber factorization. Hence
    sum_i X_i <= Lambda E_F.                                (3)
This is a common energy budget, not separate copies of E_F.

An explicit geometric version sets Gamma_i=C_i t_i^(2J_i)/(1-t_i^(2p_i)), J_i=J(n_i), and Gamma_ij=C_i t_i^(2J_j)/(1-t_i^(2p_i)). Then q_ij=t_i^(J_j-J_i) for i<j. If q_ij<=rho^(j-i) with 0<rho<1, Lambda<=(1+rho)/(1-rho) by summing two geometric series. A sufficient adaptive spacing rule is (max_(h<=i)t_h)^(J_(i+1)-J_i)<=rho for every i<M. There is no claim that such spacing can be achieved with many useful cutoffs at one radius in a hypothetical counterexample. For actual capacities one can use their exact restricted ratios instead of this envelope.

## 3. Logarithmic covariance, including lookahead

Write F=sum a_m z^m and G=sum g_m z^m. Choose independently log cutoffs ell_i>=n_i, all finite (a later Taylor section supplies the log jet through any ell_i, even when ell_i is unsupported). Put
    L_i=Re mean_a sum_(m<=ell_i) g_m alpha_(i,a)^m,
    P_i=exp(mean_a log |P(alpha_(i,a))|),
    u_i(m)=1_(m>ell_i) mean_a (alpha_(i,a)/r)^m.
The finite log jet can be recovered exactly from a section T_N, N>=max ell_i, using roots beta of P and gamma of T_N:
    m g_m=sum_beta beta^(-m)-sum_gamma gamma^(-m), 1<=m<=N.
Here N may be replaced by its actual supported degree with a trailing blank window; the jet equality is through N. The formula follows by the local log expansions at zero and exact agreement of Taylor coefficients; no approximate root matching. Thus earlier sample rows can use a later exact log jet, charging only its unknown remainder.

Let m_0=min_i ell_i and E_G=sum_(m>m_0)|g_m|^2 r^(2m). For nonnegative weights w_i summing to one, define
    Q(w)=sum_m |sum_i w_i u_i(m)|^2 >=0.
For each i,j its Hermitian Gram entry has the exact closed form
    K_ij=mean_(a,b) z_ab^(max(ell_i,ell_j)+1)/(1-z_ab),
    z_ab=alpha_(i,a) conjugate(alpha_(j,b))/r^2.
All |z_ab|<1, so this follows by termwise finite averaging of an absolutely convergent geometric series. In particular Q(w)=sum_(i,j) w_i w_j Re K_ij. The signs of the cross terms are retained, not replaced by independent variances. By scalar Cauchy-Schwarz,
    -sum_i w_i Re mean_a sum_(m>ell_i) g_m alpha_(i,a)^m
       <= sqrt(E_G Q(w)).                                    (4)

## 4. Joint entropy-defect inequality

Geometric mean <= RMS at each sample (use log x<=x-1 and rescale by the arithmetic mean). Since log|F|=log|P|+Re G at the samples,
    log X_i >= 2(log P_i+L_i)-log Gamma_i
                 +2 Re mean_a sum_(m>ell_i) g_m alpha_(i,a)^m.
For w_i>0, apply the same log concavity inequality to X_i/w_i, with weighted mean sum_(w_i>0) X_i <= Lambda E_F. Omit zero weights. Writing H(w)=-sum_i w_i log w_i, one obtains
    sum_i w_i log X_i <= log(Lambda E_F)-H(w).
Combine with (4) to prove the main theorem:
    D(w) := sum_i w_i(log P_i+L_i-(1/2)log Gamma_i)
            +(1/2)H(w)-(1/2)log(Lambda E_F)
       <= sqrt(E_G Q(w)).                                   (5)
All quantities refer to one fixed F, one r, and exact nested sections. If D(w)>0 then E_G Q(w)>=D(w)^2, including the impossibility of positive D when Q=0. This is strictly stronger as a joint budget than spending E_F separately on each row when Lambda<M and the weights are spread. It is not a claim of strict improvement for every configuration; Q can have strong correlations.

A useful explicit consequence: suppose the individual defects A_i=log P_i+L_i-(1/2)log(Gamma_i E_F) are all >=A, all K_ii<=B with B>0, and |K_ij|<=B rho_G^|i-j|, 0<=rho_G<1. Put Lambda_G=(1+rho_G)/(1-rho_G). Uniform weights give Q<=B Lambda_G/M and
    E_G >= M/(B Lambda_G) * (A+(1/2)log(M/Lambda))^2
when the parenthesized term is positive. For M=1 this recovers the single-section pressure. For M>1 with bounded Lambda and Lambda_G, the gain includes both a linear energy factor and an entropy bonus. The assumptions about comparable pressures and covariance are explicit, not inferred from density.

One sufficient Gram separation rule: choose ell_i nondecreasing, and use envelopes B_i=C_i t_i^(2(ell_i+1))/(1-t_i^(2p_i)). Applying (1) with full integer support and taking the sample mean functional gives sum_(m>ell_i)|u_i(m)|^2<=B_i (test the conjugate moment vector, then pass to the limit). For j>i its restriction to m>ell_j has norm <=sqrt(B_i)t_i^(ell_j-ell_i). Hence |K_ij|<=sqrt(B_i B_j)t_i^(ell_j-ell_i). If B_i<=B and adaptive separation bounds the last power by rho_G^(j-i), the explicit consequence applies. Alternatively compute the exact Gram directly. Lookahead ell_i may change L_i and all these bounds; it is not a free improvement of D.

## 5. Exact finite certificates and obstruction to unconditional packing

K_ij is a finite sum over root pairs. The capacities can be bounded using exact prefix support through L: take its greedy starts then add t_i^(2(L+1))/(1-t_i^(2p_i)) for the unknown starts beyond L. A valid larger-circle upper bound M_F(s) on |F|, s>r, gives
    sum_(m>L)|a_m|^2 r^(2m) <= (r/s)^(2(L+1)) M_F(s)^2,
by coefficient orthogonality at s; the same for G. Without these entire-tail bounds a finite jet does not certify a contradiction. All algebraic comparisons may be enclosed rigorously, with strict margins required. This is a finite certificate interface for (5), not a claim that a violating certificate exists.

Sharp-order covariance wall: take a common regular p-packet at radius one and choose all ell_i=n_i divisible by p. Then u_i(m)=1_(m>n_i,p|m)t^m, t=1/r. Therefore, for i<=j, K_ij=K_jj=t^(2(n_j+p))/(1-t^(2p)). The normalized covariance is exactly t^(n_j-n_i). For equally spaced cutoffs with difference L divisible by p and rho=t^L, the Gram of the normalized rows has entries rho^|i-j|. Its quadratic form on the unit uniform vector is
    (1+rho)/(1-rho) - (2 rho (1-rho^M))/(M (1-rho)^2).
This follows by summing 1+2 sum_(h=1)^(M-1)(1-h/M)rho^h, or differentiating the finite geometric sum. As M increases the row bound is asymptotically sharp for these normalized rows; no uniform orthogonality can be claimed.

These common packets occur in genuine exact nested jets of a single zero-free entire function (for each finite chosen family). In w=z^p take
    T_j=1-w+sum_(h<=j)(w^(L_h)-w^(L_h+1)),
where L_1>=2, L_(h+1)>L_h+1. Each degree n_j=p(L_j+1) is supported, these are nested Taylor sections, and every p-th root of unity is a root of each. Lock an arbitrarily long final blank window through M_0>=n_last by choosing H_0=[log T_last]_{<=M_0} and F_c=exp(H_0-c z^J) with J>M_0 divisible by p and c>=0. Then all listed exact jets and the blank window remain unchanged, F_c is entire and zero-free, and every selected root value is multiplied by exp(-c) compared with F_0. Thus one common high coefficient can simultaneously suppress every sample. By taking r arbitrarily close to one, normalized covariance approaches one even for arbitrarily large absolute degree differences. It is not legitimate to replace adaptive separation or actual Gram data by absolute gap size. No assertion of positive selected-root fraction across arbitrarily many cutoffs is made. These are finite-family entire examples, not a Fabry counterexample and not a construction with zero upper support density. They also show why local pressure does not automatically accumulate independently.

## 6. Verification and remaining target

Exact rational checker source check.js is the serialized runChecks function executed in the tool runtime. It returned {"samplePacking":960,"entropyProduct":960,"gramTail":784,"dualCS":80,"normalizedCorrelation":2380,"sharpSchur":140,"lockedJet":534,"sharedSuppression":108,"blockCapacity":5760,"negativeControl":1}. It tests sample packing with actual support masks and different packet scales, restricted capacities, uniform entropy products, exact closed Gram with finite remainder, dual Cauchy-Schwarz, sharp normalized covariance, locked log/exp jets, and a large-gap correlation negative control. It does not verify the analytic theorem or infinite passage by machine. Local lean/lake absent; JointRepair517.lean is a candidate for the finite symmetric row-budget inequality and pair estimate. Dedicated exact-head CI runs the checker and named transitive axiom audit with warnings as errors; no kernel certificate is claimed before replay.

Decisive remaining gap: for one fixed hypothetical transcendental F=P exp G with zero upper Taylor-support density, find a finite family of nested section samples at one r, and weights w, with positive D(w) and E_G Q(w)<D(w)^2, or a different unconditional contradiction. The uniform-weight quantitative version above identifies a more precise packing subproblem: many useful cutoffs with comparable pressures and controlled joint covariance. Neither the existence of such a family nor the contradiction follows from Fabry density alone in the present proof. No literature search, priority claim, public submission or solved-status change.