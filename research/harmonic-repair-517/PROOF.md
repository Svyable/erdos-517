# Positive harmonic repair envelope (Erdős 517)

2026-12-12. WRITTEN supporting theorem and sharpness obstruction. Unrestricted #517 remains open.

## Scan, specification and gap ledger

Read canonical Svyable/formal-conjectures main AGENTS.md blob 0e9ed03d43828254182649b4f99e02c3832305dd, exact FormalConjectures/ErdosProblems/517.lean blob 41f277cb76d31a525d257cbb79e27149207ec11a and HasGaps.lean blob 9e417ea87f7cc04b88e7e509d35db0f19eba90fb. Own main 5cf834053745f20239324e5d5ca9f10b33d66ce3, Lean v4.35.0-rc2. Apex Erdos517.erdos_517: strictly increasing natural n_k, n_k/k -> infinity, all a_k nonzero and HasSum of a_k z^n_k at every complex z imply every complex fiber infinite. Subtract a finite-fiber value, remove initial monomial and scalar, factor the remaining finite zeros, and integrate the entire logarithmic derivative of the zero-free quotient to get normalized transcendental F=P exp G, P(0)=1, G(0)=0. Fixed shifts and a degree-zero adjustment preserve zero upper support density; counting at supported degrees and between them establishes equivalence with Fabry. Conversely such a transcendental finite-zero F with zero upper support density falsifies the apex at zero. This existing reduction is written, not a new kernel certificate.

Scanned own main research inventory, Borel-residue, rank, reflection and critical-point ledgers and open PRs through #60. No external links or claims in these notes were used. #60 dedicated exact-head CI 49047734579 at fe389cb81557ca83a36f885e9317125689f27f7a succeeded (finite cores only). Its partitioned pressure inequality requires a separately supplied logarithmic spectral energy upper bound. Selected gap: remove that additional unknown, coupling root pressure to actual Taylor energy instead. Backwards ledger: (1) same-function one-sided logarithmic envelope from exact low log moments and Taylor energy; (2) extract positive pressure and sufficiently small Taylor budget at all-scale Fabry sparsity; (3) strict violation. This closes (1) with a sharpness obstruction; neither (2) nor (3) is discharged. The Fourier/positivity method imports no GRH or independence premise.

## 1. Exact tapered logarithmic jet

Fix normalized F=P exp G, G=sum_(m>=1) g_m z^m. Choose R>0 and A>=max_(|z|=R) Re G(z), hence A>=0 by the zero circle mean. The nonnegative measure

    dmu=(A-Re G(R exp(i theta))) dtheta/(2 pi)

has mass A and Fourier moments integral exp(-im theta) dmu=-g_m R^m/2 for m>=1, by termwise integration of the uniformly convergent Taylor series. At alpha with |alpha|<R put w=alpha/R, t=|w|, z_theta=w exp(-i theta). The geometric series yields

    (1-t^2)/|1-z_theta|^2 = 1+2 Re sum_(m>=1) z_theta^m.

Its series converges uniformly absolutely on the circle. Thus H=integral (1-t^2)/|1-z_theta|^2 dmu=A-Re G(alpha).

For any integer p>=1 let tau=t^p and

    J=Re sum_(m=1)^(p-1) g_m alpha^m (1-t^(2(p-m))),
    Q=sum_(k=0)^(p-1) z_theta^k,
    I=(1-t^2) integral |Q|^2 dmu.

Expand the square: the diagonal sum is (1-t^(2p))/(1-t^2); at frequency m>0 the positive-index difference coefficient is w^m (1-t^(2(p-m)))/(1-t^2). Insert the exact Fourier moments and conjugates to obtain

    I=(1-tau^2)A-J.

Pointwise |Q|^2=|1-z_theta^p|^2/|1-z_theta|^2 and 1-tau<=|1-z_theta^p|<=1+tau. Integrating against the nonnegative measure gives

    (1-tau)^2 H <= I <= (1+tau)^2 H.

Substitute H and I, divide by the positive squares and rearrange:

    J/(1-tau)^2 - 2 A tau/(1-tau)
       <= Re G(alpha) <=
    J/(1+tau)^2 + 2 A tau/(1+tau).                        (1)

This is a finite Fejer-type taper with no independent log-tail-energy input. Includes alpha=0, p=1 and A=0. Any finite family of admissible p,R can be optimized at a node without double counting. The needed g_m through p-1 come from an exact Taylor section agreeing through p-1 (possibly trailing zeros): factor the section and P, expand local log factors, and compare exact coefficients m g_m=sum_beta beta^(-m)-sum_gamma gamma^(-m), with beta roots of P and gamma roots of the section, with multiplicity. No approximate root matching or Borel theorem used.

## 2. Same Taylor energy controls the positive mass

Choose supported Taylor cutoffs n_1<...<n_M and nonempty samples alpha_(i,a) of d_i roots of T_(n_i), counted with multiplicity; exclude zeros of P. Let r_F exceed all selected root moduli. Define actual E=sum_(m>n_1)|a_m|^2 r_F^(2m). For a node choose R<r_F exceeding its modulus and all root moduli of P (latter restriction vacuous for constant P). Put

    B(R)=sum_(m<=n_1)|a_m| R^m,
    C(R)=sum_(m>n_1,m in supp F)(R/r_F)^(2m),
    b(R)=prod_beta (R/|beta|-1)>0.

P(0)=1, so |P|>=b on circle R by its factorization and the reverse triangle inequality (empty product 1). By Cauchy-Schwarz on the actual Taylor tail and absolute convergence, M_F(R)<=B+sqrt(C E). Therefore

    A_R(E)=max(0,log((B(R)+sqrt(C(R) E))/b(R)))            (2)

bounds max Re G on circle R. It is defined for every proposed E>=0 since B>=1. For actual E the log is nonnegative by the zero mean of Re G. C can be replaced by its actual finite support sum through K plus geometric envelope (R/r_F)^(2(K+1))/(1-(R/r_F)^2), or by the envelope alone starting at n_1+1.

At node v=(i,a) choose R_v,p_v, t_v=|alpha_v|/R_v, tau_v=t_v^p_v. Define

    W_v=|P(alpha_v)|^2 exp(2 J_v/(1-tau_v)^2),
    kappa_v=4 tau_v/(1-tau_v).

From (1)-(2),

    |F(alpha_v)|^2 >= W_v exp(-kappa_v A_(R_v)(E)).        (3)

All nodes use the SAME Taylor repair energy. They need not use the same R. The finite-zero correction is exact.

## 3. Implicit Taylor-only floor

For completeness derive the common repair budget from finite duality. Let U_i map l2 of actual support above n_1 to normalized RMS samples of its portion above n_i evaluated at alpha_(i,a)/r_F. Choose Gamma_i>0 bounding its squared norm and Gamma_ij>=0 bounding the restricted squared norm on support above n_j for i<j. Direct pointwise geometric Cauchy provides such bounds (or use independently verified frames). For V_i=U_i/sqrt(Gamma_i), b_ij=b_ji=min(1,sqrt(Gamma_ij/Gamma_i)), b_ii=1, Lambda=max_i sum_j b_ij, V_j* has support above n_j. Hence |<V_i*y_i,V_j*y_j>|<=b_ij||y_i||||y_j||. Expand the squared norm of sum_i V_i*y_i and use 2uv<=u^2+v^2 on each pair to obtain <=Lambda sum_i||y_i||^2. By duality sum_i||V_i c||^2<=Lambda||c||^2. Pass from finite truncations using geometric Cauchy at the finitely many nodes. For c_m=a_m r_F^m, the omitted tail at each section root equals F there. Thus

    sum_(i,a) |F(alpha_(i,a))|^2/(d_i Gamma_i) <= Lambda E.

Combining with (3) proves the new floor

    sum_v W_v exp(-kappa_v A_(R_v)(E))/(d_i Gamma_i)
         <= Lambda E.                                    (4)

Omitting nodes only decreases the left side. It is positive, continuous, nonincreasing in E>=0; the right side is strictly increasing, zero at zero and unbounded. With at least one node, the intermediate value theorem gives a unique positive intersection: actual E is at least this intersection. For a common R and kappa>=max_v kappa_v a weaker but explicit form is

    E * max(1,(B+sqrt(C E))/b)^kappa
         >= (1/Lambda) sum_v W_v/(d_i Gamma_i).            (5)

This follows by replacing each exponential in (4) by the common lower bound exp(-kappa A_R). Keeping separate exponents is stronger. Any proposed U>=E must satisfy (4) evaluated at U; a strict reverse inequality certifies contradiction. A finite upper bound U can be formed from exact Taylor energy through K plus (r_F/s)^(2(K+1))*M_F(s)^2 for s>r_F and a certified max bound M_F(s), by Parseval and geometric weights. Unlike #60, this requires no separate entire G-tail bound. Unknown entire Taylor remainders remain. A finite jet alone does not provide U, and Fabry sparsity is not shown to imply a strict violation.

## 4. Sharp growth charge on genuine sparse locked jets

Fix n>=1, p a multiple of n with p>=2n, R>1, T=1-z^n, and G_0=[log T]_(<=p-1)=-sum_(1<=j<p/n) z^(nj)/j. For q in (0,1), K>=1 and B>0 define the polynomial

    G_B=G_0-2B sum_(k=1)^K q^k(z/R)^(pk),  F_B=exp G_B.

This is transcendental zero-free entire (a nonconstant polynomial logarithm grows positively along a ray). The local formal log/exp identity and first new degree p show that F_B agrees exactly with T through p-1. Thus p can give arbitrary following blank windows. All n roots alpha satisfy alpha^p=1; the negative log correction there is 2B sum_(k=1)^K(q tau)^k, tau=R^(-p). The known low jet is fixed.

Let A_B=max_(|z|=R) Re G_B. As B->infinity, A_B/B tends to the max real part of -2 sum_(k=1)^K q^k exp(ipk theta), by uniform error <=max|G_0|/B. As K->infinity this finite sum converges uniformly, and its infinite maximum is 2q/(1+q): the geometric Poisson kernel (1-q^2)/|1-q exp(ip theta)|^2 has minimum (1-q)/(1+q) at exp(ip theta)=-1. Hence the ratio of negative correction to A_B tends, in the ordered limits B->infinity, K->infinity, q->1 from below, to

    (1+q) tau/(1-q tau) -> 2 tau/(1-tau).

For any smaller coefficient than 2 tau/(1-tau) and any additive term depending only on the fixed low jet, choose q, then K, then B to falsify the proposed lower bound at every root of T. This is sharpness of (1)'s leading A charge on actual zero-free entire functions with prescribed sparse jets, not sharpness of (2) or (4). At the positive measure level the exact lower bound is attained by the uniform measure on p-th roots of unity at positive real w: the first p-1 moments vanish and each z_theta^p=tau. The polynomial construction approaches that extreme without introducing poles or altering the low jet. These examples are a family, not a fixed globally Fabry function or counterexample to #517.

## Verification and residual

Serialized BigInt rational checker executed in tool runtime: {"filterIdentity":2898,"poissonSandwich":2898,"logFloor":2898,"sharpPackets":18,"lockedJet":28,"sharpLimitFormula":135,"monotoneBudget":1800}. It tests finite complex-rational moment identities, both Poisson sandwiches and scalar log envelopes, exact cyclic equalities including zero radius, rational locked exponential jets, sharp harmonic ratios, and monotone budget controls. Discrete measures are finite algebra fixtures; analytic infinite passage and sharpness are written. Local command inspection found node, not lean or lake. Two Lean finite scalar candidates and exact-head warning-as-error plus named transitive axiom audits supplied; no kernel receipt yet. Earlier #60 green does not certify this branch. No analytic theorem or full reduction is machine-certified.

Residual: for one fixed hypothetical F=P exp G of zero upper support density, choose finite nested sections, nodes and radii/jet lengths and an actual Taylor upper bound U so the left of (4) at U exceeds Lambda U, or a different unconditional contradiction. Separate log-energy estimation has been eliminated, but favorable pressure and Taylor-budget extraction from all-scale sparsity remain open. The sharpness wall forbids reducing the leading one-radius A charge uniformly from low jet alone. Next attack: constrain actual Taylor support and max growth jointly with tapered pressure. No external search, GRH transfer claim, priority claim, submission or solved-status change.
