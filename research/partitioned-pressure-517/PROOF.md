# Partitioned pressure transport, Gibbs weights and a sharp trimming price

2026-12-12. WRITTEN supporting theorem and finite-jet obstruction; unrestricted Erdős #517 remains open. This research does not claim historical priority.

## 1. Scan, exact spec and gap ledger

Read canonical Svyable/formal-conjectures main AGENTS.md blob 0e9ed03d43828254182649b4f99e02c3832305dd, exact FormalConjectures/ErdosProblems/517.lean blob 41f277cb76d31a525d257cbb79e27149207ec11a, HasGaps.lean blob 9e417ea87f7cc04b88e7e509d35db0f19eba90fb. Own main 5cf834053745f20239324e5d5ca9f10b33d66ce3, Lean v4.35.0-rc2. Exact target Erdos517.erdos_517: for strictly increasing natural n_k with n_k/k -> infinity, all a_k nonzero, and HasSum of a_k z^n_k to f(z) at every complex z, each complex fiber is infinite. A finite fiber produces a normalized transcendental F=P exp G, P(0)=1, G(0)=0, by subtracting the value, factoring the zeros, removing an initial monomial and scalar, and integrating the entire logarithmic derivative of the zero-free quotient. These operations preserve zero upper Taylor-support density. Counting at consecutive supported degrees and between them shows that this density condition is equivalent to Fabry. Conversely a transcendental finite-zero entire F of zero upper support density falsifies the apex at zero. This is the existing written reduction, not a new Lean certificate.

Scanned own main research inventory, Borel residue ledger, and open PRs through #59. #53 has a clipped Jensen variance bound on a circle; #56 has a joint nested-section RMS repair budget with uniform within-section root averages; #57 has the boundary covariance limit; #58 has the inverse frame; #59 shows that a small boundary packet can dominate normalized covariance while a positive matching/frame fails. #59 exact-head dedicated CI at be406672838194181708adeb83afa8f2f782c137, run 49042221850, succeeded. It certifies only its named finite cores.

Ranked gaps: (1) charge bulk pressure and concentrated pressure separately against the SAME Taylor repair budget, without requiring high covariance to imply bulk matching; (2) extract positive retained pressure with controlled variance/actual log energy from one fixed Fabry candidate; (3) force a strict budget violation at adaptive cutoffs. This note solves the first budget step with arbitrary root weights and disjoint pressure groups, frequency bands and independent log radii. It gives a sharp obstruction to the assertion that removing a vanishing fraction of roots costs negligible mean known-log pressure. Neither (2) nor (3) is discharged. Exact moments, deterministic second moments, and explicit residual cutoffs are methodological transfers only; no GRH or Borel independence theorem is a premise.

## 2. Common Taylor repair budget, directly rederived

Write F(z)=sum a_m z^m and G(z)=sum g_m z^m. Take supported cutoffs n_1<...<n_M of F, sections T_i, and nonempty samples alpha_(i,a) of d_i roots of T_i, counted with multiplicity. Exclude zeros of P, so F(alpha_(i,a)) != 0. Fix a Taylor-energy radius r_F>max|alpha|. Put E_F=sum_(m>n_1)|a_m|² r_F^(2m). Let U_i map a coefficient vector c supported in supp(F) intersect (n_1,infinity) to the evaluations sum_(m>n_i)c_m(alpha_(i,a)/r_F)^m, with normalized sample RMS norm. Choose Gamma_i>0 bounding ||U_i||² and Gamma_ij>=0 bounding its squared restricted norm on m>n_j for i<j. These can be supplied by the exact-support frame from #56, or directly by the pointwise Cauchy bound sum_(m>n_i,m in supp F) (R_i/r_F)^(2m), with R_i=max selected modulus, and the corresponding sum above n_j for the restriction. An infinite geometric envelope is also valid. Let V_i=U_i/sqrt(Gamma_i), b_ii=1, b_ij=b_ji=min(1,sqrt(Gamma_ij/Gamma_i)) for i<j, Lambda=max_i sum_j b_ij.

For finite coefficient truncations, V_j* is supported above n_j. Therefore |<V_i*y_i,V_j*y_j>|<=b_ij||y_i||||y_j|| for i<j, by projecting V_i* to this tail and using its restricted norm bound. Expand the squared norm of sum_i V_i*y_i and bound each pair with 2uv<=u²+v²; the result is <=Lambda sum_i||y_i||². By duality, sum_i||V_i c||²<=Lambda||c||². Passing through increasing finite coefficient truncations is legitimate by Cauchy against the convergent geometric weights. For c_m=a_m r_F^m and roots of exact T_i, the omitted tail equals F at the roots. We obtain

    sum_(i,a) |F(alpha_(i,a))|²/(d_i Gamma_i) <= Lambda E_F.   (1)

The same budget applies after omitting any nodes or partitioning them. It is a single shared budget, not a fresh allowance for each group. All named constants refer to the actual F and chosen sections. An arbitrary certified upper bound on the left can replace the right if stronger.

## 3. Partitioned weighted pressure theorem

Choose integer lookaheads ell_i>=n_i. The exact finite logarithmic jets are available from a later section T_N with N>=max ell_i: factor T_N and P with nonzero roots gamma and beta respectively, expand log(1-z/gamma) and log(1-z/beta) near zero, and use exact Taylor agreement to get

    m g_m = sum_beta beta^(-m) - sum_gamma gamma^(-m)   (1<=m<=N).

This uses no approximate root correspondence. Define for node v=(i,a)

    L_v=log|P(alpha_v)|+Re sum_(m<=ell_i) g_m alpha_v^m,
    h_v=exp(2L_v)/(d_i Gamma_i),
    U_v=Re sum_(m>ell_i) g_m alpha_v^m.

Then its actual contribution to (1) is h_v exp(2U_v). Let B range over any disjoint nonempty groups of nodes (one may omit nodes); groups can mix sections. For each B choose ANY probability q_v on B and define

    S_B(q)=exp(sum_(v:q_v>0) q_v log(h_v/q_v)).

Write X_B=sum_(v in B) h_v exp(2U_v). Since log x<=x-1 for x>0 (differentiate x-1-log x, whose minimum is at 1), applying it to h_v exp(2U_v)/(q_v X_B) and summing gives

    log X_B >= log S_B(q)+2 sum_v q_v U_v.                  (2)

The argument also handles zero weights by omission, since the total of the retained positive terms is at most X_B. The Gibbs choice q_v=h_v/S_B, where S_B=sum_v h_v, gives S_B(q)=S_B and maximizes S_B(q) by the same log inequality. This is an exact optimization of known pressure, not necessarily of the pressure minus the log-tail charge below.

Partition the positive frequency indices into finitely many disjoint intervals J, the final interval possibly infinite. For EACH group B and EACH interval J choose a separate log-energy radius r_(B,J)>max_(v:q_v>0)|alpha_v|; it need not enclose other groups' roots, nor equal r_F. Put

    E_(B,J)=sum_(m in J) |g_m|² r_(B,J)^(2m),
    M_(B,J)(m)=sum_(v in B) q_v 1_(m>ell_i) (alpha_v/r_(B,J))^m,
    Q_(B,J)=sum_(m in J)|M_(B,J)(m)|²,
    C_B(q)=sum_J sqrt(E_(B,J) Q_(B,J)).

Exact absolute convergence holds because G is entire and the normalized root radii are <1. By ordinary Cauchy-Schwarz on each frequency interval and the triangle inequality,

    |sum_v q_v U_v| <= C_B(q).

In particular (1) and (2) imply the new partitioned pressure inequality

    sum_B S_B(q) exp(-2 C_B(q)) <= Lambda E_F.               (3)

Every term is charged to the same original Taylor budget. There is no independence assumption and no requirement of a matching or an inverse frame. For Gibbs weights this becomes

    sum_B (sum_(v in B) h_v) exp(-2 C_B(Gibbs)) <= Lambda E_F.

For a single group with q_(i,a)=w_i/d_i, common log radius equal to r_F, one frequency band, (3) in logarithmic form is exactly #56's uniform-root joint inequality, since log S_B(q)=2 sum_i w_i mean_a L_(i,a) - sum_i w_i log Gamma_i + H(w). Thus this is a strict enlargement of the available certificates (not a claim every partition improves every single-group bound). For two synthetic equal-weight nodes with distinct positive one-frequency moments and a common negative real log coefficient, the Cauchy bounds are exact and the two singleton lower bounds sum to strictly more than the single-group Gibbs lower bound by strict AM-GM on the unequal suppressions. Opposite-sign moment cancellations may instead favor a common group; both choices are legitimate.

## 4. Exact finite spectral kernels and rigorous infinite remainder

For a band J=[l,u] and r=r_(B,J) define z_vw=alpha_v conjugate(alpha_w)/r² and k=max(l,ell_i+1,ell_j+1). Expanding the square in Q gives the finite root-pair sum of q_v q_w times

    z_vw^k (1-z_vw^(u-k+1))/(1-z_vw)    if k<=u,
    0                                 otherwise.

For the final band [l,infinity), the corresponding expression is z_vw^k/(1-z_vw). All |z_vw|<1; complex phases and signs of cross terms are kept. The real sum is nonnegative because it is a sum of squared moments. This handles different log cutoffs exactly. If t=max_(v:q_v>0)|alpha_v|/r and L=1+min_(v:q_v>0)ell_i, then Q for the full positive-frequency band is <=t^(2L)/(1-t²), by |M(m)|<=t^m and vanishing below L. Similar estimates apply to each band starting at max(l,L).

For any larger circle of radius s>r with a valid bound |G|<=M_G(s), coefficient orthogonality gives

    sum_(m>K)|g_m|² r^(2m) <= (r/s)^(2(K+1)) M_G(s)².

Indeed integrate the squared modulus of the uniformly convergent Taylor series on |z|=s to get sum |g_m|² s^(2m), then bound the tail weights by their maximum. The same proof applies to F at r_F and a larger circle. Thus (3) has finite strict-inequality certificate interfaces with explicit entire remainders. A finite jet alone does not provide a larger-circle bound. No exchange of a moving cutoff and a boundary limit is used.

For any bulk group B whose Gibbs support lies within t r of zero for t<1, with all log cutoffs at least ell, choose a single log-energy band at r. If its known pressure S_B exceeds Lambda E_F by a factor 1+delta>1, (3) alone yields

    E_G(r) >= (1-t²) t^(-2(ell+1)) [log(1+delta)]² / 4.    (4)

Here E_G(r) can be restricted to m>ell. This is an exponentially growing tail requirement at fixed t, independent of any other group or its normalized covariance. In #59's near-boundary adversary the inner samples can be grouped separately and evaluated at a log radius enclosing only them, so the singular boundary-packet kernel is no longer charged to the bulk. However that construction was not shown to have S_B>(1+delta)Lambda E_F. Equations (3) and (4) do not assert this hypothesis from Fabry.

## 5. Exact variance price of trimming

For each original sample i keep a nonempty subset B_i of fraction p_i in (0,1]; let mu_i be the original mean of L_v and V_i its normalized real variance. Let mu'_i be the retained mean. For p_i<1 let mu''_i be the discarded mean and V'_i,V''_i their within-group variances. Direct expansion around mu_i=p_i mu'_i+(1-p_i)mu''_i gives

    V_i=p_i V'_i+(1-p_i)V''_i+p_i(1-p_i)(mu'_i-mu''_i)^2,
    p_i (mu_i-mu'_i)^2 <= (1-p_i)V_i.

For p_i=1 the second formula is equality at zero. Choose one group of all retained nodes, with probability q_(i,a)=w_i/|B_i| within each retained sample and arbitrary section probabilities w_i. Let

    D(w)=sum_i w_i(mu_i-(1/2)log(Gamma_i E_F))
                +(1/2)H(w)-(1/2)log Lambda.

The logarithmic left side of (3), relative to Lambda E_F and divided by 2, is now exactly

    D_trim(w)=D(w)+sum_i w_i(mu'_i-mu_i+(1/2)log p_i).

No increase in the shared Taylor budget is needed. Therefore

    D(w) <= C_bulk(q)+
        sum_i w_i [sqrt((1-p_i)V_i/p_i)+(1/2)log(1/p_i)].  (5)

The first term is the exact banded log-tail charge of retained roots and can use a log radius smaller than the omitted boundary radius. If all retained radii are <=t r, ell_i>=ell, then C_bulk<=sqrt(E_G(r)) t^(ell+1)/sqrt(1-t²). Thus when the original defect exceeds the explicit variance/entropy price, an exponentially large tail-energy lower bound follows, as in (4) with the positive retained defect in place of (1/2)log(1+delta). This is a concentration-versus-pressure inequality, not a uniform bound on variance or a cutoff-extraction theorem.

There is a soft-weight version: relative to the uniform original probability u_v=1/d_i, any probability q_i satisfies |sum(q_i-u)L|<=sqrt(V_i chi_i²), where chi_i²=d_i sum_v q_i(v)^2-1. Expand after centering and apply Cauchy with weights u. Its entropy price is (1/2)sum q_i log(d_i q_i)<= (1/2)log(1+chi_i²), by log concavity (obtain from log x<=x-1 after dividing by the mean). Uniform hard trimming has chi_i²=(1-p_i)/p_i and attains the entropy bound. These formulas allow finite selection or optimization over any admissible weights, without inferring that such weights must retain a large defect.

## 6. Sharp adversarial sparse jets: variance cannot be omitted

Take p>=1, d=h p with integer h>=2, n=d+p. Fix radii a=1,R=2 and

    T(z)=(1+z^d)(1-(z/2)^p).

It has four supported coefficients (p,d distinct), d simple inner roots |z|=1 and p simple outer roots |z|=2. The exact top gap is p-1. For any N>=n, set G=[log T]_{<=N} and F=exp G; by the convergent local log/exp identity F has exact section T and an arbitrary prescribed blank window n<m<=N. F is entire, zero-free and transcendental (the nonconstant polynomial logarithm cannot exponentiate to a polynomial: along a ray making its leading coefficient real positive it grows faster than any polynomial). Use P=1, ell=n. Then

    G_{<=n}(z)=z^d-sum_(k=1)^(h+1) (z/2)^(pk)/k.

On all outer roots the known real log value is the same B=2^d-H_(h+1), where H_j=sum_(k<=j)1/k. On the inner roots it equals -1 plus a perturbation of modulus <=2^(-p)/(1-2^(-p)); exact cyclic orthogonality gives mean A=-1+2^(-d)/h, since the only k in the sum divisible by h is h. The inner variance is bounded by [2^(-p)/(1-2^(-p))]^2 (variance is no more than the mean square deviation around -1). If e=p/n and p_ret=1-e, the original mean minus retained inner mean is e(B-A), and its variance is exactly

    V=p_ret V_inner + e p_ret (B-A)^2.

At fixed p and h->infinity, e->0 but e(B-A)->infinity, and the ratio of the squared mean loss to e V/p_ret tends to 1. Thus (5)'s variance scale is asymptotically sharp on actual exact Taylor sections of genuine entire zero-free functions, with arbitrarily long blank windows. It cannot be replaced by an error depending only on the omitted fraction and vanishing with that fraction. Also the outer fraction of Gibbs known pressure tends to 1: its total is proportional to p exp(2B), while the inner contribution is at most d exp(2[-1+2^(-p)/(1-2^(-p))]); the same within-section normalization cancels. This illustrates why Gibbs pressure and root fraction are distinct. This is a family of entire functions, NOT one fixed function with all-scale sparse support and NOT a Fabry counterexample. No positive defect relative to the true shared Taylor energy is claimed for it.

## 7. Verification and residual

The serialized exact rational checker was executed in the tool runtime and returned {"gibbsAMGM":768,"partitionedBudget":768,"strictPartition":27,"bandKernel":1728,"bandCS":1728,"tailKernel":576,"varianceTrim":1215,"binomialJet":21,"lockedWindow":21,"varianceSharp":21}. It tests weighted geometric-mean inequalities by clearing rational exponents, disjoint group budget and strict AM-GM gain, finite band kernels and their Cauchy bounds, rational infinite geometric tails, all nonempty trims of small real samples, and actual locked sparse log/exp jets. Inner cyclic means and variances are checked exactly in Q[x,x^-1]/(x^d+1), not by numerical complex root approximations. The sharpness proof and general analytic inequalities remain written. Local command inspection found node but no lean or lake; the supplied Lean scalar candidates and dedicated warning-as-error/transitive-axiom CI are not certified until exact-head replay. Only scalar finite cores, not the full pressure theorem, are targeted by those Lean declarations.

Next exact gap: for a single hypothetical F=P exp G with zero upper support density, find disjoint root groups and choices of q and radii for which sum_B S_B(q)exp(-2 C_B(q)) > Lambda E_F, with certified entire tail upper bounds; or find a different unconditional contradiction. In particular positive bulk pressure after (5), or a direct charge of large Gibbs boundary pressure, must be forced jointly with log-tail energy control from the all-scale hypothesis. Neither local sparsity, tiny deleted fraction, normalized covariance, finite-jet agreement nor qualitative residue occupancy supplies this step. No external search, GRH dependency, publication or solved-status change.
