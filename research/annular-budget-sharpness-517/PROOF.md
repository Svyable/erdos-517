# Sharpness wall for the support-sensitive annular defect budget

2026-12-12. WRITTEN first-principles analytic obstruction, not a resolution of unrestricted #517 or a counterexample to it. Exact finite regression and Lean finite-core candidate are separate from the analytic proof.

## Scan, spec and frontier

Canonical Svyable/formal-conjectures main AGENTS.md blob 0e9ed03d43828254182649b4f99e02c3832305dd; exact source FormalConjectures/ErdosProblems/517.lean blob 41f277cb76d31a525d257cbb79e27149207ec11a. Read own README, Challenge, RANK-TRUNCATION-517, BOREL-RESIDUE-RIGIDITY, RECIPROCAL-REFLECTION-DEFECT, DYADIC-ANNULUS-WALL and open PR descriptions, particularly #42–49. Prior joint-defect proof at 76db8977d4435d170a388bce9a8ed5aa330e12d5. No outside search, inspection of third-party claims, or use of Borel independence as a dependency. The target is the full source statement: for strict increasing n_k with n_k/k→∞, all a_k nonzero and HasSum a_k z^n_k at each z, every complex fiber is infinite. Backward skeleton: finite fiber → F=P exp G (strip the initial monomial and scalar) → show every nonpolynomial P exp G has positive upper Taylor-support density. Last step open. Toolchain v4.35.0-rc2.

Ranked gap: test whether the joint defect in #49 admits a vanishing gain from section support density, long top gaps, thin annuli, or all three, even for one fixed entire function. #49's two-point sharpness fixture only had h=1 and did not require a sparse section. Existing nested-annulus constructions give cofinal sparse sections but no sharp quantitative defect ratio. The following wall rules out a local density gain even in the simultaneous extreme regime. It does not rule out a transport theorem using the full support history.

## Theorem (written)

There is a single zero-free transcendental entire F=exp G with F(0)=F'(0)=1, and exact degree-n_j Taylor sections T_j, such that all roots escape, their logarithmic annulus width W_j→0, their support fraction →0, and their top gaps h_j/n_j→1. Write r_j for the smallest root modulus, S_j for the largest, A_j=Σ_i log(S_j/|alpha_i|) for total logarithmic depth, and L_j²=Σ_(1≤k≤h_j) r_j^(2k)|[z^k]G|². Then

    L_j² / (n_j W_j A_j) → 1/2,
    L_j² / (n_j² W_j²) → 1/4.

The denominators are positive for all selected stages. The following blank windows can be prescribed arbitrarily long. The constructed function has upper support density one, not zero. Thus a multiplicative gain tending to zero from the section support fraction, the relative size of the top gap, or annulus width (even jointly) is false. No optimal universal constant is claimed.

## 1. Exact annular asymptotics for an inserted monomial

Fix R>0 and a nonconstant polynomial A with A(0)=1 and no roots on |z|≤2R, and put M=deg A. Let T_n=A+(z/R)^n for n>M and h=n-M-1. Choose a holomorphic log A on the disk, normalized to vanish at zero, with coefficients l_k. It exists by integrating A'/A and checking the derivative of the quotient with its exponential. Set u(theta)=log|A(R exp(i theta))|, U=max u, V=min u. Its mean is zero by the constant Taylor coefficient of log A; it is not identically zero, since its nonzero positive Fourier coefficients are l_k R^k/2. Thus U>0>V.

Choose a constant C>max_{R/2≤|z|≤3R/2}|log|A(z)||. For large n the circles of radii R exp(±C/n) lie in this annulus. On the inner circle A strictly dominates the inserted monomial; on the outer circle the inserted monomial strictly dominates A. By the argument principle along the respective straight-line polynomial homotopies, there are zero roots inside the inner circle and n inside the outer. So every root alpha_i satisfies

    |n log(|alpha_i|/R)| ≤ C,
    s_i := n log(|alpha_i|/R) = log|A(alpha_i)|.

The latter is the exact root equation. Since |alpha_i|/R→1 uniformly, uniform continuity on the compact annulus gives s_i-u(theta_i)→0 uniformly, where theta_i is the root argument.

We need maxima and minima, not just averaged convergence. The normalized reversed polynomial has coefficients zero at 1..h; expanding its formal logarithm gives Σ_i(alpha_i/R)^k=0 for 1≤k≤h. For each fixed positive k, the difference between (alpha_i/R)^k and exp(i k theta_i) tends uniformly to zero by the radial bound. Hence the normalized angular moments tend to zero at each fixed nonzero integer frequency (negative ones by conjugation). It follows directly that the normalized sum of every fixed trigonometric polynomial tends to its circle average.

Here is an explicit argument for eventual occupancy of any fixed open arc centered at theta_0 of half-width 0<eta<pi. The trigonometric polynomial p_L(theta)=cos^ (2L)((theta-theta_0)/2) has maximum outside the arc at most cos^(2L)(eta/2). Its circle average is at least eta/(2pi) times cos^(2L)(eta/4), by integrating over the arc of half-width eta/2. Choose a fixed L so that the latter is strictly larger than the former. Moment convergence then forbids all nodes from avoiding the arc for sufficiently large n. Apply this to neighborhoods of a maximizer and a minimizer of u, and use the uniform approximation to s_i. Therefore max_i s_i→U and min_i s_i→V. This argument uses fixed frequencies before the limit; no independence or uniform return bound in growing modulus is assumed.

The product of the absolute root moduli is exactly R^n (constant coefficient 1, leading coefficient R^-n). Thus Σ_i s_i=0. With r=min|alpha_i|, S=max|alpha_i|, W=log(S/r), and D=Σ log(S/|alpha_i|), the following are exact:

    n W = max s_i - min s_i,
    D = (1/n) Σ_i (max s - s_i) = max s_i,
    n W D = (max s - min s) max s.

In particular n W→U-V, D→U. These formulas account for total depth rather than replacing it with nW.

Any entire logarithmic extension matching T_n through n has log coefficients l_k for k<n, by the formal logarithm of a unit (agreement of the functions through n-1). In particular L_n²=Σ_(k≤h) r^(2k)|l_k|². Cauchy on the radius 2R gives |l_k|≤C_A/(2R)^k; eventually r≤3R/2. The squared summands are dominated by C_A²(3/4)^(2k), a summable geometric sequence. Since r→R and h→∞, finite-prefix convergence plus this uniform tail gives

    L_n² → E_R := Σ_(k≥1) R^(2k)|l_k|²,
    L_n²/(n W D) → E_R/((U-V)U),
    L_n²/(n² W²) → E_R/(U-V)².

There is no exchange involving a varying A or R in this lemma; both are fixed until n is selected.

## 2. A single entire function with sharp sparse stages

Start Q_0=z, locked degree B_0=1. At stage j≥1 let H=exp Q_(j-1), where Q_(j-1)(0)=0 and its degree d≥1 is at most B_(j-1). Its first coefficient remains 1. Choose epsilon_j→0, e.g. 1/(j+4), and delta_j=2^(-j-8). Choose R=R_j>max(4j,2R_(j-1),2) so large that b=|[z^d]Q_(j-1)|R^d≥j and the sum of magnitudes of all lower-degree terms on |z|=R is ≤epsilon_j b. Such an R exists for each fixed polynomial.

Choose M>B_(j-1) so large that the Taylor section of H through M approximates H with relative error <delta_j/2 on |z|≤2R, and (M-B_(j-1))/(M+1)>1-2^-j. Uniform convergence and the strictly positive minimum of |H| allow this choice. Make each zero coefficient in the new block B_(j-1)+1..M nonzero by a sufficiently small positive real perturbation (for instance δ_j min|H|/[4(M+1) max(1,2R)^t] at index t). The resulting A has degree M, constant 1, agrees with H through the previous locked degree, and |A/H-1|<delta_j on the disk. Consequently A is zero-free there and log A=Q_(j-1)+E with |E|≤2delta_j there, by the series for log(1+w).

On the circle of radius R, Re Q differs from the real part of its leading monomial by at most epsilon_j b. Its leading term attains real values ±b. Therefore |U-b| and |V+b| are at most epsilon_j b+2delta_j. In the coefficient weighted l² norm at R, Q differs from its leading monomial by at most epsilon_j b (the l² norm is at most the l¹ norm); E has norm at most 2delta_j/sqrt(3), by the Cauchy bound and Σ 4^-k=1/3. The triangle inequality and its reverse imply E_R/b²→1 along the stages. Thus E_R/((U-V)U)→1/2 and E_R/(U-V)²→1/4.

At this stage keep A and R fixed and choose n=n_j arbitrarily large using Section 1. Require both finite ratios to differ from their respective limits by at most 1/j, r>R/2, W<1/j, (M+2)/(n+1)<1/j, and (M+1)/n<1/j. Also require 2^-n <delta_j min_{|z|≤R/2}|H|. These are simultaneous eventual conditions, not a claim of a uniform n in j. The top gap is exactly h=n-M-1 because the coefficient of A at M is nonzero. For j=1 the density inequalities are nonrestrictive. Since U>0>V, take n sufficiently large that W and D are positive. Fix any B_j≥n (as large as the prescribed following blank window requires). On |z|≤R/2 we have |T_n/H-1|<2delta_j. The analytic logarithm L=Q_(j-1)+log(T_n/H) normalized at zero is defined there, with correction bounded by 4delta_j. It matches Q_(j-1) through B_(j-1), by the equality of the old jets and the formal log of a unit. Let Q_j be its truncation through B_j. Cauchy and R/2>2j imply

    sup_{|z|≤j}|Q_j-Q_(j-1)| ≤ 4delta_j/(1-2j/R) ≤ 8delta_j.

Also exp Q_j agrees exactly with T_n through B_j. The summable local bounds yield a compact-uniform limit G, entire by the Cauchy integral formula, and every locked coefficient is preserved by the same formula. So F=exp G has exactly the desired sections and blank windows, and g_1=1. Its infinitely many nonzero inserted coefficients give transcendence. The exact degree-M repair sections have density at least (M-B_(j-1))/(M+1)→1; the degree-n sections have density tending to zero. This proves the claimed upper density one, not just cofinal sparsity. The ratios already chosen on the fixed finite sections remain exact in the limit since only logarithmic coefficients through h are used.

## 3. Consequences and verification boundary

For P=1, #49's e_k vanish. The displayed ratios show that a proposed improvement of the form L²≤C n W D times a function tending to zero as (support fraction, W, 1-h/n)→(0,0,0) fails even for a fixed function with g_1=1. Likewise with n²W². This includes gains from the simultaneous occurrence of all three quantities, not just a dense two-point obstruction. It does not exclude a factor involving the support at *all* smaller cutoffs, or an inequality that charges the actual intervening repair blocks. The method only uses reflection/moment orthogonality and exact product balance, no imported GRH result or Borel claim.

Reproduce finite arithmetic with python3 research/annular-budget-sharpness-517/check.py. Local output: 384 exact nested moment/log-jet fixtures; rational-root calibration and 5 depth budgets passed. Tested script SHA256 53575e7bc212503ba6d71c308d643e8f3ed375423b0d32fee51a95c5863e3795. Cases include h=0, perturbing a missing top coefficient, exact blank extensions, and zero-width abstract depth. The tests certify finite coefficient identities only, not the analytic extrema limit or the infinite construction. A Lean candidate checks the finite depth identity; local Lean/Lake absent, CI and axiom audit pending. The analytic proof is written mathematics, not kernel-checked.

Residual target: charge D or an equivalent radial profile to actual support occupancy at intermediate cutoffs on the SAME function. Any uniform cofinal-section gain is now blocked by the theorem above. The critical new constraint must couple section-to-section repair, not count only the final sparse section. Full unrestricted #517 remains open; no external submission or solved-status change.
