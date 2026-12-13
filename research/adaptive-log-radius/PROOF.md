# Maximal logarithmic transport: moduli chosen before all radii

Status: WRITTEN unconditional finite analytic theorem and exact rational regression. Not a full resolution or a kernel-checked analytic proof. No historical priority claim. No external search, monitoring, or mathematical dependency.

## Specification and backward gap ledger

Read canonical Svyable/formal-conjectures main AGENTS.md blob 0e9ed03d43828254182649b4f99e02c3832305dd and exact unrestricted statement FormalConjectures/ErdosProblems/517.lean blob 41f277cb76d31a525d257cbb79e27149207ec11a. Base main 5cf834053745f20239324e5d5ca9f10b33d66ce3, root Challenge.lean blob a8f5f31c4ca8ac8cf3e0569374ecec127e31af83, toolchain v4.35.0-rc2. Exact target: for strictly increasing n with n_j/j tending to infinity, all a_j nonzero and the series summing at every complex z, every value w has infinitely many distinct preimages.

Failure gives F=f-w=P exp G: factor the finite zeros with multiplicities, and integrate the entire logarithmic derivative of the remaining zero-free factor, whose ratio to that exponential is constant. F is nonpolynomial; subtracting w changes at most one supported degree. Fabry gaps are equivalent to zero upper natural density of the infinite Taylor support: if n_j<=X<n_(j+1), its count through X is j+1, and the ratio is bounded by (j+1)/n_j; the converse follows at X=n_j. Thus the exact residual is exclusion of nonpolynomial P exp G with zero upper support density. The nested escaping-root moments and adaptive section scales must ultimately furnish the contradiction.

Scan: open #13, #18, #25, #38, #41, #42 and main RECIPROCAL-REFLECTION-DEFECT, DYADIC-ANNULUS-WALL, RANK-TRUNCATION, BOREL-RESIDUE-RIGIDITY. #42 proof blob b544144b352c165820c35dab7c824db136ebcec9 (head b9723a5adb9dd4b9d4d78f19680a515f78fc06c7) proves sup_r mean_q V_q(r), explicitly leaves mean_q sup_r V_q(r) open. This run targets that stronger quantifier, needed when each modulus has its own radius or when one wants a single exceptional modulus set for synchronized sections. The dyadic decomposition below uses radial rank, not Taylor exponent dyadic blocks. No external Borel claim is invoked. #42's sector and Fejer arguments are reproduced below, not imported as axioms or treated as Lean-certified.

## Theorem

Let T be a nonzero polynomial of degree at most N>=1 with k nonzero coefficients. For r>0 and q>=1 put
    J(r) = mean_theta log|T(r exp(i theta))|,
    L_q(r,theta) = (1/q) sum_{l=0}^{q-1} log|T(r exp(i(theta+2pi l/q)))|,
    V_q(r) = mean_theta |L_q(r,theta)-J(r)|^2.
All means use normalized Lebesgue measure; finite phase singularities are harmless in L2.

Let Q={q integer : N/2<q<=N}, delta=(k+1)/N, L>=0 an integer, b=ceil(N/2^L), and H>=1 an integer. Then
    (1/|Q|) sum_{q in Q} sup_{r>0} V_q(r)
    <= [192 delta (L+1)^2 +32(b/N)^2] sum_{h=1}^H 1/h + 2/H.       (1)

In particular for any family with k=o(N), choose
    L=ceil(log_2(delta^(-1/2))), H=ceil(1/delta)
for sufficiently large N (delta<1). Since b/N<=sqrt(delta)+1/N<=2sqrt(delta), the bound is O(delta (1+log(1/delta))^3)=o(1). This is valid even for arbitrarily slowly decreasing density, with no log N loss. It controls independently adaptive radii for each q, not only a common radius.

## Proof

Remove an initial monomial from T; its contribution to L_q and J is the same constant on each circle. Let d<=N be the remaining degree with nonzero constant term, and alpha_i the d nonzero roots counted with multiplicity. The case d=0 has zero defect. Write alpha_i=R_i exp(i phi_i).

### 1. Angular sector count and positive kernel

For a closed angular sector of width beta<2pi, its root count is at most d beta/(2pi)+k. To derive this, first use two bounding rays avoiding roots. Along a ray, the net unwrapped argument change of T between any two positive radii has absolute value at most k pi. Rotate the image by a generic phase so the imaginary part is not identically zero and neither endpoint lies on its zero line. The resulting real sparse polynomial has at most k-1 distinct positive roots: divide by its lowest power and differentiate; Rolle induction reduces the number of terms by at least one. A net argument change greater than k pi crosses at least k distinct levels spaced pi apart, hence at least k such positive roots. Apply the argument change on the closed sector bounded by small and large circles: the outer arc tends to d beta, inner arc tends to zero, each radial ray contributes at most k pi in absolute value. Factoring into linear terms, each root inside contributes 2pi total winding and outside roots contribute zero. Let the radii tend to zero and infinity and enlarge the sector infinitesimally to handle boundary roots. This also bounds every root subset.

For M>=N integer and subset I of the multiset, define A_j(I)=sum_{i in I} exp(i j phi_i). Expand
    K_{2M}(x)=|sum_{v=0}^{2M-1} exp(i v x)|^2/(2M)
             =sum_{|j|<2M}(1-|j|/(2M)) exp(i j x).
Its nonnegativity and the positive and negative frequency weights for 1<=j<=M give
    sum_{j=1}^M |A_j(I)|^2 <= sum_{i,l in I} K_{2M}(phi_i-phi_l).
For fixed i, split each semicircle of distances from phi_i into bins of width pi/M. Each contains <=k+1 roots by the sector count. The first bin has K<=2M; bin t>=1 has K<=M/(2t^2), from the geometric sum and sin(|x|/2)>=|x|/pi. Since sum_{t>=1} 1/t^2<=2 by integral comparison, the row sum is <=6M(k+1). Crucially retain the subset cardinality rather than replace it prematurely by N:
    sum_{j=1}^M |A_j(I)|^2 <=6M(k+1)|I|.                     (2)

### 2. Coarse dyadic maximal inequality in radial order

Order roots by nondecreasing R_i, with ties arbitrary. Split their index interval into two blocks of lengths floor(d/2), ceil(d/2); split each block similarly, through depth L. At each level the blocks partition all roots, allowing empty blocks; the last-level maximum size is ceil(d/2^L)<=b. For j>=1 define
    P_j = max_{0<=t<=d} |A_j([1,t])|,
    U_j = max_{0<=s<=t<=d} |A_j((s,t])|.
Any prefix is a disjoint union of at most one complete block at each of levels 0,...,L, plus a remaining part of one level-L block. To verify, follow its right boundary down the tree: include the left child if the boundary lies to its right, otherwise descend left. If the current node is fully included, take it and stop; at depth L keep the partial node as the remainder. The remainder contributes at most b in modulus by the triangle inequality. Put E_l(j)=sum over level-l blocks B of |A_j(B)|^2. Then, by the triangle inequality and finite Cauchy (sum of m nonnegative numbers squared <=m times their square sum),
    P_j^2 <= 2(L+1) sum_{l=0}^L E_l(j) + 2b^2.
Subtracting two prefixes gives U_j<=2P_j. Equation (2) and the partition identity sum_B |B|=d imply sum_{j=1}^M E_l(j)<=6M(k+1)d for EACH level. Therefore
    sum_{M/2<j<=M} U_j^2 <=48 M (k+1)d (L+1)^2 + 8M b^2.     (3)
This is a truncated maximal argument, not an independence assumption. The terminal error depends on the chosen depth, so one may stop at log(1/delta), not log N.

### 3. Every radius simultaneously

Define B_j(r)=sum_i exp(-j |log(r/R_i)|) exp(i j phi_i). For any r>0 and t>=0 the set I(r,t)={i: |log(r/R_i)|<=t} is a contiguous interval in the radial order (possibly empty or full), including all ties at its boundaries. Using exp(-ju)=integral_u^infty j exp(-jt) dt,
    B_j(r)=integral_0^infty j exp(-jt) A_j(I(r,t)) dt.
The positive density integrates to one, so |B_j(r)|<=U_j for EVERY r, with no common-radius requirement across frequencies. In particular the sum of the separate suprema of |B_j|^2 over the frequency block is bounded by (3). This is the new quantifier transport; a bound on sup_r sum_j would not suffice.

### 4. Logarithmic aliasing and cutoff

Each root contributes on radius r a constant log max(r,R_i) plus log|1-rho exp(i(theta-phi_i))|, rho=exp(-|log(r/R_i)|). For rho<1 the latter has cosine coefficients -rho^j/j by integrating the geometric series. At rho=1 the same series converges in L2 by square summability and orthogonality: Abel sums converge in L2 to the series limit by the dominated squared coefficient sum and converge pointwise away from the singular phase to the root logarithm. Thus the root logarithm has exactly these Fourier coefficients, including at rho=1. Add the finitely many roots and constants. Averaging q equally spaced shifts preserves exactly multiples of q by geometric orthogonality. Parseval for the resulting square-summable series gives
    V_q(r)=(1/2) sum_{h>=1} |B_(hq)(r)|^2/(hq)^2.
For h<=H take M=hN. Distinct hq lie in (M/2,M]. Apply (3):
    (1/2) sum_{q in Q} sup_r |B_(hq)(r)|^2/(hq)^2
    <= [96 d(k+1)(L+1)^2+16 b^2]/(hN).
The tail h>H is <=2/H for every r and q, using |B_j|<=d<=N, q>N/2 and sum_{h>H} h^-2<=1/H. The supremum of the sum is bounded by the sum of suprema; divide by |Q|=ceil(N/2)>=N/2 and use d<=N. This proves (1) and the asserted limit.

## Exact consequence for synchronized nested sections

For any fixed threshold epsilon>0 the fraction of q with sup_r V_q(r)>epsilon^2 is at most the right side of (1) divided by epsilon^2 (sum the nonnegative defects over that subset). Thus one good modulus set works for all radii, including choices after inspecting q. For two nonzero sections T and S, both of degree <=N, use the same Q and add their exceptional-set bounds. At each surviving q, for arbitrary radii r,s and arbitrary fixed phase offsets a,b (allowed to depend on q), the phase L2 norm of
    L_q^T(r,theta+a)-L_q^S(s,theta+b) - (J_T(r)-J_S(s))
is <=2 epsilon by the triangle inequality and invariance under phase shifts. This transports the log-product difference, including zeros or poles on a sampling circle in the L2 sense. The same union argument works for any finite family when its sum of quantitative bounds is small. It does NOT allow r or phase offsets to be selected as functions of theta inside the integral.

For a hypothetical counterexample F=P exp G, all exact Taylor sections have k=o(N), including intermediate degrees. The conclusion holds for every pair of sections supported through a common cutoff N with individual support counts o(N). At fixed radii avoiding roots of F, uniform Taylor convergence gives log convergence, since |F| has a positive minimum there. At moving radii no such relative-tail estimate is implicit. A positive lower bound for this adaptive phase-averaged defect along a genuinely sparse finite-fiber section sequence would now contradict (1), but such a lower bound is not established. Stabilized low reciprocal moments constrain small frequencies, whereas this filter samples hq>N/2; their missing quantitative coupling remains the highest-value gap. This is a supporting theorem, not a certified reduction of the full problem to a smaller solved statement.

## Adversarial tests and limits

The sparse polynomial 1-z^N is an exact section of exp(-z^N). Its discrete log mean at phase zero tends to minus infinity as r approaches 1 from below for every q, while the continuous mean is zero. This does not contradict a small phase L2 variance for most q; pointwise phase control is false. The dense polynomial (1-z)^N gives V_q(1)>=1/2 for q<=N, so the density assumption cannot simply be removed. Main DYADIC-ANNULUS-WALL constructs a single zero-free entire function with arbitrarily long sparse runs but upper support density one; this theorem is compatible with those runs and cannot force rebound within a prescribed finite horizon. No finite-jet test is a proof of infinite rigidity.

Exact rational checker: 3927 dyadic prefix partitions (n=0..32, depth 0..6), 660 frequency-block bounds with mixed radii, repeated roots, coefficient cancellation, padding and empty roots, 210 binomial alias controls. Both normal and optimized Python passed. Checker verifies the finite decomposition and energy inequalities at finitely many rational samples (with independently maximizing radii at each frequency), not the analytic continuum. Lean candidate covers finite list Cauchy and the square-budget bridge only. Local Lean/Lake unavailable; exact-head CI with strict warning policy and named standard-axiom audit required. No merge or submission; no full resolution.
