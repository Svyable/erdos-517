# Multi-packet confluent rank and deterministic collision transport

**WRITTEN supporting theorem and obstruction, not a resolution of unrestricted #517.** 2026-12-13.

## Scan, spec and gap ledger

Canonical Svyable/formal-conjectures AGENTS.md main blob 0e9ed03d43828254182649b4f99e02c3832305dd; exact FormalConjectures/ErdosProblems/517.lean main blob 41f277cb76d31a525d257cbb79e27149207ec11a; research base 5cf834053745f20239324e5d5ca9f10b33d66ce3. Read own README, all PR titles through #79, the #79 proof at 54019134f0026f5e12ab65926688d035e6ce58d1, and relevant #46-#48, #51-#52, #63-#65, #75-#78 descriptions. #79 records a one-packet rank formula in writing. This increment extends it to multiple confluent packets on a common ray, gives a quantitative determinant bound and phase perturbation radius, then a uniform all-subset collision budget across moduli. It also disproves extension to arbitrary distinct packet radii. First principles only; no external search or GRH premise.

Apex: for strictly increasing n with n_k/k -> infinity, nonzero a_k, HasSum (a_k z^(n_k)) (f z) for all complex z, every complex fiber is infinite. Existing written reduction: a finite fiber gives a normalized nonpolynomial F=P exp G with zero upper Taylor-support density, by subtracting the exceptional value, removing an initial zero at 0, factoring the finitely many remaining zeros and integrating the logarithmic derivative of the nonvanishing quotient. Converse by enumerating the support. Not newly kernel-certified here.

Backward gaps: (1) global positive upper Taylor-support density for such F; (2) extract independent, quantitative repair demand from actual sections, beyond the selected-window zero-defect adversary of #76; (3) rank and stability of shared confluent repair constraints, and transport of exceptions over q comparable to the cutoff. #78's Hall interval theorem needs actual independent requests, which #79 shows physical root counts alone do not provide. Attack (3); do not infer (2) merely from rank. The new target is the exact rank for multiple aligned packets, a determinant lower bound, and a global sparse-support collision charge for actual repair columns.

## 1. Fourier decomposition of multi-packet confluent evaluation

Fix q>=1, distinct nonzero complex numbers s_i, positive multiplicities m_i, and T(z)=product_i (z^q-s_i)^(m_i). Write t=z^q. Let J be any finite set of nonnegative exponents, J_a={k>=0:a+qk in J}, 0<=a<q, and m=sum_i m_i. Consider the map from coefficient vectors supported on J to the full root jets of T (derivatives through multiplicity minus one at every root). Choose a qth root alpha_i of s_i and a primitive qth root of unity zeta. For each packet use local coordinates z=zeta^ell alpha_i exp(u/q), 0<=ell<q. This coordinate has nonzero derivative, so derivatives through each order give an invertible triangular change of root-jet coordinates. The Fourier projection in ell, followed by division by (alpha_i exp(u/q))^a, is another invertible transformation of all these jets. The geometric sum q^(-1) sum_ell zeta^((b-a)ell) equals 1 if a=b modulo q and zero otherwise. Hence for lane a the transformed function is exactly
    f_a(s_i exp u)=sum_k c_(a+qk) s_i^k exp(ku).
Its hth derivative at u=0 is sum_k c_(a+qk) k^h s_i^k, with 0^0=1. Therefore the rank is the sum of the ranks of the separate lane matrices A_a=((k^h s_i^k)_(i,0<=h<m_i),k in J_a). This identity works for arbitrary packet phases, with no independence assumption.

## 2. Aligned packets: sharp rank and explicit minors

Suppose s_i=s_* exp(x_i) for one nonzero complex s_* and real 0<=x_1<...<x_b. The s_*^k column scalings are nonzero, so normalize them out. Select r distinct nonnegative integer lane exponents k_1<...<k_r and any prefix of confluent rows of total length r, i.e. l_i rows h=0,...,l_i-1 at packet i, with 0<=l_i<=m_i and sum l_i=r (the formula also works when some packets are omitted). Write A_(i,h),j=k_j^h exp(k_j x_i). For r=0 use determinant one. For r>=1 prove
    det A >= B :=
      [product_(j<j') (k_j'-k_j) / product_(h=0)^(r-1) h!]
      * [product_i product_(h=0)^(l_i-1) h!]
      * [product_(i<i') (x_i'-x_i)^(l_i*l_i')] >0.       (1)
All row/column orders are increasing, with derivatives within a packet increasing.

First prove positivity of ordinary generalized monomial determinants det(y_i^(n_j)) for 0<y_1<...<y_r and strictly increasing nonnegative integers n_j. A nonzero real linear combination of r such monomials has at most r-1 positive zeros counting multiplicity: divide by the smallest power, differentiate (at most r-1 surviving monomials), and apply Rolle's theorem with multiplicities inductively. If there were r zeros, the derivative would have at least r-1 zeros, a contradiction. Hence the determinant is nonzero. Its sign is constant on the connected ordered positive chamber. Coalesce the nodes to a fixed y>0: Taylor expansion of the rows, divided by their positive ordinary Vandermonde, tends to the determinant of derivatives of orders 0,...,r-1 divided by the factorial product. The derivative determinant equals y^(sum n_j-r(r-1)/2) times the determinant of the falling factorials (n_j)_h. Since the latter polynomials are monic of degrees h, row elimination gives the usual positive Vandermonde in the n_j. The sign is therefore positive. If y_1=0, continuity gives nonnegativity. This proves every minor of the rectangular power matrices with ordered nonnegative nodes and increasing exponents has the required sign.

For distinct x_i>=0 (all l_i=1), expand exp(k_j x_i)=sum_(n>=0) x_i^n k_j^n/n!. For the truncation through N>=r-1, determinant multilinearity and grouping by distinct powers gives
    det A_N = sum_(0<=n_1<...<n_r<=N)
       det(x_i^(n_h)) det(k_j^(n_h)) / product_h n_h!.
Terms with repeated powers cancel by alternation, which is the finite Cauchy-Binet identity. Every summand is nonnegative by the preceding paragraph, including when k_1=0. Retain only the summand n_h=h-1 and pass to the convergent exponential series (determinant is continuous). This proves (1) with all l_i=1.

For general l_i replace each x_i by l_i distinct ordered nearby nonnegative nodes. Divide both sides of the distinct-node bound by the product of their within-packet Vandermondes, then coalesce each group to x_i. The cross-packet Vandermonde factors tend to the cross powers in (1). To justify the divided determinant limit, perform the usual divided-difference row operations inside each group: subtract earlier rows and divide by node differences, iteratively. The determinant is divided by exactly the within-group Vandermonde, and the hth divided difference tends to the hth derivative divided by h! (Taylor expansion or repeated integral of the derivative on the segment). Thus the limit is det A divided by the product of the within-packet factorials. This gives (1) including confluent nodes and x_1=0.

Choose r=min(m, |J_a|). If r>0, (1) gives an invertible minor, and the row and column counts give the opposite inequality. Summing lane ranks proves the exact formula
    rank = sum_(a=0)^(q-1) min(m, |J_a|).                (2)
It is not the sum of ranks independently charged at each radial packet. All packets share the same column coefficients; their confluent capacities pool inside a residue lane.

## 3. Phase stability and target-dependent repair cost

Now replace s_i by s_* exp(x_i) w_i with |w_i|=1 and let eps=max_i |w_i-1|. For any selected minor of section 2, the normalized perturbed column has the same Euclidean norm L_j as the original real column, and the difference has norm <= eps k_j L_j, by the telescoping geometric sum w^k-1=(w-1) sum_(h<k) w^h. Replacing columns one at a time and applying the determinant volume bound (Gram-Schmidt or Hadamard) gives
    |det A_pert-det A| <= eps (sum_j k_j) product_j L_j.   (3)
Thus a strict inequality of the right side with B in (1) suffices for preservation of that rank. If sum k_j=0, the bound is identically zero; no division by zero is needed. This is an explicit, geometry-dependent stability condition, not a uniform phase separation statement.

There is also a direct tail-cost certificate for an actual Taylor section of F=P exp G. Suppose the selected packet polynomial divides its degree-d Taylor section T_d, and let J be its actual supported repair indices in (d,M]. Fix a lane a with p=|J_a|<m. Select p+1 confluent rows and write A for the normalized p repair columns on these rows. For an entire Taylor series, define y to be the vector of the actual Fourier-projected jets of F on these rows. The prefix T_d contributes zero, and the exact identity is
    y = sum_(k in J_a) a_(a+qk) s_*^k v_k
          + sum_(a+qk>M) a_(a+qk) s_*^k v_k,
    v_k=((k^h exp(k x_i) w_i^k)_(i,h)).
For R>max_i |s_i|^(1/q), absolute convergence of the differentiated entire series justifies the identity. Cauchy-Schwarz gives
    ||tail||² <= E_R K_R,
    E_R=sum_(a+qk>M) |a_(a+qk)|² R^(2(a+qk)),
    K_R=sum_(a+qk>M) |s_*|^(2k) ||v_k||² R^(-2(a+qk)).
Both sums are finite: the second is dominated by a polynomial times a geometric series with ratio max |s_i|²/R^(2q)<1. For the square augmented determinant D_y=det[A,y], all repair contributions disappear by alternation. Hadamard gives the exact necessary budget
    |D_y|² <= (product_(k in J_a) ||v_k||²) E_R K_R.    (4)
In particular, if the target is close to a monomial from a missing lane exponent ell not in J_a, namely y=b v_ell+e, then
    |D_y| >= |b| |det[A,v_ell]| - ||e|| product_(k in J_a)||v_k||.
Use (1) and (3) on the augmented minor to get an explicit positive lower bound when the approximation error and phases meet their budgets. The ell can lie on either side of, or between, the actual repair exponents; sort columns and take absolute values. No assumption about their phases or independence is used. This improves a physical-root request count into a dual determinant with a stated lower-bound premise. A lower bound for the actual target y on a hypothetical globally sparse F is NOT established.

## 4. All-cutoff Fabry sparsity controls collisions across moduli

Let J be an arbitrary set of K distinct integers in [0,M], q run over N,...,2N with N>=1, and C=floor(M/N). Write B_q for the subset of J that shares a residue modulo q with some other element of J. For each unordered pair u<v, a collision occurs iff q divides v-u. For q>=N there are at most C such q: the quotient (v-u)/q is a positive integer <=C and uniquely determines q. No primality or independence is needed. Therefore for any fixed j in J, the number of moduli for which j is in B_q is <=C(K-1). For ANY fixed nonnegative weights w_j this yields
    sum_(q=N)^(2N) sum_(j in B_q) w_j
      <= C(K-1) sum_(j in J) w_j,                      (5)
when K>=1; empty support is trivial. This counts a union by the sum of its pair incidences and then interchanges the finite sums.

For every subset L of J simultaneously, discard L intersect B_q. Its remaining columns have distinct residues and are independent on any full cyclic packet (the Fourier basis is orthogonal with nonzero radial column scalings). Even with arbitrary additional packets or multiplicities,
    rank(L) >= |L|-|L intersect B_q| >= |L|-|B_q|.     (6)
Thus one common deletion set works for every subset and all subsequent coefficient choices, without a separate probabilistic statement for each subset.

At a fixed radius r>0 put w_j=|a_j|² r^(2j) and W=sum w_j. For the polynomial V=sum_(j in J) a_j z^j, exact discrete Fourier orthogonality gives
    Q_q(theta)=q^(-1) sum_(ell=0)^(q-1)
                    |V(r exp(i theta) zeta^ell)|²
              = sum_a |sum_(j congruent a) a_j r^j exp(i j theta)|².
Every singleton lane contributes its exact weight. Each colliding lane contains at most C+1 exponents, because their distinct quotients are separated by q>=N in [0,M]. By Cauchy-Schwarz its energy is at most (C+1) times its weight. Hence
    -W_bad <= Q_q(theta)-W <= C W_bad,
    W_bad=sum_(j in B_q) w_j.                           (7)
The bound holds simultaneously for ALL theta. If C=0 there are no collisions and equality is exact. If C>=1, |Q_q(theta)-W|<=C W_bad.

For M<=cN with fixed c, K=o(N) (from global zero upper support density), (5) bounds the number of q with W_bad>eta W by C(K-1)/eta (W>0). With unweighted w_j=1 the same applies to |B_q|. Take eta=sqrt(max(1,C(K-1))/N), tending to zero when C bounded and K=o(N). Outside a union of o(N) moduli, both the deletion count is o(K) and the weighted angular energy error is o(W) uniformly in theta. The weights can be any fixed per-N weights; they must not be chosen separately for each modulus. The conclusion applies to every actual support subset in [0,M] through (6). This is a global-prefix consequence of Fabry sparsity, not an assumption of large relative gaps. It only supplies well-conditioned singleton columns, not a positive target determinant or a cyclic root packet of the actual Taylor section for those moduli. Virtual evaluation circles always exist but need not annihilate T_d.

## 4b. Exact and approximate root-packet extraction obstruction

There is a stronger consequence of (5)-(7): exact full root packets at comparable moduli are incompatible with good collision deletion on the ACTUAL prefix, not merely unproved to coexist.

Let T_d have T_d(0)!=0 and support J in [0,d]. If it vanishes at every point r exp(i theta) zeta^ell of a nonzero q-grid, all its residue-lane sums vanish by the invertible Fourier transform. Any singleton lane with a nonzero coefficient contradicts this, regardless of radius or angle. In particular the constant lane must contain another exponent divisible by q. By the per-index divisor count in section 4, at most floor(d/N)(|J|-1) moduli in [N,2N] can possibly have a full q-packet of roots at ANY nonzero radius/angle. If d<=cN and |J|=o(N), this is o(N), so exact full packet extraction is impossible on all but o(N) moduli. In fact it is impossible at every modulus having even one singleton column. This statement is uniform over radii and angles and requires no estimate on the coefficients.

Approximate packets also have an explicit wall with no extra square-root-of-support loss. Put z_ell=r exp(i theta) zeta^ell, and let beta_ell=z_ell(1+u_ell) with arbitrary complex u_ell and |u_ell|<=delta. Use the normalized discrete vector norm ||v||_(q,2)=(q^(-1) sum_ell |v_ell|²)^(1/2), W=sum_(n in J)|a_n|² r^(2n)>0 and C=floor(d/N). The finite binomial expansion at each node gives the exact vector identity
    T_d(beta_ell)-T_d(z_ell)
       = sum_(h=1)^d u_ell^h sum_(n in J) binom(n,h) a_n z_ell^n.
For each h, discrete Fourier orthogonality and the lane size bound C+1 give
    ||(sum_n binom(n,h) a_n z_ell^n)_ell||_(q,2)
       <= sqrt(C+1) binom(d,h) sqrt(W),
since binom(n,h)<=binom(d,h) for n<=d (zero for n<h). Multiplication by the diagonal vector u_ell^h costs at most delta^h in this norm. The triangle inequality and binomial theorem therefore prove
    ||(T_d(beta_ell)-T_d(z_ell))_ell||_(q,2)
       <= sqrt(C+1) ((1+delta)^d-1) sqrt(W).            (8)
This holds for all perturbations simultaneously; it does not require their phases or errors to be independent. Unlike bounding each point separately by the coefficient l1 norm, it loses only the bounded maximal residue multiplicity, not sqrt(|J|).

If T_d(beta_ell)=0 for every ell and W_bad<=eta W with eta<1, (7)-(8) imply the necessary inequality
    (1+delta)^d - 1 >= sqrt((1-eta)/(C+1)),
and hence
    d delta >= log(1+sqrt((1-eta)/(C+1))).               (9)
The last step follows from log(1+delta)<=delta. Here d>=1; a nonzero constant has no roots at all. The beta_ell are not assumed distinct, so this is also a wall for arbitrary choices of nearest roots. With d comparable to N and global zero upper support density, the good weighted moduli of section 4 force a positive lower bound on d times the maximal relative root displacement, for every angular offset. The weighted good set is for a FIXED radius or fixed per-N coefficient weights, not uniformly for all radii; the exact singleton obstruction above is uniform for all radii. The perturbations can be complex and change both radial and angular coordinates.

For a partial packet let H be the set of nodes at which beta_ell is an actual root with |u_ell|<=delta. Set u_ell=0 outside H and apply (8). The resulting evaluation vector vanishes on H and is unchanged elsewhere. Its normalized norm is at least
    sqrt(W) [sqrt(1-eta)-sqrt(C+1)((1+delta)^d-1)]_+,
where [x]_+=max(x,0), by the reverse triangle inequality. On each remaining node the original value has modulus <=sqrt(|J| W) by coefficient Cauchy-Schwarz. Consequently
    q-|H| >= (q/|J|) [sqrt(1-eta)-sqrt(C+1)((1+delta)^d-1)]_+².  (10)
Thus at relative error o(1/d), good moduli require an unbounded number of missing nodes when |J|=o(N), but the missing fraction can still tend to zero. This does not by itself exclude a partial-packet method. It quantifies the necessary loss and is uniform in the angular offset.

This closes a tempting but false joint-extraction route: good collision moduli cannot simultaneously supply exact full section-root packets, and at a fixed radius cannot supply full packets at relative error o(1/d). Approximate annihilation must instead allow larger geometric errors, omit some nodes with a quantitatively controlled rank loss, or use non-cyclic actual root configurations. It is not enough to assume a phase-stable minor for a virtual evaluation circle and call it an actual Taylor-section constraint.

## 5. Exact arbitrary-phase obstruction with actual Taylor repairs

Distinct packet radii alone do not give (2). In the t variable take s_1=1, s_2=2, s_3=-3, all with multiplicity one and different moduli. For the three exponents k=4,5,7 in lane zero,
    t^7-7t^5+6t^4 = t^4(t-1)(t-2)(t+3).
This is zero on all three packets. The first two columns are independent (divide their entries by nonzero t^4; the two remaining functions are 1,t), so the rank is exactly two, not three. This works for every q>=1 in the z variable. These are genuine Taylor-section data: normalize T=(z^q-1)(z^q-2)(z^q+3)/6 so T(0)=1; put V=T+6 z^(4q)-7 z^(5q)+z^(7q). Take G to be the degree-7q Taylor truncation of the analytic log V near zero and F=exp G. The formal identity exp(log V)=V shows F agrees with V through 7q, so the actual degree-3q section is T and all three repair coefficients are nonzero. F is zero-free entire and the net repair contribution on those packets is identically zero, while F itself never vanishes. Thus an independent slot count and distinct radii cannot substitute for the analytic target budget; the true higher tail is necessary. These are finite-jet controls with polynomial G, NOT Fabry counterexamples. The fixed-function nested zero-defect obstruction of #76 remains applicable to arbitrary selected sparse windows.

## 6. Verification and residual

Exact integer regression executed: 450 determinant bounds (406 confluent and 154 zero-exponent subcases), 80 phase walls, 120 finite-field Fourier rank decompositions, 500 weighted incidence budgets and 20,828 energy bounds across 10,414 modulus fixtures. Further exact Gaussian rational replay: 500 independently displaced grid perturbations (36 zero-radius perturbation subcases), 246 singleton-lane walls and 3 exact binomial full packets. Equation (10) follows in writing from (8) and coefficient Cauchy-Schwarz; it is not a separate kernel endpoint. Exact integer regression verifies the determinant bound with log(x/y)>= (x-y)/x for x>=y>0 (integrate 1/t from y to x), hence rational lower bounds for integer packet radii, including confluent rows and zero exponent. It also checks the distinct-radius phase wall, actual residue ranks on finite-field cyclic packets, weighted divisor incidence, and angular Gram-energy bounds by exact residue sums for real integer coefficients. Tests do not establish the real exponential determinant theorem; that proof is written above. Four Lean candidates isolate the exact cubic repair relation, finite dual annihilation/transport, unit-phase chord bound and weighted incidence summation, not the analytic determinant proof. Local lean/lake unavailable; strict exact-head CI and named standard-axiom audit required.

Residual decisive gap: exact full-packet extraction at good comparable moduli is now ruled out by section 4b, as is o(1/d) full-packet approximation at fixed-radius weighted good moduli. Seek a controlled partial-packet or non-cyclic actual-root dual and a positive target minor on one fixed globally zero-upper-density F. The actual geometry and target alignment cannot be inferred from collision sparsity. The proof of #517 and its full dependency closure remain open. No GRH transfer premise, external search, priority claim, merge, registry or FC action.
