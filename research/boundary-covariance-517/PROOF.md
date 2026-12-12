# Boundary covariance, common-root budgets, and near-packet extraction wall

2026-12-12. WRITTEN supporting theorem and fixed-function obstruction to a proposed proof route. No unrestricted resolution or priority claim.

## Specification and scan

Read canonical Svyable/formal-conjectures main AGENTS.md blob 0e9ed03d43828254182649b4f99e02c3832305dd, exact unrestricted 517.lean blob 41f277cb76d31a525d257cbb79e27149207ec11a and HasGaps.lean blob 9e417ea87f7cc04b88e7e509d35db0f19eba90fb. Own main 5cf834053745f20239324e5d5ca9f10b33d66ce3, Lean v4.35.0-rc2. The apex remains Erdos517.erdos_517: strictly increasing exponents n_k, n_k/k -> infinity, nonzero coefficients, HasSum at every complex point, every complex fiber infinite. A finite fiber gives a nonpolynomial F=P exp G normalized to P(0)=1, G(0)=0 by subtracting the value, removing initial monomial/scalar, factoring finitely many zeros and integrating the entire logarithmic derivative of the zero-free quotient. These operations preserve zero upper Taylor-support density, equivalent to Fabry by counting between consecutive supported exponents. Conversely such a normalized transcendental F of zero upper density with finitely many zeros falsifies the apex at zero.

Reviewed open own PRs through #56. Dedicated exact-head CI for #55 at 4e469e4b99f49f7556c55c83d7f889a9a9306e4b (49030640325) and #56 at 339a0600c38bac97f53537d489a6a8ac4cbd4747 (49030599527) succeeded. This certifies their named finite cores, not analytic proofs. #56's common-packet negative control selects a small fraction of the roots as degree grows; it explicitly leaves open whether many positive-fraction selections prevent high normalized covariance. Selected gap: extract simultaneously useful, decorrelated cutoffs for one fixed F. Here isolate the exact algebraic common-root restriction, derive a quantitative covariance limit with explicit separation dependence, and kill the inference from no exact common roots, positive root fractions and all-intermediate local sparsity to uniform decorrelation. This does not prove that the constructed batches have positive normalized defects A_i of #56. No external claims, Borel independence or GRH assumption used.

## 1. Exact common-root inventory

For supported degrees n<m of exact nested sections T_n,T_m, normalized with constant 1, write T_m-T_n=z^(n+1)U where U is nonzero and has degree m-n-1. If a root alpha occurs in both with multiplicities s,t, their difference vanishes to order at least min(s,t) there by subtraction of the factorizations. Since alpha!=0, the same holds for U. Summing over the distinct common roots gives

    deg gcd(T_n,T_m) <= m-n-1.                         (1)

In particular adjacent degrees cannot share any root. This is sharp: for d>=1 and n>=d, choose A=1-z^d, B any degree n-d polynomial with nonzero constant and normalize AB to constant 1, then T_n=AB and T_(n+d+1)=T_n+c z^(n+1)A, c!=0. Their common roots are precisely those of A with its multiplicities (gcd(AB,z^(n+1)A)=A up to a nonzero scalar). All these nested polynomials are finite jets of a genuine zero-free entire function by exponentiating a finite Taylor truncation of log of the final polynomial.

If M>=2 nested sections have a common multiset of d>0 roots, (1) applied to each consecutive pair yields

    n_M >= n_1+(M-1)(d+1) >= M d+M-1.

If d>=eta n_M, with 0<eta<=1, then M<1/eta. (For M=1 the strict conclusion is not asserted.) Thus one cannot have arbitrarily many exact shared packets occupying a uniform positive fraction of every section. This is an exact restriction, not a quantitative estimate on nearly coincident roots.

## 2. Exact boundary covariance and separation

Take any finite selected root multisets with positive sizes d_i, all contained in |z|<=R, R>0, and let r>R, u=R^2/r^2 in (0,1). Write x_a=alpha_a/R and y_b=beta_b/R for a pair of samples, and L=max(ell_i,ell_j)+1 for fixed nonnegative integer log cutoffs. The actual covariance from #56 is

    K_ij(r)=(1/(d_i*d_j)) sum_(a,b) (u*x_a*conj(y_b))^L/(1-u*x_a*conj(y_b)).

This follows by geometric summation of the weighted root moments and needs no assumptions about angular distributions. Let c_ij be the proportion of pairs (a,b) with x_a=y_b and |x_a|=1. For those pairs x_a*conj(y_b)=1; all others have v=x_a*conj(y_b) != 1. Thus

    (1-u) K_ij(r) -> c_ij   as r decreases to R.        (2)

More explicitly, if all noncollision pairs satisfy |1-v|>=eta>0 and s=1-u<=eta/2, then

    |(1-u)K_ij(r)-u^L c_ij| <= 2s(1-c_ij)/eta.          (3)

Indeed |1-u v|>=|1-v|-s|v|>=eta/2 and |u v|^L<=1; sum over the noncollision pairs. If there are no noncollision pairs, the left side is zero and no eta is needed. For fixed cutoffs, |1-u^L|<=L(1-u) by a finite geometric sum. Every diagonal collision mass is positive whenever that sample has a point on |z|=R. In that case (2) implies for two such samples

    K_ij/sqrt(K_ii K_jj) -> c_ij/sqrt(c_ii c_jj).       (4)

The diagonal terms are real nonnegative by their squared-moment definition and positive near the boundary. In particular disjoint fixed multisets with both outer radii R have limiting correlation zero. For full simple-root samples all on the same circle, (1) bounds this limit by (m-n-1)/sqrt(nm). Formula (3) identifies exactly why no uniform inference survives changing the separation eta with the cutoff. This is a boundary limit for fixed data, not a limit interchanging moving n, ell or radii.

## 3. Stronger fixed-function obstruction

**Theorem.** There exists one transcendental zero-free entire F=exp G, F(0)=1, F'(0)=1, with the following properties. For arbitrarily large integers j there are batches of j supported cutoffs n_(j,1)<...<n_(j,j), selected simple roots of each exact section, and one radius r_j enclosing all the selected roots, such that:
- all selected roots escape every fixed disk as j increases;
- each selection has at least half the degree of its section;
- the sections in a batch are pairwise coprime;
- successive degree differences are at least j;
- the support fraction is at most 1/j at EVERY integer cutoff between the first and last of the batch;
- every real normalized covariance from #56, with ell_i=n_(j,i), is greater than 1-1/j;
- there are arbitrary long prescribed blank windows after each last cutoff.

The construction has upper support density one (and cofinal density zero), so it is not a Fabry counterexample. The real normalized covariance assertion concerns correlation, not the absolute diagonal budgets, and does not assert positive A_i. This strengthens the finite-family, small-selected-fraction exact common-packet obstruction in #56.

Proof. Build polynomial logarithms G_j, starting G_0=z (so exp G_0 has first coefficient 1), preserving every previously locked coefficient of G. At stage j>=2 let N_prev be the previous locked degree (initially 1). Choose R>max(8j, 4 R_prev), where R_prev is the previous stage's annular scale (initially 1), and put a=R/2. Let H=exp G_prev, which is nonvanishing on the closed disk |z|<=a. Choose a small delta>0, say delta<=2^(-j-8). By local uniform Taylor convergence choose M>N_prev with M large compared to N_prev (in particular (M-N_prev)/(M+1)>=1-1/j) and polynomial prefix A of degree M satisfying
    |A/H-1|<delta on |z|<=a,
preserving the previous exact jet and with every coefficient at N_prev<k<=M nonzero. To see this, truncate H at M then perturb only any zero coefficients in this finite new range by sufficiently small nonzero complex numbers. Since min|H|>0 on the disk, choose their total norm small enough. This preserves A(0)=1 and A'(0)=1.

Pick n arbitrarily large compared with M and j^2, in particular (M+1+j)/n<=1/j and n+(j-1)j<=2n. Insert a monomial of degree n, T=A+c z^n, with c close to R^(-n). For n large the monomial is smaller than delta*min|H| on |z|<=a, but larger than max|A| on |z|=2R. Thus T has no zeros on |z|<=a, all n roots lie in |z|<2R, by the triangle inequality and Rouche respectively. Choose c in a small open disk about R^(-n) preserving both strict bounds and avoiding multiple roots. Indeed a nonzero multiple root alpha would satisfy alpha A'(alpha)-n A(alpha)=0; this is a nonzero polynomial with constant -n. Each of its finitely many nonzero roots prescribes only one possible c. Hence T has n simple roots.

Call these roots alpha_1,...,alpha_n and let R_*=max|alpha_k|. Set the planned cutoffs n_i=n+(i-1)j for i=1,...,j. Initially consider the *same* root multiset at each planned cutoff (not claiming it belongs to all actual sections). By (2)-(4) at R=R_*, its normalized covariances all tend to one as r decreases to R_*; c_ij=c_ii=c_jj>0, since there is at least one outermost root. Choose a fixed r>R_* sufficiently close that all real normalized covariances exceed 1-1/(2j). For this fixed finite family and fixed r, the Gram entries are continuous functions of the sample points in |z|<r, by the finite kernel; the diagonal entries are strictly positive at the repeated base sample. Consequently there are disjoint disks around the n simple roots, contained in a<|z|<r, sufficiently small that any choice of one point in each disk for each sample still gives real normalized covariances >1-1/j. This is a finite open condition with a strict margin; no interchange of moving limits.

Add successively nonzero monomials at the planned n_i for i>=2, with coefficients small enough that on each root disk boundary the TOTAL perturbation from T is smaller than min|T| there, and on |z|<=a its modulus is <delta*min|H|. This can be ensured by allocating delta and the finite boundary margins across the j-1 additions. Each new section has exactly one root, counted with multiplicity, in each disk, by Rouche, so these roots are simple. Other roots need not be inside r. In choosing each coefficient avoid the finitely many values for which the new polynomial vanishes at any root of ANY previous section in the batch: each such nonzero root determines a single forbidden coefficient. This gives pairwise coprimality without losing any strict norm bound. The cutoffs are all supported. All selections have n roots out of degree <=2n, all lie outside a, and all normalized covariances satisfy the strict condition. From n through n_j the prefix contains at most M+1+j nonzero coefficients, proving the claimed support bound at all intervening cutoffs. Denote the final polynomial by T_final.

Now lock the whole batch and a blank window through any chosen integer N_j>=n_j (e.g. N_j>=n_j+j^2 or an arbitrary larger target). On |z|<=a, T_final/H differs from 1 by less than 3delta. The convergent log series gives an analytic logarithm L=G_prev+log(T_final/H) with constant zero and log correction of modulus <=6delta there (since 3delta<1/2). Put G_j=[L]_{<=N_j}. The formal exponential identity exp G_j = T_final modulo z^(N_j+1) proves that the exact new Taylor jet has the desired blank window. The old log jet is preserved through N_prev because T_final and H agree there. Since G_prev is a polynomial of degree <=N_prev<=N_j, Cauchy's coefficient estimate on |z|=a gives sup_(|z|<=j)|G_j-G_prev| <= 6delta/(1-j/a) <=12delta. The sum of these bounds is finite, so G_j converges uniformly on every compact disk to entire G. All locked jets survive by coefficient convergence on fixed circles. F=exp G is zero-free with the specified constant and linear coefficient; infinitely many inserted nonzero terms make it transcendental. The dense repair prefix at M guarantees support fraction >=1-1/j there, while the batch prefixes have fraction <=1/j. Hence upper density one, and no claim of Fabry sparsity globally. R increasing ensures root escape.

The only analytic inputs are polynomial factorization, elementary geometric series, continuity, Taylor convergence, Cauchy and Rouche. Each use of Rouche counts roots inside specified contours, not merely approximate roots from numerical evidence.

## 4. Consequence and residual gap

Exact root overlap, positive sample fractions, large absolute degree separation, coprimality and low support density at every intermediate cutoff of a batch do NOT together supply uniform normalized covariance decay, even in one fixed zero-free entire function with escaping root samples. Formula (3) gives a usable separation certificate only when the radial slack s is controlled relative to the actual noncollision separation and L. The near-root construction exploits the opposite order of limits: choose r first using fixed base data, then make actual sections arbitrarily close.

Ranked frontier after this result:
1. Extract covariance control together with positive comparable defects, using all-scale coefficient information and not just normalized correlation.
2. Relate near-root perturbation geometry to true repair-tail energies E_F,E_G and the weights in #56; the obstruction above does not show these joint quantities can all be favorable.
3. Prove an actual violation D(w)>sqrt(E_G Q(w)) for the same hypothetical zero-upper-density F, or another unconditional contradiction. #517 remains unresolved. Do not infer failure of the full joint inequality or existence of a counterexample.

## 5. Verification

The serialized exact BigInt rational checker was executed in the tool runtime and returned {"pairKernel":588,"collisionError":1383,"nearPacket":12,"negative":1,"gcdBudget":1280,"sharpGcd":84,"lockedJet":32,"fraction":8400}. It tests finite complex-rational geometric kernel sums, explicit boundary/collision remainder bounds, disjoint near-regular-packet high covariance, exact rational gcd budgets for nested polynomials with sharp controls, exact locked logarithmic/exponential jets, and integer positive-fraction bounds. Packet tests are finite sample geometry, not assertions that these specific rational packets are roots of actual entire sections. The written construction supplies the actual nested sections. Local Lean/Lake absent (node available); the new Lean candidate certifies only the finite scalar degree-span and reciprocal fraction bounds and a scalar kernel cancellation identity after CI. No analytic theorem or infinite passage is machine-certified; no historical priority, external search, public submission, or solved-status change.
