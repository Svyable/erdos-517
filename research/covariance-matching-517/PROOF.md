# Inverse covariance: weighted matching certificate and boundary concentration wall

2026-12-12. WRITTEN supporting inequality and fixed-function obstruction. Not a resolution of unrestricted Erdős 517.

## Specification, scan, and backwards dependencies

Canonical Svyable/formal-conjectures AGENTS.md on main: blob 0e9ed03d43828254182649b4f99e02c3832305dd. Exact FormalConjectures/ErdosProblems/517.lean: blob 41f277cb76d31a525d257cbb79e27149207ec11a; HasGaps.lean: blob 9e417ea87f7cc04b88e7e509d35db0f19eba90fb. Own main 5cf834053745f20239324e5d5ca9f10b33d66ce3, Lean v4.35.0-rc2. Full target Erdos517.erdos_517: for strictly increasing natural n_k with n_k/k -> infinity, nonzero a_k and HasSum of a_k z^n_k to f(z) at every complex z, each complex fiber is infinite.

A finite fiber gives a transcendental normalized F=P exp G, P(0)=1 and G(0)=0: subtract the value, remove an initial monomial and scalar, factor finitely many zeros, and integrate the entire logarithmic derivative of the zero-free quotient. These operations preserve zero upper Taylor-support density; counting between consecutive supported exponents shows its equivalence with Fabry gaps. Conversely a transcendental F with zero upper support density and finitely many zeros falsifies the apex at zero. This is the existing written reduction, not a new kernel certificate.

Scanned own main tree, own Borel-residue rigidity note and open PRs through #58; no external sources consulted. Borel classification is motivational only and no Borel independence claim is used in this proof. #56 gives a joint repair budget with exact covariance; #57 proves its fixed-sample boundary collision limit and high-correlation batches with many near-matched roots; #58 gives an inverse frame on a repair band of width w<=h (top-gap length) and charges actual repair energy to a near-root matching when that frame has positive lower bound. Exact-head dedicated CI for #58, cc2b4668073455aa578b458977467dc6967aadf6, run 49036511165, succeeded; only its named finite cores are certified.

Backwards gaps: (1) turn high covariance into enough matched root mass for the inverse frame, or identify the required missing hypotheses; (2) transport actual pressure and weighted energy across cutoffs on one F; (3) derive a contradiction under zero upper support density. This cycle attacks (1) by deriving a finite weighted graph certificate and proving that normalized covariance alone cannot supply the necessary participation, even within the exact repair bandwidth of #58. The bridge from GRH methodology is deterministic concentration/second-moment geometry; no GRH hypothesis, transfer theorem, literature claim, or independence assumption is used.

## 1. Exact inverse matching certificate

Take two nonempty selected root multisets alpha_a (a=1,...,d_i) and beta_b (b=1,...,d_j), counted with multiplicity. Choose R>0 enclosing both sets, r>R, u=R²/r², s=1-u, x_a=alpha_a/R, y_b=beta_b/R. Fix nonnegative integer log cutoffs ell_i,ell_j and L=max(ell_i,ell_j)+1. The Gram entry of #56 is the finite sum

    K_ij = (1/(d_i d_j)) sum_(a,b) (u v_ab)^L/(1-u v_ab),
    v_ab=x_a conjugate(y_b).

This follows by geometric summation of the product of weighted moment sequences; absolute convergence holds since u<1. Its diagonal is nonnegative by the squared-moment representation. Put A_i=s K_ii, A_j=s K_jj, and assume both are positive. The real normalized covariance is c=Re K_ij/sqrt(K_ii K_jj); thus s Re K_ij=c sqrt(A_i A_j).

For any threshold delta>0 with 2s<=delta, form the bipartite graph of pairs with |1-v_ab|<delta. Give each such edge weight

    w_ab = |s (u v_ab)^L/(1-u v_ab)| <= 1.

The last bound uses |1-u v|>=1-u|v|>=s. Every other pair has weight <=2s/delta since |1-u v|>=|1-v|-s|v|>=delta/2. Moreover

    |1-x conjugate(y)|² = |x-y|²+(1-|x|²)(1-|y|²),

so edges match within delta R in Euclidean distance and both endpoint moduli are at least max(0,1-delta) times R. These statements hold for repeated roots as well as distinct roots.

Write W=sum_edges w_ab and let the weighted row/column degrees be a_a,b_b (these degree weights are unrelated to Taylor coefficients). Let U_i(h),U_j(h) be sums of the h largest row/column degrees, padded by zeros beyond their sizes. Let D_i,D_j be their maximum single degrees. For any maximal matching of size h, its endpoints cover every edge; otherwise one uncovered edge could be added. Thus

    d_i d_j [c sqrt(A_i A_j)-2s/delta]_+
       <= W <= U_i(h)+U_j(h) <= h(D_i+D_j).                (1)

The first inequality takes the real part of the exact Gram sum, bounds the far pairs by their total absolute contributions, and uses W>=0. This uses no independence, no common-root separation hypothesis and no angular regularity assumption. In particular the finite certificate

    U_i(H-1)+U_j(H-1) < d_i d_j [c sqrt(A_i A_j)-2s/delta]_+

forces every maximal matching to contain at least H pairs. When D_i+D_j>0, division in (1) gives a simpler lower bound. If D_i+D_j=0, the left side must vanish. One sufficient positive-fraction regime: A_i>=a/d_i, A_j>=a/d_j, c>=rho>0 and 2s/delta<=rho a/(2 sqrt(d_i d_j)), with D_i+D_j<=D>0. Then h>=rho a sqrt(d_i d_j)/(2D). For comparable d_i,d_j this is a positive matched fraction provided a/D is bounded away from zero. It is not asserted that Fabry sparsity supplies these assumptions. A larger matching may be found directly using the exact graph. The weights are absolute kernel terms; no cancellation is ignored in the actual left hand side.

The graph estimate can be used with #58 when the resulting matching covers enough nodes at a suitably shallow annulus and has the required offset-band Gram lower bound. It does not claim such a bound from the graph alone. In particular a matched fraction bounded below by a small positive constant need not suffice for a large repair bandwidth.

## 2. Fixed-function falsifier of normalized-covariance-to-frame inference

**Theorem.** There is a single transcendental zero-free entire F=exp G, F(0)=F'(0)=1, and for every integer j>=2 two exact nested Taylor sections T_n,T_m (depending on j) with all of the following properties:
- n<m<2n; both sections are supported cutoffs, and their support fraction at every integer cutoff between n and m is <=1/j.
- The earlier section has exact top gap h=p-1, with p>=4j, and the actual repair offsets are J={0,...,p-1}, so w=p-1=h as required by #58.
- All roots of both sections, counted with multiplicity, escape every fixed disk along the pairs. Use every root of each section as its selected sample.
- The two sections are coprime. At a common sampling radius r enclosing all roots, with ell_i=n, ell_j=m, the real normalized covariance exceeds 1-1/j.
- With R_* the maximum modulus of the roots of both actual sections, at distance tolerance R_*/64, any injective matching has at most p-1 pairs, and (p-1)/n<=1/j.
- At the chosen r the rescaled diagonal energies satisfy A_i<=3p/n² and A_j<=3p/m², where s=1-R_*²/r². In particular d_i A_i and d_j A_j tend to zero along these pairs.
- Arbitrary finite following blank windows can be prescribed during the construction.

Consequently every such near matching has evaluation Gram on the actual p-dimensional repair-offset space of rank at most p-1. Its least eigenvalue is exactly zero (including the case of an empty matching). No choice of lower-frame estimate in #58 can repair the rank deficit at this tolerance. This kills the inference even with full samples, bounded degree ratio, the exact offset-band width hypothesis, and sparse support throughout the intermediate interval. The function constructed has upper support density one, deliberately; it is not a Fabry counterexample. Nor is it asserted to have positive comparable normalized defects A_i of #56 (the present A_i denotes a rescaled covariance diagonal, not that log defect).

Proof. We first describe one stage with an arbitrary locked prefix from a polynomial logarithm H_0 and H=exp H_0, normalized to H(0)=1,H'(0)=1. Let N_prev>=deg H_0 be the locked degree. Choose a>=2j growing without bound from stage to stage, U=16a, R=4U. Let delta_0>0 be at most 2^(-j-12). Since H is entire and nonvanishing, approximate H on |z|<=U/2 by its Taylor polynomial A of degree M>N_prev, with relative error <delta_0, preserving its coefficients through N_prev. Choose M arbitrarily large and perturb the finitely many zero coefficients in the new range N_prev<k<=M by sufficiently small nonzero numbers (the positive disk minimum of |H| allows this). Then every coefficient in this new range is nonzero, and choose M with (M-N_prev)/(M+1)>=1-1/j. If necessary take a smaller initial approximation tolerance so the final relative error is still <delta_0. A has exact degree M.

Choose integer p>max(M,4j) sufficiently large that |(z/R)^p|<=delta_0 on |z|<=a. Define

    D(z)=1-(z/R)^p,
    B(z)=sum_(k=0)^(p-1) (z/R)^k = D(z)/(1-z/R).

B has the p-1 distinct outer packet roots other than R. Choose d arbitrarily large, with d>M+p, and set c=U^(-d), b=2d, C=(U/8)^(-b)=(2a)^(-b). Take d so large that c z^d is smaller than delta_0 min|H| on |z|<=U/2 and dominates |A| on |z|=2U. This is possible since the respective factors are 2^(-d) and 2^d. Define T=(A+c z^d)D. Its inner factor is zero-free on |z|<=U/2 by |A/H-1|<delta_0 and the small monomial, and has all d roots inside |z|<2U by Rouche. Its other p roots lie exactly at R times the pth roots of unity. The degree is n=d+p, the next largest support degree is d because M+p<d, and its top gap is exactly p-1.

Now form the exact later section before a small perturbation:

    T'_0 = T+C z^b B
          = B [ (1-z/R)(A+c z^d)+C z^b ].

Here b>n, and the new repair exponents are precisely b,...,b+p-1. The bracket is degree b (since b>d+1), with all b roots inside |z|<U/4 by Rouche: there |C z^b|=2^b dominates the uniformly bounded |(1-z/R)(A+c z^d)| for d large. The bracket has no zero on |z|<=a: the first summand is bounded below by a fixed positive constant there (A+c z^d approximates H), and |C z^b|<=2^(-b). Its other p-1 roots are the roots of B, exactly on |z|=R and simple (the bracket has no roots there). The degree is m=b+p-1<2n. On |z|<=a, |B(z)|<=1/(1-a/R)<2, so the repair term is bounded by 2*2^(-b), which can be made smaller than delta_0 min|H| there. Choose d sufficiently large also that (2(M+1)+2+p)/(d+p)<=1/j and p/n<=1/j. This yields the support bound at EVERY cutoff from n through m; the numerator bounds the total supported degrees through m. All strict choices can be made simultaneously by increasing d.

For this fixed unperturbed pair and ell_i=n,ell_j=m, let r decrease to R. From the kernel formula, s K_ij tends to the fraction of exactly coincident boundary pairs: for v=1 the scaled kernel is u^L ->1; for v!=1 its denominator has nonzero limit and s times it tends to zero. With full root samples the two diagonal limits are p/n² and (p-1)/m², and the cross limit is (p-1)/(nm), since these are the p-1 common simple packet roots. The interior roots do not contribute to the limits. Hence the normalized real covariance tends to sqrt((p-1)/p)>1-1/(4j), using p>4j and sqrt(1-t)>=1-t. Select a fixed r>R sufficiently close that the real covariance exceeds 1-1/(2j) and the two scaled diagonals are less than 2p/n² and 2p/m². Both diagonal energies are positive.

Perturb only the coefficient at b, writing T'=T'_0+epsilon z^b. Choose epsilon arbitrarily small and nonzero, avoiding cancellation of the coefficient C at b and the finitely many values for which T' vanishes at a root of T: each nonzero root of T prescribes one value of epsilon. This makes the sections coprime without changing the repair band. By strict Rouche margins on |z|=a and |z|=U/4, T' has no roots in the first disk and exactly b roots in the second. Small disjoint root disks about the p-1 outer roots, contained in |z|<r and within R/32 of their centers, each retain one root. These plus the interior roots account for the entire degree m. The root multiset depends continuously on epsilon in this finite setting: small disjoint disks around every distinct root of T'_0 retain its multiplicity by Rouche, with arbitrarily small radii. Thus the finite Gram entries at the already chosen r and R_* (the maximum actual root radius) are continuous; R_* tends to R. Choose epsilon small enough that the real covariance still exceeds 1-1/j, R_*<=2R, and s K_ii<=3p/n², s K_jj<=3p/m² for s=1-R_*²/r². In this continuity argument r is fixed first, so no interchanging moving boundary limits occurs. No exact shared root is needed for the high actual covariance.

Any earlier inner root has modulus >U/2 while any later inner root has modulus <U/4, so their distance exceeds U/4=R/16. Any earlier inner root has modulus <2U=R/2 while later outer roots have modulus >=31R/32; earlier outer roots are also separated from later inner roots. Since R_*/64<=R/32, only earlier outer to later outer pairs can meet that tolerance, and there are only p-1 later outer roots. In the actual offset space J of size p, each matched node supplies one linear evaluation row; at most p-1 rows imply a nontrivial nullspace by finite linear algebra. This proves the exact rank obstruction, not just failure of a sufficient frame certificate. The upper diagonal bounds yield n A_i<=3p/n and m A_j<=3p/m, tending to zero. Notice the distinction between near-perfect normalized correlation and participation at the natural scale 1/n.

Finally iterate these stages inside ONE entire function. Start H_0=z and N_prev=1. At each stage ensure all changes above degree N_prev; indeed p>M>N_prev and d,b>N_prev. On |z|<=a, T'/H differs from one by <6 delta_0: use the two relative approximation errors, the small factor perturbation D-1, the small repair term and a sufficiently small epsilon z^b/H. The numerical bound follows from |(A+c z^d)/H-1|<2 delta_0, |D-1|<=delta_0, and each repair perturbation <delta_0. This disk ratio has a logarithm by the series for log(1+w), with norm <=12 delta_0 and constant zero. For any chosen N_j>=m, including arbitrary prescribed longer blank window, set G_j equal to the Taylor polynomial through N_j of H_0+log(T'/H). Its exponential agrees exactly with T' through N_j by the local log/exp identity; it preserves the old logarithmic jet through N_prev because T' and H agree there. Since deg H_0<=N_prev, Cauchy estimates on radius a give sup_(|z|<=j)|G_j-H_0|<=12 delta_0/(1-j/a)<=24 delta_0. Replace H_0 by G_j, N_prev by N_j. Summable bounds imply locally uniform convergence to an entire G; each locked Taylor jet survives by coefficient convergence on fixed circles and the same for exp G. All selected roots are outside a, which tends to infinity. Infinitely many inserted supported degrees make F transcendental; the fixed constant/linear jet survives. Dense prefixes at M have fraction at least 1-1/j because p>M, so the upper support density is one, whereas the sparse pairs have fraction <=1/j. This proves the fixed-function obstruction with the correct density quantifier.

## 3. Implications for the unrestricted proof

The inverse covariance step must control absolute diagonal participation and/or local weighted degrees, not only normalized covariance. The theorem above is compatible with the #56 joint energy inequality and #58 transport theorem: the former normalizes small diagonal energies, and the latter requires a positive lower frame that actually fails in these pairs. It does not refute a theorem using zero upper support density at ALL large cutoffs or positive comparable log defects.

The next high-leverage target is to relate diagonal participation and actual log defect jointly, at adaptive radius, to the prefix and repair energies of the same hypothetical F=P exp G. Either show concentration on o(n) boundary nodes cannot carry sufficient positive pressure, or charge the concentrated part directly without requiring a bulk inverse frame. Exact root distance graphs and (1) give a finite matching certificate for the nonconcentrated part. The unconditional all-scale implication is open. No external claims or priority assertions.

## 4. Reproducible verification and certification boundary

Serialized exact BigInt rational checker run in tool runtime: {"distanceIdentity":81,"kernelBounds":2187,"weightedCover":512,"packetCollision":12,"radialCertificates":70,"nestedSupport":35,"coprimeCertificates":35,"negative":49}. It checks complex-rational distance identities and kernel envelopes, all 512 unweighted graph masks with deterministic positive edge weights, synthetic cyclic boundary-packet collision energies by exact geometric sums, actual nested polynomial bandwidth and strict rational Rouche contour inequalities with a small monomial perturbation, coprimality certificates over the prime field of order 1009 (leading coefficients remain nonzero), and the rank-deficit/count numerical regime. Synthetic packet moments are deliberately separated from the actual nested polynomial fixtures; no numerical root approximation is used as proof of the fixed entire construction. Local lean/lake unavailable. Three scalar Lean candidates (complex distance identity, disk inequality, matching budget algebra) and dedicated CI with warning-as-error and named transitive axiom audit are supplied. They are not yet kernel-verified, and do not formalize the graph or infinite analytic construction. No external search, publication, or solved-status change.
