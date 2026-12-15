# Joint cyclic angular recovery from global upper sparsity

**WRITTEN supporting theorem and obstructions; unrestricted Erdős 517 remains open.**

## Specification and selected gap

Read canonical Svyable/formal-conjectures AGENTS.md on main (blob 0e9ed03d43828254182649b4f99e02c3832305dd), exact FormalConjectures/ErdosProblems/517.lean (blob 41f277cb76d31a525d257cbb79e27149207ec11a), and own PRs #113 and #114 in full at 547ccc70ec820366a3a6d3db02f8beac6853fd25 and a1be0a195380b2ca741391fb9ae8e307a8c15d0e. Scanned own current PR inventory through #114 and focused on section, variance, entropy and residue work. #114's exact-head finite arithmetic run 49388264527 and ordinary Lean run 49388264203 both succeeded. Those checks do not certify the written analytic argument. No external literature, GRH assertion or outside research used.

Apex: for strictly increasing natural exponents n_k with n_k/k -> infinity, nonzero complex coefficients a_k and HasSum (a_k z^(n_k)) (f z) at all complex z, every complex fiber of f is infinite. The existing written equivalent target excludes nonpolynomial entire F=P exp G with nonzero polynomial P, entire G and zero upper density of the actual Taylor support. Normal convergence follows by bounding terms at a larger radius. Subtract a finite-fiber value, remove the finitely many zeros with multiplicity, integrate the entire logarithmic derivative of the zero-free quotient. Conversely enumerate the infinite zero-density support of such F to obtain a counterexample at zero. No new kernel certification of this reduction.

Backward gap ledger: (1) global finite-fiber contradiction; (2) incompatible prediction and actual sparse-gap recovery budgets at the same radii; (3) extraction of genuine joint angular tests without assuming independence. #113 has the determinant angular law and its linear moments. #114 obtains cofinal whole-mask moment suppression with a radial retreat, for arbitrary prescribed prediction lengths. This cycle attacks (3): show that the entire joint law of angular residues approaches independent uniform angles for most comparable moduli, and give a stronger nonlinear determinant test than the previous linear moment mask. This is a statement about the auxiliary positive angular law, not about independence of Taylor coefficients. The global incompatibility (2) remains open.

## 1. Actual angular law and row geometry

For nonpolynomial entire F=sum a_n z^n, put a_n=0 for n<0. Fix J>=1,r>0 and let C have rows i>=0 and columns j=0,...,J-1 with entries a_(i-j) r^i. Column scaling does not change the subspace spanned by these actual shifted Taylor columns. The Gram G=C* C is positive definite, since multiplication by the nonzero analytic F(rw) is injective on polynomials. All columns are in H² by entire convergence. Set Phi=C G^(-1/2), Pi=Phi Phi*, p_i=Pi_ii, so Phi*Phi=I and sum p_i=J.

Write phi_j(w) for the column functions of Phi. Their joint angular probability density with respect to product normalized circle measure is

    |det[phi_j(z_l)]_(l,j=1..J)|² / J!.

Expansion of the determinants and integration using orthonormality proves normalization. This is the same law as #113: changing the basis in the actual shifted columns gives a constant multiple of the Vandermonde times prod_l F(r z_l). In particular for any real positive bounded continuous circle multiplier W, its product moment is exactly

    E prod_(l=1)^J W(z_l) = det(Phi* W Phi).                 (1)

Here W acts by multiplication on L². This follows by the same determinant expansion. No probabilistic independence premise.

Fix a retained row cutoff N and let U be the support of actual rows in [0,N], s=|U|. Put eta=sum_(i>N) p_i. For integer modulus p>=1 call row i in U colliding if another row j in U has j!=i and j congruent to i modulo p. Let B_p be this set and L_p be U minus B_p. Define

    gamma_p=sum_(i in B_p) p_i, tau_p=eta+gamma_p.

Let P_good be the orthogonal row projection onto L_p. Rows absent from U already vanish in Phi, so tr(I-Phi*P_good Phi)=tau_p. All quantities use the actual support of F, not its outer factor or a quotient by P.

## 2. Exact cyclic marginal completion (new)

Suppose first that tau_p<1. Set Q=Phi*P_good Phi. Its eigenvalues lie in (0,1] because tr(I-Q)<1. The columns Psi=P_good Phi Q^(-1/2) are an orthonormal basis of the normalized good-row subspace.

For the joint angular law defined using Psi, the pushforward under (z_1,...,z_J)->(z_1^p,...,z_J^p) is exactly product normalized Haar measure. Indeed expand its finite determinant polynomial as a sum of monomials z_1^(i_1)...z_J^(i_J) with all i_l in L_p. When one averages the squared determinant over the p possible lifts of each of the J circle coordinates, a cross term survives only if i_l and i'_l agree modulo p in every coordinate l. Each residue is represented by at most one row of L_p, so these equalities force i_l=i'_l. The remaining sum is constant, equal to its integral one after normalization. This argument is exact character orthogonality in each coordinate. It does not require independent inputs to the determinant law.

The full and good-row Slater determinants divided by sqrt(J!) are unit vectors u,v in L² of the J-torus. Expanding determinants gives

    <u,v> = det(Phi*Psi) = sqrt(det Q).

For any unit vectors u,v, their squared-density total variation is at most sqrt(1-|<u,v>|²). To prove this, adjust v by a constant phase to make the inner product real nonnegative, bound | |u|²-|v|² | by |u-v| |u+v|, integrate and use Cauchy-Schwarz and the exact norms of u+v and u-v. Pushforward cannot increase total variation (test measurable sets by their inverse images). Since prod(1-t_i)>=1-sum t_i for t_i in [0,1], det Q>=1-tau_p. Thus, with TV defined as supremum over measurable sets of probability difference,

    TV(law of (z_1^p,...,z_J^p), Haar^J) <= sqrt(tau_p).      (2)

When tau_p>=1 the bound is trivial since TV<=1. This is a simultaneous joint-law estimate, not merely a collection of marginal second moments. For arbitrary complex coefficients the finite expansion for Psi and inner product for u,v are valid; the infinite Phi determinant is a finite determinant of H² functions and the integral identities follow by orthonormality and Fubini (or finite approximations in L²). The actual functions are analytic past the circle.

## 3. Nonlinear determinant recovery with a uniform tilt test

Equation (2) alone need not control log product moments uniformly as J increases. We now derive a sharper bound that does not exponentiate J in its error.

Let W(z)=W_0(z^p) for real continuous 0<m_W<=W_0<=M_W. Write c=integral W_0, L=||W_0-c||_inf. Multiplication by W-c has Fourier coefficients only at nonzero multiples of p. In the good-row basis its compression is zero by residue injectivity. For any unit vector u in C^J put a=||(I-P_good)Phi u||². Splitting Phi u into good and remaining rows gives

    |u* [Phi* W Phi-c I] u| <= L(2 sqrt(a(1-a))+a).

Take an orthonormal eigenbasis of the Hermitian difference matrix and sum. The sum of the a values is tau_p. By Cauchy-Schwarz,

    ||Phi* W Phi-cI||_1 <= L (2 sqrt(tau_p(J-tau_p))+tau_p).

Every eigenvalue of Phi* W Phi and the scalar c is at least m_W. The scalar mean-value bound for log, summed in this eigenbasis, therefore proves

    |log E prod_l W_0(z_l^p) - J log c|
      <= (L/m_W)(2 sqrt(tau_p(J-tau_p))+tau_p).              (3)

This holds even if tau_p>=1. For fixed upper and lower bounds on W_0 it is uniform over the choice of the periodic test. It controls nonlinear angular product moments using only a trace of actual collided or discarded rows, not a factor exponential in J.

For the finite-fiber target F=P exp G at an exterior radius r, use the normalization and logarithm H_r of #113/#114:

    h_n=g_n r^n-conj(s_n)/(n r^n), s_n=sum roots alpha^n,
    Q(H)=sum n|h_n|², A_J(H)=Q(H)-log D_J(H).

The outer exp H has the same modulus as normalized F. The written determinant envelope log D_J(H)<=Q(H) of #103/#104 is used with its analytic-past-circle hypotheses. This dependency is not kernel-certified. The joint law above is its exact angular law, because normalization by a scalar does not affect the law. For analytic V(u)=sum_(k>=1) v_k u^k past the closed disk, take W_0=exp(2 Re V), c_V=integral W_0 and E_p(V) equal to the right side of (3). Multiplying by exp(V(w^p)) gives exactly the product moment in (1). Comparing the upper envelope at H+V(w^p) with (3) gives

    A_J(H) >= -2 Re sum_(k>=1) kp conj(h_(kp)) v_k
               -p sum_(k>=1) k|v_k|²
               +J log c_V-E_p(V).                            (4)

All infinite sums here converge absolutely by analyticity. In particular H^(p)(u)=sum_(k>=1) h_(kp) u^k is analytic past the closed disk (Cauchy bounds for H). Choosing V=-H^(p) gives the nonlinear residue recovery charge

    A_J(H) >= sum_(k>=1) kp |h_(kp)|²
               +J log integral exp(-2 Re H^(p))-E_p(-H^(p)).  (5)

The middle term is nonnegative by Jensen and the zero constant term. Unlike the linear whole-mask test of #114, it retains a positive log product-moment charge. Its error can grow with the actual residue-log amplitude, so no uniform benefit is asserted for unbounded H^(p). One bounded single-mode test, valid for every t>=0, takes V(u)=-t phase(h_p) u (arbitrary phase when h_p=0):

    A_J(H) >= 2 p |h_p| t-p t²+J log I(t)-E_p(V),
    I(t)=integral exp(2 t cos theta) dtheta/(2 pi)
        =sum_(k>=0) t^(2k)/(k!)².

For t=|h_p| this adds J log I(|h_p|) to the isolated mode energy, subject to the explicitly retained error. Derive the series for I by multiplying the two exponential series and taking the constant coefficient. These are necessary constraints for each modulus; they must NOT be summed over moduli as if there were distinct prediction-deficit budgets.

## 4. Deterministic comparable-modulus averaging

For integers d>=1 take p in [d,2d-1]. For a fixed row i in U and another row j!=i, every such collision implies |i-j|=kp with positive integer k<=floor(N/d). For each k at most one p is possible. Union bound over j gives at most (s-1) floor(N/d) bad moduli per row. Weight by p_i and sum, using sum_i p_i=J:

    (1/d) sum_(p=d)^(2d-1) tau_p
       <= eta+J(s-1) floor(N/d)/d.                           (6)

This uses actual deterministic overlap, no random divisor heuristic or independence. In combination with (2), the mean squared TV satisfies the same bound. Formula (6) is useful even if the unweighted number of collided pairs is much larger than d. A direct count of all pairs would not give the required estimate for general zero-density supports.

## 5. Cofinal extraction with growing but preassigned J

Let F be nonpolynomial entire with global zero upper Taylor-support density. Fix any prescribed integers J_l>=1 and numbers 0<eps_l<=1 tending to zero. Choose actual consecutive supported degrees n0<n1 with effective row gap g=n1-(n0+J_l-1)>=1, cutoff N=n0+J_l-1 and d=ceil((N+1)/2). Choose n0 arbitrarily large. Then N/d<=2 and s<=J_l |supp F intersect [0,N]|. With J_l held fixed during the choice, global zero upper density allows 2J_l(s-1)/d <=eps_l³/(2J_l). This uses global upper density, not merely a subsequence of sparse cutoffs.

Here are the radius details, including why the choice of gap can be simultaneous with this support estimate. Use C_R=diag(R^i) times the unscaled shift columns, with prefix Gram B_R and tail E_R. The prefix has full rank by the triangular minor on rows n0,...,n0+J_l-1. Tail Gram is positive definite: a nonzero polynomial times F cannot be polynomial, since an entire rational function is polynomial (divide polynomials and remove all poles). The largest generalized odds lambda(R)=max_u u*E_R u/(u*B_R u) is continuous positive. Radial row scaling implies lambda(R')>=(R'/R)^(2g) lambda(R) for R'>R. Thus lambda has unique crossing at 1; the limits zero and infinity follow from the same inequality. At fixed physical radius l+1, E tends to zero and B tends to the full positive Gram as cutoff increases, so choose n0 sufficiently large that lambda(l+1)<1. Therefore the crossing R_l>l+1. Global sparsity ensures arbitrarily large consecutive support gaps beyond any finite cutoff (bounded gaps would give positive lower density). Require g large enough that h=1/sqrt(g) tends to zero and J_l exp(-2 sqrt(g)) <=eps_l³/(2J_l). Set r_l=R_l exp(-h). Inward row scaling gives B_r>=exp(-2hN) B_R, E_r<=exp(-2h(N+g)) E_R. Hence eta_r<=tr(B_r^(-1)E_r)<=J_l exp(-2 sqrt(g)). These are the same actual-crossing hypotheses and construction as #114, rederived here.

Thus r_l->infinity, h->0, and (6) is <=eps_l³/J_l. Markov's deterministic counting inequality gives tau_p<=eps_l²/J_l for all but at most eps_l d moduli in the comparable interval. For every good modulus simultaneously,

    TV <= eps_l/sqrt(J_l),
    |log E prod_l W_0(z_l^p)-J_l log integral W_0|
         <= (L/m_W)(2 eps_l+eps_l²/J_l).                      (7)

In the product expression l labels the J_l angular coordinates, not the stage; all variables are on the same chosen circle. This proves cofinal joint-law recovery and uniform log-product recovery for bounded tilt classes on most comparable moduli, for the preassigned shift counts. It holds for arbitrary entire F with global sparsity, and (4)-(5) add logarithmic constraints when finite fibers are assumed. It does NOT assert that these radii have small A_J, or that J_l can be chosen after the radius. Nor does sparsity automatically supply a large logarithmic residue coefficient at one of the good moduli.

## 6. Adversarial tests and precise obstructions

(a) Concentrated zero-free entire model F(w)=exp(A w^p), J<p. The Haar determinant law from the monomial subspace rows 0,...,J-1 pushes forward exactly to Haar^J by the orthogonality argument of section 2. Weighting it by prod exp(2A cos(p theta_l)) shows that the actual pushed law is exactly the J-fold product of the nonuniform density exp(2A cos theta)/I(A), A>0. There is no assertion of independent angles before pushforward. With cutoff N=J-1 all prefix rows are residue-injective, but eta=J(1-1/I(A)), since shifted columns have disjoint residues and squared norm I(A). For A->infinity, the one-coordinate tilted law concentrates at theta=0: outside a fixed arc |theta|<a the numerator is at most exp(2A cos a), whereas the normalizing integral over |theta|<a/2 is at least (a/(2 pi))exp(2A cos(a/2)). Its TV from Haar tends to one by first taking A large and then a small. The squared Taylor weights A^(2k)/(k!)² concentrate at k/A->1 by successive ratios and geometric tail comparison. Thus arbitrarily long exact blank windows and concentrated Taylor energy do not give joint angular recovery without the actual tail trace. Each model has upper density 1/p, not zero.

(b) Small tail trace alone cannot replace collision control. Fix p>=2 and 0<a<1, J=1. Consider genuine zero-free entire F_M(w)=exp(sum_(k=1)^M (-1)^(k+1) a^k w^(kp)/k). For fixed p,a and M increasing, it converges uniformly on the circle to 1+a w^p by the absolutely convergent logarithm. With cut N=p, the actual first two coefficients are 1,a at degrees 0,p and there are no others through p. Parseval gives eta->0. Yet their collided rows fill the prefix, and the p-fold pushed angular density tends in L¹ to |1+a z|²/(1+a²), which differs from Haar (its first Fourier moment equals a/(1+a²)). This is not a counterexample to (6), which allows exceptional individual moduli. Taking p arbitrarily large yields long blank windows. Each fixed M has a polynomial logarithm of degree Mp; the recurrence n a_n=sum_(k=1)^(Mp) k h_k a_(n-k) implies that Mp consecutive zeros would force all future coefficients to vanish. Since a nonconstant zero-free entire function cannot be a polynomial, there are no such terminal blank blocks, so upper density is positive. No Fabry counterexample.

(c) The single-function locked-horizon constructions of #105 and #108 have upper density one. At any of their near-crossing circles satisfying the actual eta and s/d estimates, (7) applies just as it does to a hypothetical globally sparse function. This does not repair their dense intervals or prove that (5) dominates their prediction deficits. Any future contradiction must exploit global sparsity together with genuinely incompatible logarithmic budgets, not just the existence of very sparse local windows.

## 7. Verification and residual

Exact finite arithmetic replay tests cyclic averaging of squared determinants by enumerating finite ordered row tuples, the collision incidence bound, normalized omitted-row trace and retained Gram determinant inequality, product-moment determinant identity for rational positive trigonometric multipliers, and the periodic residue and collision obstructions. These are finite rational checks, not certification of the written analytic determinant envelope or of the infinite function argument. Local command -v lean and command -v lake returned no executable. No Lean declarations changed; no new transitive axiom audit or independent kernel replay claimed. Dedicated exact-head finite arithmetic CI follows the pinned checkout of #114.

Residual: under the finite-fiber and global-zero-upper-density hypotheses, find a bounded tilt at good comparable moduli and cofinal crossing radii forcing a nonlinear lower bound (4) that exceeds a sufficient prediction budget, or derive a globally summable contradiction from the recovered joint laws. No proof of that extraction is given. The advance is simultaneous full-law cyclic recovery and a nonlinear log determinant pressure with a non-exponential-in-J error, not the unconditional solution. No outside research, GRH assumption, external submission, third-party contact, merge or priority claim.
