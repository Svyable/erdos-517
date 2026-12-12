# Sparse nonzero repair: filtered product perturbation and an exact wall

Status: written necessary inequality and exact finite-jet falsifiers, not a resolution of unrestricted Erdős 517. No external mathematical dependency or literature search.

## Pin and backward ledger

Read canonical Svyable/formal-conjectures AGENTS.md on main, blob 0e9ed03d43828254182649b4f99e02c3832305dd. Exact unrestricted statement there, FormalConjectures/ErdosProblems/517.lean blob 41f277cb76d31a525d257cbb79e27149207ec11a: strict increasing n with n_k/k -> infinity, all a_k nonzero, HasSum at every z, every complex fiber infinite. Own main 5cf834053745f20239324e5d5ca9f10b33d66ce3; Challenge.lean blob a8f5f31c4ca8ac8cf3e0569374ecec127e31af83 is the restricted variant, not the unrestricted apex.

Backward skeleton: finite fiber -> subtract value and remove initial monomial, normalize constant to 1 -> F=P exp G (factor finitely many zeros, integrate logarithmic derivative of zero-free quotient) -> rule out zero upper Taylor-support density for transcendental F. Shifting degrees or changing finitely many terms preserves zero density. Existing first-principles section identities and PR44's exact blank-window filter constrain G but not sparse nonzero repairs. The needed quantitative transport must tolerate such repairs. Read main BOREL-RESIDUE-RIGIDITY, RECIPROCAL-REFLECTION-DEFECT, DYADIC-ANNULUS-WALL, ADJACENT-GAP-DENSITY, coefficient-tail-obstruction and open PR descriptions, especially #38, #41–44. Read #44 proof at e65e7ea377cbd216a08a99cebb1d1c910afa7ed1. The qualitative residue classification is not assumed as a theorem in this proof; neither GRH nor any conjectural transport premise is used. Target this cycle: extend the filtered witness to a quantitative tail-energy dichotomy, then falsify a support-count-only replacement for blankness.

## Theorem: projected cyclic-product repair price

Let F=P exp G be normalized with P(0)=1, G(0)=0, D=deg P, and G=sum g_m z^m. T is an exact Taylor section of degree n>=max(1,D). Choose any root of T of modulus r>0 with r>=2 max_{P(alpha)=0}|alpha| (empty maximum 0). Fix integer q>=2. Let U be the Taylor section of F through q*n (possibly lower actual degree) and R=U-T. Write s=r^q, omega=exp(2 pi i/q). Define

    A=max_{theta} (q^(-1) sum_l |T(r e^(i theta) omega^l)|^2)^(1/2),
    B=max_{theta} (q^(-1) sum_l |R(r e^(i theta) omega^l)|^2)^(1/2),
    mP=prod_{P(alpha)=0} ((r/|alpha|)^q-1),
    bP=prod_{P(alpha)=0} ((r/|alpha|)^q+1)/((r/|alpha|)^q-1),
    C=1+2*bP <= 1+2*3^D,
    ell=ceil((n+1)/q), L=n-ell+1 >=1.

Products include multiplicity; A>0. Then either there is 1<=j<=n such that

    |q*j*g_(q*j)| r^(q*j) > C^(-j),                         (1)

or the sparse repair has the necessary energy price

    (1+log L) ((A+B)^q-A^q) > mP/2.                        (2)

In particular, if (1) fails,

    B > A * ((1 + mP/(2*(1+log L)*A^q))^(1/q)-1).           (3)

For q=1 the original blank-window argument applies automatically, since U=T. For the finite-fiber program, a root r satisfying the assumption exists at every sufficiently large section: uniform convergence on a fixed circle containing P gives exactly D bounded roots by Rouche, and all remaining roots leave each fixed disk. The proof itself uses only a single root on the selected circle, not an approximate matching of bounded roots.

### Proof

For V polynomial define its cyclic product N_q(V)(x)=prod_l V(omega^l z), x=z^q. Rotation invariance implies it is a polynomial in x. The factor identity prod_l (1-c omega^l z)=1-c^q z^q follows by its roots and constant coefficient. Thus T_q=N_q(T) has degree n and a root x0 on |x|=s. P_q=N_q(P) has degree D, and on |x|=s we have |P_q|>=mP, while its coefficient absolute sum with weights s^i divided by |P_q| is at most bP, by the factor identity and triangle inequality.

Exact jets multiply modulo z^(qn+1). Since sum_l G(omega^l z)=q sum_{j>=1}g_(q*j)x^j by the finite geometric sum, W=[N_q(U)]_{<=n} is exactly the degree-n truncation of P_q exp(q sum_j g_(q*j)x^j). Assume all the coefficients in (1) are at most C^(-j). Write t=1/C. For the exponential coefficients e_j the derivative recurrence j e_j=sum_{h=1}^j h [x^h](q sum g_(q*j)x^j) e_(j-h), e_0=1, gives |e_j|s^j<=t^j by induction. Hence

    |W-P_q| / |P_q| <= bP * sum_{j=1}^n t^j < bP*t/(1-t)=1/2.

The hypothesis D<=n ensures that all P_q coefficients are included. In the application n>D eventually. Evaluating at x0, where T_q vanishes, gives |W(x0)-T_q(x0)|>mP/2.

We now bound the product defect without independence. At fixed z on |z|=r, set v_l=T(omega^l z), w_l=R(omega^l z). For real t in [0,1], u_l=v_l+t w_l has RMS at most A+tB by the Euclidean triangle inequality. Differentiating prod_l u_l and using Cauchy-Schwarz bounds the derivative by

    (sum |w_l|^2)^(1/2) * (sum_l prod_{j!=l}|u_j|^2)^(1/2)
    <= q B (A+t B)^(q-1).

For completeness, for nonnegative x_j with mean M the sum of the products omitting one entry is at most q M^(q-1). At fixed sum, choose a maximizer on the compact simplex minimizing sum x_j^2. For q=2 the objective is constant. For q>=3, holding the other entries and the sum of two entries fixed, the elementary symmetric objective is affine in their product with nonnegative coefficient (the elementary symmetric sum of degree q-3 of the others). Replacing the pair by its mean cannot decrease it and strictly decreases sum of squares for unequal entries. Hence all entries coincide at the chosen maximizer, proving the bound, including zeros. Integrating the derivative yields

    ||N_q(U)-T_q||_infty on |x|=s <= (A+B)^q-A^q.

Every term in the difference has at least one R factor, hence original degree >=n+1; only multiples of q survive. Thus W-T_q is the Fourier projection of this difference onto frequencies ell through n. On the circle its sup norm is at most the L1 norm of the corresponding Dirichlet kernel times the full sup norm. Directly, the absolute kernel is |sin(L theta/2)/sin(theta/2)|<=min(L, pi/|theta|) on -pi<=theta<=pi, by the geometric sum and concavity of sine. Integrating and splitting at pi/L gives normalized L1 <=1+log L, also for L=1. This proves (2), and (3) follows by taking positive q-th roots.

### Sparse-support interface

Let R=sum_{n<m<=qn} a_m z^m and E_R=sum |a_m|^2 r^(2m). Let mu be the largest number of nonzero R coefficients in any one residue modulo q (0 for R=0). Exact character orthogonality gives the sampled mean square as sum over residues of |sum_{m in residue} a_m r^m exp(i m theta)|^2. By Cauchy-Schwarz, B^2<=mu E_R. Thus (3) gives a directly testable lower bound on actual repair energy E_R, with the exact residue multiplicity instead of all q*n coefficients. The A term is the actual section sampling RMS; it can be bounded by the uniform quadratic transport from #41 if separately established. This proof does not need that unmerged branch, nor does it assert that the resulting energy lower bound is large enough to force support density. It may be exponentially weak when A^q is large.

## Exact obstruction: a single repair kills every filtered witness

For any n>=1, q>=2 with gcd(n,q)=1, take T=1-z^n, P=1, r=1, and U=1-z^n+z^(qn)/q. Let G be the Taylor polynomial of log U through q*n, and F=exp G. Formal exponentiation gives F=U modulo z^(qn+1) (or use the convergent local analytic logarithm). Thus F is zero-free entire, its exact degree-n section is T, and precisely ONE supported repair coefficient occurs in (n,qn], with circle norm B=1/q. But log U agrees with -sum_{h>=1} z^(nh)/h up to degree q*n-1 and its degree-q*n coefficient is zero by cancellation. Since gcd(q,n)=1, the only positive common multiple of q and n through q*n is q*n itself. All g_(q*j)=0 for 1<=j<=n. This kills the unmodified PR44 witness even with one sparse nonzero repair. In particular n=1 fixes the first nonzero logarithmic coefficient at -1, the section and the root radius, and the weighted repair tends to zero as q grows. A uniform positive repair threshold independent of q is false. Perturbing the repair from 1/q to 3/(2q) gives q*n*g_(qn)=n/2 exactly. These are different entire functions, not a fixed Fabry counterexample.

## Simultaneous modulus wall with small support at every cutoff

For n=Q a power of 2 >=2, take G=-sum_{j=1}^{Q-1}z^(nj)/j. Then F=exp G has exact section T=1-z^n and no supported term between n and Q*n. All its terms lie in nZ, so the support count through X is at most 1+floor(X/n). For EVERY odd q in [Q,2Q), all q-lattice logarithmic moments vanish: a positive degree of G is n*j with j<Q, and divisibility by q would force q|j. Thus half the moduli simultaneously evade (1), even with arbitrarily small uniform upper density bound across this family of entire functions. These F are not Fabry: for polynomial G of positive degree d, the coefficient recurrence m a_m=sum_{j=1}^d j g_j a_(m-j) precludes d consecutive zero coefficients followed by a nonzero coefficient. F is not a polynomial (nonconstant zero-free polynomial is impossible); hence its lower support density is at least 1/d. The family's symmetry and first nonzero degree vary with n. It does NOT falsify a bound depending on the fixed low nonzero coefficients of one entire F, nor a cofinal fixed-function transport statement.

## Verification and next flip

Exact rational checker independently computes cyclic products as determinants of multiplication by U in the algebra z^q=x (diagonalize at nonzero x over the q distinct roots, extend polynomial identity to x=0), and compares with the logarithmic recurrence. Tests exact onset, projection inequality at x=+/-1 with rational upper RMS and 1+H_(L-1) in place of 1+log L, root evaluation, the single-repair cancellation, its perturbation and simultaneous controls. Both normal and optimized Python passed: 834 determinant/projection fixtures (5 small-moment cases), 102 single-repair walls, 15 simultaneous modulus controls. Finite checks do not certify the analytic inequalities. Local Lean/Lake absent; any finite Lean candidates and CI are separate, no kernel claim.

Residual: force a density rebound for ONE fixed P exp G at infinitely many synchronized scales using the actual lower bound on repair energy, the fixed low jet, and nested reciprocal-root constraints; cannot count witnesses as distinct support points or assume small repair merely from zero density. The single-repair wall rules out the latter even in a fixed normalized initial section across a family. The simultaneous wall rules out a universal density threshold independent of low jet. No full solution, historical novelty, registry submission, or third-party contact.
