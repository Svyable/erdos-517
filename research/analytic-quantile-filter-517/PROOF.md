# Analytic quantile filters: logarithmic-slack prediction recovery

**WRITTEN supporting theorem; unrestricted Erdős 517 remains open.**

## 1. Scan, specification and gaps

Canonical Svyable/formal-conjectures AGENTS.md on main read at blob 0e9ed03d43828254182649b4f99e02c3832305dd; exact FC 517 source blob 41f277cb76d31a525d257cbb79e27149207ec11a. Scanned own PR inventory through #111, including quadrature, root moments and radial recovery. Read full #110 at 828903ea5374945a38778c72a7358014d1ca1ad6 and #111 at 712fc463b57b71c81a06f66b4c74894e9ac85551. Both #111 exact-head workflows passed (49350735020 and 49350734624); these do not certify the analytic proof. No external search or GRH premise.

Apex: strictly increasing natural n_k with n_k/k -> infinity, all a_k nonzero, and HasSum (a_k z^(n_k)) (f z) for every complex z imply that every complex fiber is infinite. Existing written equivalent target: exclude nonpolynomial F=P exp G with P a nonzero polynomial, G entire and actual Taylor support of zero upper density. Subtract a finite-fiber value, remove the finitely many zeros with multiplicity, and integrate the entire logarithmic derivative of the remaining zero-free quotient. Normal convergence follows by comparison at larger radius; conversely enumerate the actual support. No new kernel certification of this reduction.

Backwards gaps: (A) global sparsity forces a finite-fiber contradiction; (B) simultaneous small prediction deficit and actual tail loss at radii retaining logarithmic growth beyond gap capacity; (C) frequency-sensitive sufficient prediction length on a very small outward radial interval. #111 gives a positive barycentric construction with slack proportional to the inverse fourth power of the outward logarithmic step at fixed tolerance. Select (C): replace second-order quantization by analytic inverse mass coordinates and exact cyclic Fourier filtering. Goal: replace this polynomial slack by inverse step times a logarithm, allowing the outward circle to lie much closer to the actual sparse-gap radius. No claim that (B) follows automatically.

## 2. Analytic positive mass coordinate

Let H(w)=sum_(n>=1) h_n w^n be analytic past the closed disk of radius exp(2a+b), a,b>0. Set D=w d/dw, R0=exp(a+b), Rout=exp(2a+b), x=1/R0 and

    K=-2 min_(|w|=Rout) Re D H(w) >=0.

The harmonic minimum principle gives 2 Re D H(w)>=-K throughout that disk. This follows directly from the mean-value property: a nonconstant real harmonic function cannot attain a strict interior minimum. For each integer j>K let d_j=j-K and put

    c_n=n h_n R0^n,
    rho_j(z)=j+sum_(n>=1)(c_n exp(i n z)+conj(c_n) exp(-i n z)).

The series converges normally in a neighborhood of the strip |Im z|<=a by analyticity past Rout. For real theta, rho_j(theta) is real, positive and has angular mean j. On the complex strip, write z=theta+i y. Then

    Re rho_j(z)
      = j+Re D H(R0 exp(-y) exp(i theta))
          +Re D H(R0 exp(y) exp(i theta))
      >= d_j.

This uses reflected frequencies symmetrically, not a bound on the derivative of rho_j or any probabilistic independence.

Define the holomorphic mass coordinate

    U_j(z)= integral_0^z rho_j(zeta)/j d zeta.

The strip is simply connected and convex, so the primitive exists (alternatively integrate the normally convergent exponential series term by term). U_j is real and strictly increasing on the real axis and U_j(z+2 pi)=U_j(z)+2 pi. For distinct z1,z2 in the strip, integrating on the straight segment gives

    Re ((U_j(z2)-U_j(z1))/(z2-z1)) >= d_j/j.

In particular U_j is injective there and its derivative never vanishes.

Claim: its inverse Theta_j exists on the entire strip |Im u|<a d_j/j, is holomorphic, satisfies Theta_j(u+2 pi)=Theta_j(u)+2 pi and |Im Theta_j(u)|<a. To see this, take u0=Re u and the unique real theta0 with U_j(theta0)=u0 (periodicity and real monotonicity ensure existence). On the boundary of a disk centered at theta0 with radius a'<a and a' d_j/j>|Im u|, the segment bound gives |U_j(z)-u0|>=a' d_j/j. The perturbation by u-u0 is strictly smaller. The zero count of U_j(z)-u is the same as that of U_j(z)-u0: along the straight homotopy in u there are no boundary zeros, so the integral of the logarithmic derivative, an integer winding number, is continuous and constant. There is exactly one simple zero by injectivity and the derivative bound. Thus every such u has an inverse, and the local inverse theorem patches by uniqueness. The period relation follows from injectivity. This is the required global inverse strip; the width depends only on the mass slack d_j and the available outward step.

## 3. Exact cyclic aliasing and exponential root-moment error

Choose j disk points

    beta_l=x exp(-i Theta_j(2 pi l/j)), l=0,...,j-1.

They are actual reciprocal predictor roots of modulus x<1. Let f_n(u)=exp(-i n Theta_j(u)). It is periodic and holomorphic in the inverse strip, bounded there by exp(n a). Write its Fourier coefficients fhat_n(k). Moving the contour up or down by any sigma<a d_j/j, with vertical sides canceling by periodicity, gives

    |fhat_n(k)| <= exp(n a) exp(-|k| sigma).

Let sigma increase to a d_j/j. The coefficient bound gives absolute convergence of the Fourier series on the real axis (equality to f_n follows from Fourier uniqueness, or its convergent Laurent series on the corresponding annulus).

Changing variables u=U_j(theta) on the real axis shows

    j fhat_n(0)= integral exp(-i n theta) rho_j(theta) d theta/(2 pi)=c_n.

Exact roots-of-unity orthogonality gives

    sum_(l=0)^(j-1) f_n(2 pi l/j)=j sum_(k in Z) fhat_n(k j).

Indeed the finite exponential sum is j at multiples of j and zero otherwise by the geometric sum formula. Therefore the whole infinite moment error satisfies simultaneously for n>=1

    |n h_n-sum_l beta_l^n|
        <= 2 j exp(-n b) exp(-a d_j)/(1-exp(-a d_j)).         (1)

No stochastic sampling, independence or quadrature approximation is hidden in this estimate. Aliasing is exact; the inverse analytic strip bounds the omitted Fourier multiples.

Take p_j(w)=prod_l(1-beta_l w). Its logarithm is analytic past the unit circle with constant zero. The coefficient of w^n in H+log p_j is the difference in (1) divided by n. Summing the absolutely convergent series on the circle yields

    ||H+log p_j||_inf <= L_j,
    L_j=2 j B exp(-a(j-K))/(1-exp(-a(j-K))),
    B=-log(1-exp(-b)).                                       (2)

As O=exp H, the predictor residual O p_j has constant one and e_j:=min_(deg p<=j,p(0)=1)||O p||_2² satisfies

    e_j-1 <= (exp(L_j)-1)².                                  (3)

This follows by Parseval and the exponential series bound, with the constant term orthogonal to every positive Taylor degree.

## 4. Summation and explicit logarithmic slack

For D_J the first J shift Gram determinant, D_(j+1)/D_j=e_j by the finite Schur-complement minimization of the first column against the remaining columns. Consequently all finite log(D_M/D_J) obey the estimates below without any analytic determinant identity. For A_J=Q-log D_J, Q=sum n|h_n|², use the existing written #103/#104 identity log D_M -> Q, proved at 60a907f3a503e4b42578faca12305bf0b4965825 section 2 via the reciprocal Hilbert-Schmidt graph and trace-class commutator. Its analyticity hypotheses hold; it is not kernel-certified. In particular A_J=sum_(j>=J) log e_j.

For J>K set d=J-K, t=exp(-a d), u=exp(-a). Equation (2) gives

    L_(J+k) <= 2 B t/(1-t) (J+k) u^k.

Since k exp(-a k)<=1/(e a) (differentiate the real function), put

    Lmax=2 B t/(1-t) (J+1/(e a)),
    S=J²/(1-u²)+2 J u²/(1-u²)²+u²(1+u²)/(1-u²)³.

The formula for S is the exact geometric series sum of (J+k)² u^(2k); differentiate the geometric series twice. By log(1+y)<=y and exp(L)-1<=L exp(L), (3) yields the explicit sharp summation bound

    A_J <= exp(2 Lmax) (2 B t/(1-t))² S.                     (4)

For a simpler sufficient cutoff independent of J on the right, assume a d>=log 2 and set C=4 B (K+2/(e a)). Since y exp(-a y/2)<=2/(e a) for y>=0,

    L_j <= C exp(-a(j-K)/2)       (j>=J).

Thus

    A_J <= exp(2 C exp(-a d/2)) C² exp(-a d)/(1-exp(-a)).     (5)

In particular, for any epsilon>0, sufficient for A_J<=epsilon is J>K and

    J-K >= (1/a) max(
       log 2,
       2 log^+ C,
       log^+( exp(2) C² / ((1-exp(-a)) epsilon) )
    ).                                                      (6)

Here log^+ means max(0,log). This is a uniform bound for every H analytic past Rout; the only H-dependent quantity is the minimum logarithmic derivative K on that circle. At fixed tolerance, a=b->0 and K bounded by a fixed power of 1/a, the extra slack is O(a^(-1) log(1/a)), rather than the O(a^(-4)) sufficient slack from #111 applied at the same Rout. This compares sufficient bounds, not true optimal deficits or a uniform numerical improvement for unrestricted K.

## 5. Actual finite fibers and precise global gap

For F=P exp G, degree m, roots alpha_i and rho=max |alpha_i| (zero when m=0), use the exterior outer logarithm from #106/#111 at physical radius r:

    h_n(r)=g_n r^n-conj(s_n)/(n r^n), s_n=sum_i alpha_i^n.

Assume r>rho exp(2a+b), so H is analytic past Rout. Its exponential has exactly the same boundary modulus as geometric-mean-normalized F, hence the same shift Gram and prediction minima. All bounds above apply to the actual-F prediction deficit without supposing division or reflection preserves support.

Writing R=r Rout, the reflected-root contribution to D H on Rout has magnitude at most m rho Rout/(r-rho Rout); the actual derivative zF'/F differs from zG' by m+sum alpha_i/(z-alpha_i). Therefore

    K <= 2m-2 min_(|z|=R) Re(zF'/F)
         +2m rho/(R-rho)+2m rho Rout/(r-rho Rout).

The low h_n come from the exact stabilized nested Taylor-section reciprocal-root power sums with the finite-root correction (#110 section 4). Control on Rout must be analytic, not inferred from a finite jet.

At the actual-tail extraction circles of #108, let n be the retained last supported Taylor degree, J the shift length, ell the actual normalized removed-row log determinant loss, and R_in<r exterior. #106/#108 give the necessary inequality

    A_J^F(r)+ell >= Q_F(r)-Q_F(R_in)-2 J(n-m) log(r/R_in)

when the actual gap is long enough for the retained shifted columns to contain precisely the prefix contributions (or use the more general actual matching capacity of #106). The new sufficient cutoff (6) can replace the inverse fourth-power slack in the old alignment test. To solve the problem one still has to prove global zero upper density supplies cofinal gaps and radii with small ell, a J satisfying (6), and right-hand log-growth excess exceeding the two errors. No such extraction proved here. The inequality does not license a fictitious small-gap or small-outward-growth hypothesis.

## 6. Adversarial tests

For fixed amplitude A>0 and high frequency p, H=A w^p has K=2 p A exp(p(2a+b)). Choose b=1/p and, for all sufficiently large p,

    a=(log log p-2 log log log p)/(2p)>0.

Then K=2 e A p log p/(log log p)²=o(p log p/log log p), B=O(log p), log C=O(log p), and 1/a=O(p/log log p). Formula (6) gives a uniform sufficient length of order p log p/log log p at any fixed epsilon>0. The elementary exact residue-splitting and factorial-tail lower bound in #111 already shows that this order is necessary (there the exact asymptotic constant is 1/2). Thus the new general construction captures the correct order in the high-frequency model without requiring residue symmetry. It does not claim the sharp constant, and it is not a new proof of #111's lower bound. The initial blank window has length p-1, and actual support density is 1/p, not zero.

For high amplitude t with fixed p, the same general bound at fixed a,b gives J<=2 p t exp(p(2a+b))+O_(a,b,epsilon)(log(t+1)) sufficient. Divide by t then let a,b decrease to zero; this recovers the upper side of #111's sharp fixed-shape threshold. Taylor energies at multiples pk have ratio t²/(k+1)² and concentrate relatively near k=t as t grows, by geometric comparison outside each fixed relative interval. This adversarial concentration is compatible with the analytic strip bound.

The fixed zero-free entire locked-horizon control of #105 has arbitrarily prescribed finite sparse horizons and upper density one. Our bound applies at every observation radius with any a,b>0 since H is entire; however its outward derivative K must be taken on the actual enlarged circle. No uniform K bound over its locked horizons is inferred. The prior #109/#110 exclusion of small recovery at incompatible cutoffs is not contradicted. Neither finite horizon sparsity nor small actual tail loss can stand in for the missing global alignment.

## 7. Verification boundary and next target

Finite exact arithmetic replay checks symmetric Laurent reflection and cyclic character filtering in a roots-of-unity group ring, the discrete geometric square-sum identity and rational geometric majorants used in (4). A floating-point inverse-quantile/moment replay on single-frequency and mixed-frequency real fixtures checks the construction numerically, with explicit tolerances, not as a proof. See check.js. Local lean/lake are unavailable (command -v returned no paths); no Lean declarations changed, no new transitive axiom audit or independent kernel certification. Dedicated exact-head CI follows the previous pinned checkout. No external search, GRH assumption, third-party contact, submission, merge or priority claim.

Residual: exploit the greatly reduced frequency slack in (6) with actual support-gap/energy crossing control and the actual log-growth excess. The main remaining analytic obstacle is to bound the minimum logarithmic derivative at a slightly outward circle in a way compatible with the same actual gap, not the old quadrature's polynomial loss. Unrestricted #517 remains open.
