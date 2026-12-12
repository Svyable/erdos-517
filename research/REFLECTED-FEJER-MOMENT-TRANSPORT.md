# Reflected Fejér moment transport for Erdős #517

First-principles research note. No external research; no claim of novelty, Lean certification, or unrestricted resolution. The aim is a quantitative transport inequality on the actual reciprocal roots of Taylor sections, not a further restricted statement of the conjecture.

## 1. Finite spectral inequality

Let b_1,...,b_d be nonzero complex numbers, d>=1, B=max_i |b_i|, and pick i_* attaining B. Rotate the normalized b_i/B by the inverse phase of b_(i_*), obtaining x_i with |x_i|<=1 and x_(i_*)=1. Write t_i=|x_i|, p_m=sum_i b_i^m, and s_m=sum_i x_i^m, so |s_m|=|p_m|/B^m. For positive integers q,L define

    w_k=1-k/(L+1), k=1,...,L,
    E(q)=sum_(i!=i_*) 2 t_i^q/(1+t_i^q).

The exact inequality is

    2 sum_(k=1)^L w_k Re(s_(kq)) >= L-E(q),                  (1)
    sum_(k=1)^L w_k |p_(kq)|^2/B^(2kq) >= (L-E(q))_+^2/(2L). (2)

Proof from elementary finite Fourier sums. On the unit circle the Fejér polynomial

    K_L(e^(it)) = 1+2 sum_(k=1)^L w_k cos(kt)
                = |sum_(j=0)^L e^(ijt)|^2/(L+1)

is nonnegative, has circular mean 1, and equals L+1 at 1. Its harmonic extension to the closed disk is K_L(z)=1+2 Re sum w_k z^k. At radius t<1 this equals convolution of the boundary polynomial with the Poisson kernel, whose Fourier series follows from the two geometric series and whose minimum is (1-t)/(1+t). Integrating the nonnegative boundary polynomial of mean one yields K_L(z)>=(1-|z|)/(1+|z|). At the boundary the same lower bound zero holds directly. Evaluate K_L(x_i^q) and sum over i. The distinguished term contributes L+1 and every other term at least 1-2t_i^q/(1+t_i^q). Subtract d to obtain (1). Since sum w_k=L/2, Cauchy–Schwarz yields (2) when L-E(q)>0, and nonnegativity covers the remaining case.

## 2. Transport over moduli without independence

Fix Q,L>=1 and let nu(m)=# {(q,k): Q<=q<=2Q, 1<=k<=L, kq=m}, an explicitly computable divisor multiplicity. E(q) is nonincreasing in q, since each t_i belongs to [0,1]. Sum (2) over the Q+1 integer moduli, then group by m and use w_k<=1:

    sum_(m=Q)^(2QL) nu(m) |p_m|^2/B^(2m)
      >= (1/(2L)) sum_(q=Q)^(2Q) (L-E(q))_+^2
      >= (Q+1)/(2L) (L-E(Q))_+^2.                         (3)

This is a deterministic second moment, with collisions counted exactly rather than assumed independent. All constraints concern a single spectrum.

A useful angular/radial edge consequence: if |p_(kq)|/B^(kq)<=epsilon<1 for k=1,...,L then (1) gives E(q)>=L(1-epsilon). For any 0<eta<1, a root with t_i<=eta^(1/q) contributes at most 2eta, and every other root contributes at most one. Hence

    # {i!=i_* : t_i>eta^(1/q)} >= L(1-epsilon)-2eta(d-1).   (4)

In particular if epsilon<=1/4 and L<=d, eta=L/(8d) gives at least L/2 additional roots in the multiplicative annulus of reciprocal radii [B exp(-log(8d/L)/q), B]. In the original root variable, this is the annulus of moduli [1/B, exp(log(8d/L)/q)/B]. If q is large and L comparable to d/q, its logarithmic thickness is O(log(q)/q). If L>d-1, the universal E(q)<=d-1 already enforces nontrivial moment survival, regardless of root locations.

## 3. Coupling to the unrestricted finite-fiber hypothesis

Suppose f is transcendental entire with density-zero positive support and a finite fiber at w. Divide f-w by its initial nonzero monomial, including its coefficient, to obtain F with F(0)=1. This shifts support by a fixed integer and removes only zeros at the origin. Factor F=P exp G with P(0)=1, G(0)=0, P a polynomial of degree D whose roots are exactly the nonzero zeros of F counted with multiplicity. Such a factorization follows by factoring the finitely many zeros and integrating the logarithmic derivative of the remaining zero-free entire function.

For an integer N with Taylor section T_N of degree >D let J=J(N) be the least supported exponent >N. T_N matches F through degree J-1. For all large N choose small fixed disjoint disks about the distinct roots of P, not containing 0, with boundaries avoiding zeros. Uniform convergence and Rouche give precisely D roots of T_N inside these disks, counted with multiplicity. All remaining roots escape every fixed disk: apply Rouche on each fixed large circle that avoids the roots of F. Let alpha_1,...,alpha_D be the actual roots repeated according to multiplicity, tilde alpha_(j,N) the near roots of T_N (no canonical pairing required), and b_i the reciprocals of all remaining roots of T_N. Thus d=deg T_N-D and B=max |b_i| tends to zero.

Set G=sum g_m z^m. Formal log coefficients at 0 give, for every 1<=m<J,

    p_(m,N) = -m g_m + Delta_(m,N),
    Delta_(m,N) = sum_j alpha_j^(-m) - sum_j tilde alpha_(j,N)^(-m).   (5)

Indeed log T_N and log F have the same coefficients below J, by the formal log power series; the log of each normalized linear root factor has coefficient -alpha^(-m)/m. In the zero-free case D=0, Delta is identically zero.

For D>0, let Gamma be the union of the fixed boundaries of the disks and A=max(1, sup_(z in Gamma) |z|^(-1)). The residue theorem, integrating z^(-m)(F'/F-T_N'/T_N) over Gamma and dividing by 2 pi i, gives exactly Delta. There is a finite constant C such that

    |Delta_(m,N)| <= C A^m delta_N,
    delta_N = sup_(z in Gamma) |F'/F-T_N'/T_N|.              (6)

The fixed contours stay away from 0 and F is nonvanishing on them. For each fixed h>0, delta_N=O_h(exp(-h J)): apply Cauchy coefficient bounds to F on a fixed disk larger than the contours by a factor exp(2h+2), sum the tails for F and F' beginning at J, and use the uniform positive lower bounds of |F| and |T_N| on the contours. Constants depend on h and F, not on m,N. Do not choose h depending on N without controlling these constants.

In the earlier repository's Mahler root-escape inequality, choose any fixed supported a>D. Writing S(N)=sum_(0<n<=N,a_n!=0) 1/n, there is C_a>0 such that

    1/B <= C_a exp(a S(N)/(a-D))

for all large N, since the smallest escaping root has the (D+1)-st smallest modulus. That existing result is useful but is not needed for (1)-(6).

Combining (3),(5),(6) yields the following necessary finite-window inequality for EVERY hypothetical finite-fiber candidate, whenever 2QL<J:

    sum_(m=Q)^(2QL) nu(m) B^(-2m)
                   (m|g_m|+C A^m delta_N)^2
       >= (Q+1)/(2L) (L-E(Q))_+^2.                         (7)

For D=0 omit the contour error entirely. If for a sequence of such windows all normalized moments are <=1/4, (4) forces a substantial number of escaping roots into the thin relative annulus. The coefficient identity (5) and the contour bound (6) are independent of root separation; repeated roots contribute their actual multiplicities. No finite-order or support regularity assumption beyond the original problem is used.

## 4. What would close the full problem; precise remaining obstruction

The goal is to force a contradiction between the Fabry assumption, the cofinal windows 2QL<J, and (7), rather than to assume any candidate's edge mass is small. There are two coupled quantities to control:

* the normalized moment energy of the entire logarithm (and, if D>0, the contour error) on an adaptive window;
* the effective edge mass of the same Taylor section, at the same scale Q.

Entirety of G only says |g_m|^(1/m)->0. It does NOT imply this decay outruns B_N, which also tends to zero. Nor does density-zero support of F alone establish small E(Q). Both must be addressed before claiming closure. For instance if E(Q) is near d and L<=d, (7) may be vacuous even when the normalized moments are tiny. The sparse polynomial 1-(z/R)^d has d equal-modulus roots and its reflected power sums vanish at every positive index below d, demonstrating that neither phase positivity nor a finite support count alone eliminates the concentration branch. Multiplying it by a fixed polynomial with roots on a smaller disk preserves arbitrary fixed low jets when d is large. This is a finite polynomial obstruction, not an entire counterexample.

The direct next target is a quantitative multiscale restriction on how long thin escaping annuli can persist for nested Taylor sections of a single Fabry entire function, while their low power moments are exactly transported by (5). A proof cannot simply identify spectra at different cutoffs or assume independent phases. The nested-coefficient equalities and support-density bound must be used together.

## 5. Verification

The companion exact rational script checks (1)-(3) for 160 seeded finite spectra with rational radii and rational unit complex phases, including repeated roots and the distinguished maximal root. It was run successfully with Python's Fraction arithmetic. These tests check the finite inequalities only; they do not certify the analytic step, and no Lean build was run. The written proof establishes the estimates without reliance on the tests. No unrestricted resolution is claimed.
