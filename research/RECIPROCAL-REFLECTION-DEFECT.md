# Reciprocal reflection and a nested thin-annulus obstruction

First-principles attack on the concentration branch of PR #13. No external research. Written mathematics, not a Lean certificate or resolution.

## 1. Exact reciprocal reflection at a top gap

Normalize F(0)=1 by removing its initial monomial and scalar. Let T_n be a Taylor section of exact degree n, with nonzero leading coefficient, and suppose its coefficients at n-1,...,n-h vanish. Write its nonzero roots alpha_i, reciprocal roots b_i=1/alpha_i, with multiplicities. The reversed polynomial, normalized at zero, has its first h positive coefficients zero. Taking its formal logarithm gives

    sum_i b_i^(-j) = 0  (1<=j<=h).

If F has D zeros, remove the D near roots of T_n as in PR #13, and denote the escaping reciprocals by b_i, i=1,...,d=n-D. Their inverse moments are therefore minus the inverse moments of the near reciprocals. For each fixed j this is O_j(1), since the near original roots converge as a multiset to the zeros of F. Their direct moments converge to -j g_j, where F=P exp G, by the exact logarithmic coefficient identity in PR #13.

For any C>0 write b_i=C exp(u_i+i theta_i), with real u_i. The exact reflected defect identity is

    sum_i b_i^j - C^(2j) conjugate(sum_i b_i^(-j))
       = 2 C^j sum_i sinh(j u_i) exp(i j theta_i).

Consequently its absolute value is at most

    2 C^j sqrt(d sum_i sinh(j u_i)^2).

In particular choose C as the geometric midpoint of the minimum and maximum escaping reciprocal moduli, and W as their logarithmic ratio. Then the defect is at most 2d C^j sinh(j W/2). Along a cofinal sequence of sections with preceding gaps h->infinity, C->0 under the finite-zero hypothesis. For every fixed j with g_j nonzero we obtain

    liminf 2d C^j sinh(j W/2) >= j |g_j|.

Such a sequence of sections exists for density-zero infinite support: bounded preceding gaps eventually would imply positive lower density. This is an exact radial variance obstruction, not a probabilistic argument. It controls the whole escaping spectrum, not just the edge subset in PR #13. It does not force a contradiction: d C^j can diverge, and the following construction shows why thin annuli alone are insufficient.

## 2. Strong obstruction: nested zero-free entire sections can have arbitrarily thin escaping annuli

**Theorem.** Given any positive sequences epsilon_j->0 (take epsilon_j<1/4) and eta_j->0, there exists a transcendental zero-free entire F with F(0)=1, strictly increasing supported degrees n_j, and radii R_j->infinity such that:

* every root of T_(n_j) lies in R_j(1-epsilon_j)<|z|<R_j(1+epsilon_j);
* the support count through n_j is at most eta_j n_j;
* the gap immediately preceding n_j tends to infinity.

This strengthens the finite polynomial obstruction in PR #13 to a single entire function with exact nested Taylor sections. It does not give zero density at all cutoffs.

**Proof.** Construct polynomials G_j with G_j(0)=0, starting G_0=0, and put H_j=exp G_j. At step j choose R_j>max(4j,2R_(j-1)), with R_0=1. Write r=R_j(1-epsilon_j), s=R_j(1+epsilon_j). Choose M>n_(j-1) sufficiently large that the degree-M Taylor section A of H_(j-1) satisfies

    sup_(|z|<=r) |A-H_(j-1)| / |H_(j-1)| < delta,

where delta>0 is chosen below. This is possible by uniform convergence and the positive minimum of the zero-free H_(j-1) on the closed disk. Choose n>M arbitrarily large so that

    (r/R_j)^n / min_(|z|<=r)|H_(j-1)| < delta,
    (s/R_j)^n > max_(|z|=s)|A|,
    (M+2)/n <= eta_j,  n-M >= j.

All hold eventually since r/R_j<1<s/R_j. Define T=A+(z/R_j)^n. On the inner disk |T/H_(j-1)-1|<2delta. For delta<1/4 this ensures T has no zeros there and gives an analytic logarithm

    L=G_(j-1)+log(1+(T/H_(j-1)-1))

on the disk, using the convergent log series. On the outer circle the monomial dominates A, so Rouche gives n roots inside s. Hence every root is in the stated annulus. The section has at most M+2 supported coefficients, and its preceding gap is at least n-M.

Define G_j as the degree-n Taylor section of L. The formal identity exp G_j=T modulo z^(n+1) holds because L-log T is zero as a germ and G_j agrees with L through n. In particular G_j agrees with G_(j-1) through n_(j-1), since A agrees with H_(j-1) through M. The logarithm correction has sup norm <=4delta on the inner disk by the log series. Since G_(j-1) is a polynomial of degree <=n_(j-1), Cauchy bounds on the correction coefficients give

    sup_(|z|<=j) |G_j-G_(j-1)| <= 4delta/(1-j/r) <= 8delta.

Choose delta<=2^(-j-4) before choosing M,n. Then G_j converges uniformly on every compact disk to an entire G, by summability of the successive differences on each fixed disk. All earlier jets remain exact. Thus F=exp G is zero-free and its degree-n_j Taylor section is exactly the constructed T at stage j. The nonzero coefficients R_j^(-n_j) at infinitely many distinct n_j make F transcendental. This proves all assertions.

## 3. Implication for the unrestricted attack

The concentration branch cannot be eliminated merely by nestedness, cofinal sparsity, arbitrarily long preceding gaps, or even the requirement that *every* escaping root lie in an arbitrarily thin annulus at those cutoffs. The theorem realizes all four properties simultaneously in a single zero-free entire function. The construction does not control support density between n_j: the Taylor prefixes A can be dense. It therefore neither refutes #517 nor excludes an argument that exploits the full limit of support density, as opposed to a cofinal liminf.

The next target must use intermediate sections inside the dense repair blocks, or show that repairing the logarithm after a thin-annulus section necessarily forces a positive proportion of supported coefficients somewhere. A precise question is whether there is an absolute c>0 (or a function-dependent positive c) such that any zero-free entire extension of such a section, with the annulus escaping along a sequence, must have some intermediate cutoff with support count >=c times that cutoff. No such lower bound is proved here. The reflected defect inequality is valid independently of this construction but does not supply that bound.

Verification: explicit Cauchy estimates, formal logarithm, and Rouche prove the construction; no numerical or Lean verification was performed. No historical priority or full resolution is asserted.
