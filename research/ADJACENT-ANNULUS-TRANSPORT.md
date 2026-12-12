# Sharp adjacent-annulus transport for Erdős 517

First-principles written proof; not a resolution or historical priority claim. Canonical formal-conjectures main AGENTS.md blob 6f3b9eab03dd442afa5014603b950a9f7841450e was read; repository-local AGENTS.md returned 404. Specification: Challenge.lean blob a8f5f31c4ca8ac8cf3e0569374ecec127e31af83 (HasFabryGaps, nonzero coefficients, entire sum), README blob 8e66fb5345132acf546ea1c15dc366a03d7995cb. Exact full target removes the finite-order premise from the stated finite_order theorem and keeps every other quantifier and the infinite-fiber conclusion. Equivalently rule out a normalized transcendental F=P exp G with density-zero Taylor support, P polynomial and G entire. Only repository work consulted.

## Backward skeleton and chosen gap

A finite fiber gives finitely many zeros after subtracting the value and removing the initial monomial and scalar; normalize F(0)=1. Taylor sections converge locally uniformly. Separate D near roots and escaping roots by Rouche as in PR #13. Its reflected Fejer energy can force edge concentration, while main's RECIPROCAL-REFLECTION-DEFECT.md (blob 485fcb025aad2e747b06954cb9c93c6b7ea4b2fa) constructs zero-free entire functions with cofinally sparse, arbitrarily thin nested annuli. Hence neither a single section nor cofinal thinness can suffice. The selected missing lemma is transport of the *whole* escaping annulus across consecutive support indices, with an explicit error for D near roots. This note supplies that lemma and a cumulative repair-width budget; the missing global step is to force a contradiction with density zero using all intermediate sections. PR #11's projector lane is independent.

## 1. Gap-filtered logarithmic product lemma

Let alpha_1,...,alpha_n be all original roots of a degree-n normalized polynomial T_n. All roots are nonzero. Let R=max |alpha_i|>0 and let g=n-p>=1, where p is the preceding supported degree (possibly 0). The reverse polynomial z^n T_n(1/z)/a_n = product_i(1-alpha_i z) has its first g-1 positive coefficients zero. Its logarithmic expansion gives p_k=sum_i alpha_i^k=0 for 1<=k<g, by the geometric series. This is a top-gap condition, not a bottom-gap condition.

For |z|<1/R put
    H(z)=(1/n) sum_i (1+alpha_i z)/(1-alpha_i z).
Its real part is positive because Re((1+w)/(1-w))=(1-|w|^2)/|1-w|^2 for |w|<1. H(0)=1, and H-1 vanishes through degree g-1 by the moment condition. Set W=(H-1)/(H+1). Then |W|<1, W vanishes to order at least g, and |W(z)| <= (R|z|)^g: apply maximum modulus to W(z)/z^g on a circle of radius rho<1/R, then let rho increase to 1/R. This includes g=1.

Define L(z)=sum_i log(1-alpha_i z) by its power series on the disk. Its logarithmic derivative is z L'(z)=-n W(z)/(1-W(z)). If |W|<=v<1, the real part of W/(1-W) is between -v/(1+v) and v/(1-v); this follows either by direct algebra or the positive-real-part formula above. Along the ray z with t=R|z|<1, integrate with respect to log t from 0 to t, using L(0)=0. Thus
    (n/g) log(1-t^g) <= Re L(z) <= (n/g) log(1+t^g),
or, exactly,
    (1-t^g)^(n/g) <= |product_i(1-alpha_i z)| <= (1+t^g)^(n/g).    (1)
The integration uses integral s^(g-1)/(1 +/- s^g). There are no assumptions about root angular independence, simplicity, or lower moduli. This sharp bound improves the direct absolute sum of the moment tail; the Schur transform retains positivity.

## 2. Adjacent resultant barrier, zero-free case / arbitrary finite polynomials

Take T_m=T_n+a_m z^m with m>n, a_m nonzero, and both constants 1. Write beta_j for the roots of T_m. Put S=min |beta_j|>0. If S<=R, the desired bound is immediate. Otherwise t=R/S<1. Apply (1) at each z=1/beta_j and multiply:
    product_(i,j) |1-alpha_i/beta_j| >= (1-t^g)^(nm/g).
On the other hand evaluate T_m at every alpha_i. Exactly T_m(alpha_i)=a_m alpha_i^m, and |a_m|=product_j |beta_j|^-1, so the same double product equals product_(i,j) |alpha_i/beta_j| <= t^(nm).
Taking the positive power g/(nm) gives 1-t^g<=t^g. Therefore
    S/R <= 2^(1/g).                                             (2)
Sharp for every g: T_g=1-z^g and T_(2g)=(1-z^g/2)^2. The two sections differ only at degree 2g; their root radii are 1 and 2^(1/g). Their common lower Taylor jet can also be extended to a zero-free entire exponential: prescribe this polynomial jet through any finite degree N>=2g, take the truncated formal logarithm, and exponentiate the resulting polynomial. This does not control infinite support density.

For any nonadjacent section T_m with added support U subset (n,m], the same double product lower bound and evaluation at alpha_i give
    (1-t^g)^(m/g) <= sum_(j in U) |a_j| R^j
                         <= sum_(j in U) binom(m,j) t^j.         (3)
The last step is the elementary symmetric coefficient bound for beta_j^-1. Consequently the number of added terms is at least (1-t^g)^(m/g) / max_(n<j<=m) (binom(m,j)t^j). This is an explicit cutoff-dependent support-count obstruction; unlike a qualitative residue occupancy argument it accounts for the actual possible scales. It may be weak for some m/n and does not assert a uniform return bound.

## 3. Finite-zero escape transport (fixed D, rigorous limit)

For normalized F=P exp G with D zeros counted with multiplicity, take n,m consecutive sufficiently large support indices. Local uniform convergence and Rouche on a fixed circle containing all F zeros and then on arbitrarily large fixed circles give D bounded near roots in each section and all remaining roots escaping every fixed disk. Let d=n-D, e=m-D, L=min modulus of escaping old roots, R=max modulus of escaping old roots, S=min modulus of escaping new roots. Choose a fixed A>0 bounding all near roots in both sections; eventually L>A, R>A, and S>A. Thus R is also the maximum of all old roots. For S>R put t=R/S.

Let X denote old escaping roots, Y new escaping roots, and gamma new near roots. By (1) for all old roots, at each new escaping beta, and removing the D old near-root factors, the escaping double product satisfies
    prod_(alpha in X,beta in Y)|1-alpha/beta|
      >= (1-t^g)^(ne/g) / (1+A/S)^(De).
To bound it above, evaluate T_m(alpha)=a_m alpha^m for each alpha in X. Use |a_m|=prod_(all beta)|beta|^-1, and factor each new near-root term as
    |1-alpha/gamma| = |alpha/gamma| |1-gamma/alpha|.
After canceling near leading factors, the product over new escaping beta for each alpha equals prod_(beta in Y)|alpha/beta| / prod_gamma|1-gamma/alpha|, so
    prod_(alpha in X,beta in Y)|1-alpha/beta|
      <= t^(de) / (1-A/L)^(Dd).
Taking real logarithms gives the exact near-root-corrected transport inequality
    log(1/t) <= n/(dg)*[-log(1-t^g)] + (D/d)log(1+A/S)
                                             + (D/e)[-log(1-A/L)]. (4)
No pairing or rate of convergence of near roots is required. With x=g log(S/R)>0, multiply (4) by g. Because g<=n, n/d->1, e>=d and L,S->infinity, the last two terms tend to zero even after multiplication by g. Thus x <= (n/d)*[-log(1-exp(-x))]+o(1). For any fixed epsilon>0, x>=log 2+epsilon contradicts this inequality for all sufficiently large n, since the right-hand logarithmic function is decreasing and its value there is strictly less than log 2. When S<=R, the positive-part drift is zero. In both cases
    limsup_(n supported -> infinity) g_n log^+(L_m/R_n) <= log 2. (5)
Here L_m is the next section's smallest escaping root, and R_n the old section's largest escaping root.

## 4. Cumulative width budget and the remaining open premise

Write n_j for positive supported degrees, g_j=n_j-n_(j-1), with n_0=0 after normalization. W_j=log(R_(n_j)/L_(n_j))>=0 is the full escaping log-annulus width. By (5), for every epsilon>0 there is j0 such that for k>j0,
    log L_(n_k) - log L_(n_j0)
      <= sum_(j=j0)^(k-1) W_j + (log 2+epsilon) sum_(j=j0)^(k-1) 1/g_j. (6)
This telescopes the adjacent inequalities, including overlapping annuli. Because L_(n_k)->infinity, a finite-fiber counterexample must satisfy divergence of the sum of widths plus reciprocal adjacent gaps. More quantitatively, (6) is a required repair-width budget after subtracting the reciprocal-gap contribution. This is a real constraint on all intermediate sections, rather than an assertion about a cofinal subsequence. For selected sparse cutoffs with huge preceding gaps, (2) and (5) sharply rule out a large *immediate* outward jump of all roots.

The Fabry condition n_j/j->infinity alone does NOT imply sum 1/g_j<infinity, nor does PR #13 control the sum of widths (it controls an edge subset). For example n_j=j^2 has divergent reciprocal adjacent gaps. Main's prior thin-annulus construction controls only selected cutoffs, so it is not contradicted by (6); intervening widths and/or reciprocal gaps can pay the budget. No claim of a new globally solved growth subclass or of a positive upper density follows here. The next exact missing lemma is a global lower bound on repair support count in terms of the width budget and escape scale, strong enough to force limsup K(N)/N>0. Another route is a coupled estimate controlling the widths of intermediate sections from the existing logarithmic moment energy; mere cofinal thinness is insufficient.

## 5. Verification boundary

All analytic steps above are written first-principles proofs (geometric series, elementary disk positivity, maximum modulus, resultant evaluation, local uniform convergence and Rouche). The finite regression script research/annulus-transport-check.py was executed locally with Python Fraction arithmetic: 240 packet bounds, 193 nonpacket zero-sum bounds, 140 tail resultant cases, 12 sharp families and 12 blank-jet extensions passed. No floating-point root estimates are used. The new Lean file checks the finite matrix barrier from the two explicit product inequalities; it does not yet formalize their analytic derivation, the finite-zero escape theorem, or the whole problem. Local Lean and lake unavailable; require CI build and named axiom reports before marking even the algebraic declarations certified. No external research, external proof claims or public submission. Erdős 517 remains unresolved.
