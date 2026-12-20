# Breach-tolerant Jensen transport for actual Taylor repairs

2026-12-20. **WRITTEN supporting theorem; unrestricted #517 remains open.**

## Scan and specification (before attack)

Canonical Svyable/formal-conjectures main AGENTS.md blob 19f84f57875843da5acdab4b03d264e073ba605c and exact FormalConjectures/ErdosProblems/517.lean blob 41f277cb76d31a525d257cbb79e27149207ec11a read through GitHub. Own main pinned at 7fc62508983f3710b4a150b4ac5e51ad5965a3ca; README and recent PRs scanned, #142 at c3e07cb29566de79f54fa415fec189cdaf159b40 read in full, its push CI completed successfully. #18's gap-filtered resultant argument is rederived below for the radial derivative. #142's root-product return lock requires sup |U/T|<1 and cannot cross a contour breach. Here we use clipped logarithmic harmonics over radius, not a perturbative series in U/T. Scoped own PR searches for Jensen/monomial/breach and radial/cancellation/Jensen returned no matches. No external search or claim of novelty. Repo-local AGENTS.md returned 404; canonical file was available.

Apex: for strictly increasing natural exponents with n(k)/k tending to infinity, nonzero coefficients, and the stipulated HasSum at every complex z, every complex value has infinitely many preimages. A finite fiber would give a transcendental entire F=f-w=P exp G, P nonzero polynomial, G entire, zero upper Taylor support density. Factor the finitely many zeros with multiplicities and integrate the entire logarithmic derivative of the zero-free quotient; dividing out an initial monomial and normalizing the constant preserves zero upper density and transcendence. Conversely a globally upper-sparse transcendental entire function with finitely many zeros would give a counterexample by enumerating support. This reduction is written here, not a new kernel certification.

Backward gaps: (1) exclude one fixed globally upper-sparse F; (2) force an accumulated same-function repair cost; (3) control Jensen loss across actual nested sections even when roots leave the old circle; (4) extract compatible radii or pay for failure of radial enclosure. Selected bounded target (3). Neither a new solution nor a claim that (4) follows from sparsity.

## 1. Statement and definitions

Let T and U be nonzero complex polynomials, T(0)!=0, deg T=n>=1, deg U=m>n, ord_0 U=n+s with s>=1, and S=m-n>=s. Write Q=T+U. Let g be the difference between n and the next lower supported degree of T. Let R_T be the maximum modulus of its n roots and R_U the maximum modulus of nonzero roots of U (0 if absent). For x=log r put

    J_V(x)=mean_theta log|V(exp(x+i theta))|.
    L(x)=[J_T(x)-J_Q(x)]_+.
    x0=log max(R_T (1+2n/s)^(1/g), R_U).

The result holds for x>=x0, with the possible circle r=R_U handled by continuity. In the absence of a symmetry take K=1. More generally suppose all supported degrees of T are multiples of q and all supported degrees of U are congruent to b modulo q, q>=1. Put K=q/gcd(q,b) (gcd(q,0)=q).

Then, with no bound on sup |U/T|,

    integral_(x0)^infty L(x) dx <= (4/(s K^2)) sum_(j>=1) 1/j^2 <= 8/(s K^2),
    L(x) <= (4/K) sqrt(S/s)  for every x>=x0.                 (A)

In particular for a single added monomial (S=s) the clipped root-product loss is at most 4/K, independent of degree and of coefficient magnitude, including after the first contour breach. The sharper constant is sqrt(8 sum 1/j^2)/K, not needed here.

## 2. Strict radial speed outside the enclosure

Write T(z)=a_n prod_i(z-alpha_i), and B(w)=prod_i(1-alpha_i w). By the top gap, B(w)=1+O(w^g). Expanding the logarithmic derivative in the disk |w|<1/R_T yields sum_i alpha_i^j=0 for 1<=j<g. Define

    H(w)=(1/n) sum_i (1+alpha_i w)/(1-alpha_i w),
    W=(H-1)/(H+1).

Each summand has positive real part by Re((1+t)/(1-t))=(1-|t|^2)/|1-t|^2. Thus |W|<1 and W vanishes to order >=g. The maximum modulus principle applied to W/w^g on circles approaching 1/R_T proves |W(w)|<=(R_T |w|)^g. Since (1/n) z T'(z)/T(z)=(H(1/z)+1)/2=1/(1-W(1/z)), for r>R_T we have

    Re(z T'/T) <= n/(1-(R_T/r)^g).

On the other hand U=z^(n+s) times a polynomial. For r>R_U, each of its nonzero-root contributions Re(z/(z-beta)) is positive (real part of 1/(1-beta/z)), giving Re(z U'/U)>=n+s. For x>x0 set v(x,theta)=log |U/T|(exp(x+i theta)). The preceding two inequalities and (R_T/r)^g<=s/(2n+s) imply

    partial_x v >= s/2.                                    (B)

This argument is deterministic and does not assume independence of angle, radius or coefficient support. It uses both the top-gap vanishing and the actual root enclosure.

## 3. Clipped logarithmic harmonics beyond the breach

For r>exp(x0), T and U are nonzero on the circle. Set eta=U/T, phase eta/|eta|=c, and A(x)=mean log^+|eta|>=0. For v!=0 the convergent power series for log(1+w) gives the real identity

    log|1+eta| = log^+|eta| + Re sum_(k>=1) (-1)^(k-1) e^(-k|v|) c^k/k.    (C)

For |eta|>1 factor out eta, then use the conjugate of its inverse phase in the real part. This is the clipped expansion: it remains valid on either side of a breach. At |eta|=1 one may use radial Abel limits, but these are not needed for the integral, since (B) makes v=0 at most one x for each theta. Substitution using the strictly increasing v gives, for every fixed theta,

    integral_(x0)^infty exp(-k |v(x,theta)|) dx <= (2/s) integral_R exp(-k|t|) dt = 4/(s k).

Tonelli therefore bounds the sum of integrated absolute terms in (C) by (4/s) sum 1/k^2. The log of a polynomial on a circle is integrable, including finitely many circle zeros, by factoring it into linear terms and using local integrability of log distance. Fubini justifies extracting angular averages and summing for almost every radius, with the actual logarithmic ratio.

In the symmetry case rotation of z by exp(2 pi i/q) fixes T, multiplies U by exp(2 pi i b/q), and leaves v unchanged. Thus the angular mean of exp(-k|v|)c^k vanishes exactly unless q divides b k, i.e. K divides k. This remains true in the supercritical region |eta|>1 and does not rely on a convergent perturbation series across the entire circle.

Consequently D(x)=J_Q-J_T-A satisfies

    integral |D(x)| dx <= (4/s) sum_(k>=1: K|k) 1/k^2 <= 8/(s K^2).

Use sum 1/j^2<=2 from 1/j^2<=1/(j(j-1)) for j>=2 and telescoping. Since A>=0, L<=|D| almost everywhere. This proves the integrated inequality. The argument also shows exactly which phase-filtered harmonics can transport loss; no use of GRH or independence.

## 4. Pointwise consequence and cohort ledger

Factoring any polynomial V with nonzero constant gives the identity

    J_V(x)=log|V(0)|+sum_(gamma root of V) [x-log|gamma|]_+.

Indeed each linear factor has mean log modulus equal to its positive radial logarithm, by the convergent geometric logarithm inside and outside its circle and continuity at equality (integrability or elementary dominated convergence). Hence J_V is continuous and nondecreasing, with slopes between 0 and deg V, including multiplicities. For x>=x0, J_T is affine of slope n. For y>=x we have

    J_Q(y)-J_T(y) <= J_Q(x)-J_T(x)+S(y-x).

If L(x)=l>0, L(y)>=l-S(y-x) on [x,x+l/S]. The integral of this triangle is l^2/(2S). Compare with the integrated bound to obtain l<=4 sqrt(S/s)/K, at every x>=x0, including boundary radii by continuity.

This is a *clipped* log root-product cost. It includes both entrants and lost roots with their exact multiplicities: it is the difference of the two full sums [x-log|gamma|]_+, not a product of assumed matched cohorts. It does not require Q to have exactly n interior roots, so it continues through a first contour breach. It does not bound every individual root displacement.

For actual supported Taylor sections T_0,...,T_h with consecutive single monomial additions and respective n_i,g_i,s_i,R_i, the pointwise bound telescopes at any fixed r satisfying r>=R_i(1+2n_i/s_i)^(1/g_i) for i<h:

    J_(T_h)(log r) >= J_(T_0)(log r) - 4 sum_(i<h) 1/K_i.

In particular if every initial root lies within R<r, then J_(T_h)(log r)-log|F(0)| >= n_0 log(r/R)-4h. More precisely this holds for any subsequence of certified transitions, with uncertified negative drops charged separately. This is a concrete term-count budget whenever all source enclosures hold. A density-zero counterexample must defeat extraction of those enclosures, not merely invoke an uncontrolled first breach.

For a fixed entire F with finitely many zeros, actual Taylor sections converge uniformly on every fixed closed disk. At any radius avoiding F's zeros, eventually their logs converge uniformly on the circle and J_(T_h) tends to J_F, which equals log|F(0)| plus the finite root sum by factoring out the zeros and averaging the analytic logarithm of the remaining factor. Thus if the above ledger has a finite limiting estimate it transfers to the real entire F. No claim that the moving radii permit that passage uniformly; fixed r eventually fails to enclose escaping roots. This is the exact unresolved extraction.

## 5. Controls and boundaries

Genuine beyond-breach control: T=1-2z^q, U=z^(2q), Q=(1-z^q)^2. At r^q=7/4 the threshold is r^q>=3/2. The relative perturbation at positive r equals (7/4)^2/(2*7/4-1)>1, while exp(J_Q-J_T)=7/8<1. Thus negative loss is real and the perturbative #142 inequality does not apply, even outside both root enclosures. These sections occur as exact Taylor sections of the genuine zero-free entire exp(truncated formal log Q) (lock through 2q or any larger finite degree); this is not a Fabry counterexample. Taking q large gives arbitrarily long blank windows and concentrated local support. A fixed nonzero first jet can be locked independently by a finite polynomial log construction, but that changes these exact two sections and is not claimed to preserve their exact loss.

The symmetry K is an actual global residue condition on the two polynomials, not a general monoid return order. In particular it may be 1 on a sparse mask, or after a fixed first coefficient breaks all nontrivial rotation symmetry. Do not replace it by qualitative return occupancy or assume it grows under Fabry gaps. The unfiltered constant bound still holds. The enclosure hypothesis is substantive; without it radial monotonicity of the ratio can fail when U has exterior zeros or near roots of T. Sparse polynomial jets alone cannot settle the cofinal same-function extraction.

## 6. Verification and next flip

Local exact Python replay: python3 research/breach-jensen-517/check.py -> BREACH_TRANSPORT_CONTROL_PASS 7284 derivative checks; 262144 character checks; exact sums, area and breach controls. Tests are Gaussian-rational evaluations of packet polynomials, arithmetic character filters, finite inverse-square bounds, triangle identities and an exact negative beyond-breach example. They do not certify the analytic limits. Lean/Lake unavailable in local PATH; no new Lean declaration or kernel/axiom audit. Dedicated exact-head arithmetic CI configured. Independent branch from pinned main; no external literature, priority assertion, GRH theorem, submission or merge.

Ranked residual: (1) for one actual globally upper-sparse F, either select compatible common-radius source enclosures on enough transitions or prove a compensating cost for the bad transitions; (2) connect this clipped root-potential ledger to the actual finite-zero limit at comparable cutoffs; (3) formalize analytic chain and exact apex. The new theorem removes the small-relative-perturbation restriction in a specified exterior region, not the entire global repair wall.
