# Reflected Fourier block charge for bad Jensen transitions

2026-12-20. **WRITTEN supporting theorem and falsifier of a uniform bad-transition bound. Unrestricted #517 remains open.**

## Scan, spec and backwards ledger

Canonical AGENTS.md read on Svyable/formal-conjectures main (blob 19f84f57875843da5acdab4b03d264e073ba605c); FC FormalConjectures/ErdosProblems/517.lean blob 41f277cb76d31a525d257cbb79e27149207ec11a. Own main base 7fc62508983f3710b4a150b4ac5e51ad5965a3ca; Erdos517/Defs.lean blob 63197edf79ccb63958dc8e5515a92b76c4de302f. Read README, latest own PRs, #143 proof at ac9149961727e6e3f9be49c079f554078d977463; its exact-head push arithmetic job succeeded. Scoped own PR scans for Mahler, reflected Jensen and Bessel were used to separate earlier elimination and contour work. This attack uses target reflected root moments, not #143's source-enclosure radial speed. No external research or novelty claim.

Apex: for StrictMono n : N -> N with n(k)/k -> infinity, nonzero a(k), and HasSum (a(k) z^n(k)) (f(z)) for every z in C, every fiber of f is infinite. A finite fiber gives a transcendental entire F=f-w with zero upper density of Taylor support. Factor its finitely many zeros, including multiplicities, into a polynomial P. The zero-free quotient has entire logarithmic derivative, whose primitive G gives the quotient as a nonzero constant times exp G; absorb the constant into P. Removing the initial zero power preserves the support-density condition. Conversely, a transcendental entire finite-zero function with zero upper support density supplies a counterexample by enumerating its infinite support in increasing order (n(k)/k -> infinity). These are the written reduction, not new Lean certification.

Backward ledger: (1) exclude one fixed globally upper-sparse F=P exp G; (2) force a same-function Jensen repair ledger at cofinal moving radii; (3) charge single-monomial transitions without the source enclosure of #143; (4) control reflected moments and leading-coefficient deficit of the actual target sections. Selected target (3), with exact quantitative inputs for (4). Retain the entire tail and finite divisor at the final passage. Do not equate local sparseness with global upper density zero.

## 1. Target moments and theorem

Take nonzero polynomials T and Q=T+a z^m, T(0)!=0, deg T=n<m, a!=0, and any r>0. Put g=m-n. Write alpha_i for the m roots of Q with multiplicity. Define
```
J_V = mean_theta log|V(r exp(i theta))|
E = J_Q - log(|a| r^m) = sum_i log^+(|alpha_i|/r)
beta_i = alpha_i/r                    if |alpha_i| <= r
       = r/conj(alpha_i)               otherwise
p_j = sum_i beta_i^j
b = min(g, 1 + (2/m) sum_{1<=j<g} |p_j|)
V = mean_theta (log|Q(r exp(i theta))| - J_Q)^2
L = [J_T-J_Q]_+.
```
All quantities are defined at circle roots too by integrability. The following hold for **every** radius, without a root enclosure on either section:
```
sum_{kg<=j<(k+1)g} |p_j|^2 <= m^2 b          (k>=1)       (1)
V <= min(m^2, (1/2) sum_{1<=j<g}|p_j|^2/j^2 + m^2 b/g^2) (2)
L <= log 2 + min(sqrt(V)/2, V/(4E))                      (3)
L <= exp(-E/2) + 4(log 2)V/E^2 + V/(4E)                  (4)
```
Omit divisions by E when E=0. If every target root lies in the closed disk, E=0, p_j=0 for 1<=j<g, b=1, so
```
L <= log 2 + m/(2g).                                    (5)
```
In particular (5) needs no source enclosure. It is a different regime from #143 and does not replace that theorem's sharper constant on its own domain.

## 2. Reflection and exact low-frequency defect

For a root alpha with |alpha|<=r, the circle log of |z-alpha| is log r + log|1-(alpha/r)exp(-i theta)|. For an exterior root it is log|alpha| + log|1-(r/alpha)exp(i theta)|; taking conjugates yields the same expression with beta=r/conj(alpha). For |beta|<1, the real log series is -Re sum_{j>=1} beta^j exp(-ij theta)/j. For |beta|=1, first apply the series to rho beta, rho<1. The coefficient squares are dominated by 1/j^2, so the series converge in L2 as rho -> 1. A subsequence converges almost everywhere to that L2 limit, and the logarithms converge pointwise away from the single root angle, identifying the limit. Thus the angular mean is zero and Parseval, by orthogonality of exp(ij theta), gives
```
V = (1/2) sum_{j>=1} |p_j|^2/j^2.
```
The leading coefficient formula for E follows from the same factorization. Since |p_j|<=m and sum 1/j^2<=2 (telescope 1/(j(j-1)) for j>=2), V<=m^2.

The reciprocal polynomial Q(z)/(a z^m) starts with 1 and then terms of degree at least g in 1/z. Its formal log consequently has no terms of degrees 1..g-1. Expanding each root factor's formal log proves sum_i alpha_i^j=0 for those j. In particular the low reflected moments satisfy the exact signed defect identity
```
p_j = sum_{|alpha_i|>r} [(r/conj(alpha_i))^j-(alpha_i/r)^j],  1<=j<g.
```
Writing alpha_i/r=exp(t_i+i phi_i) for exterior roots, the summand is -2 sinh(j t_i) exp(ij phi_i). This is the precise exterior reflection cost: cancellations are preserved, no independence assumption, no replacement of a signed sum by an unproved uniform cancellation. A valid crude bound is |p_j|<=2 sum_out sinh(j t_i), which need not be small at a deep exterior root.

## 3. Block Bessel bound (positive measure, no independence)

Construct a probability measure mu on the unit circle as the average of m measures, one per reflected beta. For |beta|<1 use the nonnegative density
```
(1-|beta|^2)/|exp(i theta)-beta|^2
```
against normalized angle measure. Multiplying the two convergent geometric series gives its integral one and its j-th moment (integral exp(ij theta)) beta^j for j>=0. For |beta|=1 use the point mass at beta. Therefore the positive measure mu has moments p_j/m, including p_0=m.

For c=(c_0,...,c_{g-1}) let B_c(theta)=sum c_l exp(i l theta). Expanding the squared norm gives the Toeplitz Gram form with diagonal one and off-diagonal entries p_{j-l}/m (negative moments conjugate). At each lag h, Cauchy-Schwarz gives |sum_l c_{l+h} conj(c_l)|<=sum |c_l|^2. Hence
```
integral |B_c|^2 dmu <= (1+(2/m)sum_{1<=h<g}|p_h|) sum |c_l|^2.
```
Also the pointwise Cauchy-Schwarz bound gives g sum |c_l|^2, proving the minimum b bound. For integer k>=1, inner products of the unit L2(mu) vector exp(i(k g+g-1)theta) against exp(i l theta), l=0..g-1, give precisely the moments in the desired block, up to conjugation. By Cauchy-Schwarz against B_c and Euclidean duality the squared sum is at most b. Multiply by m^2 to prove (1). Dividing by (kg)^2, summing blocks, and using sum 1/k^2<=2 in the Parseval identity proves (2). The improvement in the zero-defect case is quadratic in g in variance, not merely linear from pointwise bounds on all moments.

## 4. Stop-loss charge without source enclosure

Let Y(theta)=log|Q|-J_Q, so mean Y=0, mean Y^2=V. Except at the finitely many circle zeros, T=Q-a z^m and the triangle inequality give
```
log|T|-log|Q| <= log(1+exp(-E-Y)).
```
Integrating is legitimate by the log factorization. For real t, log(1+exp t)<=log 2+[t]_+. Then
```
mean[-E-Y]_+ <= mean[-Y]_+ = (1/2) mean|Y| <= sqrt(V)/2.
```
For E>0, the pointwise inequality 4E[-E-y]_+<=y^2 follows by squaring y+2E on y<-E (trivial on the complement). This proves (3).

For (4), split into Y>=-E/2 and Y<-E/2. In the first region use log(1+exp(-E-Y))<=exp(-E/2) by log(1+u)<=u, proved by integrating 1/(1+u)<=1. In the second use log 2+[-E-Y]_+. The measure of this second region is at most 4V/E^2 by integrating Y^2 there; use the quadratic bound above. This proves (4). Both bounds apply to the positive part L because their right sides are nonnegative.

When the target is enclosed, the reflected low moments vanish by section 2 and (2) gives V<=m^2/g^2. Insert in (3) for (5). No assumption was made on the source roots; the old source-enclosure prerequisite is eliminated in this target-enclosed regime, and replaced with an explicit charge in all other regimes.

## 5. Uniform per-bad-transition cost is false, even with fixed first jet

Let q>=2, k>=2, r>0. With w=(z/r)^q put
```
Q0=(1-w)^k, T0=(1-w)^k-(-w)^k.
```
At |z|=r, Q0 has Jensen mean zero. In the w plane T0 has degree k-1, constant one, and precisely the roots 1/(1-omega) for the nontrivial k-th roots of unity omega. This follows by taking the k possible values of (1-w)/(-w), excluding 1, and checking they give k-1 distinct roots. Its Jensen mean on |w|=1 is sum_{omega!=1} log^+|1-omega|. At least floor(k/2) of those roots of unity have Re omega<=0 (count integer j with k<=4j<=3k). Each such term is at least (log 2)/2. The map w=(z/r)^q preserves angular averages, so
```
J_T0-J_Q0 >= floor(k/2) log(2)/2.
```
Here m=qk,g=q. The target-enclosed bound (5) has the correct linear order m/g=k: no absolute constant can replace it for arbitrary source enclosures.

To retain a fixed first Taylor coefficient, multiply both sections by (1+z). Then T=(1+z)T0 and Q=(1+z)Q0 have constant 1 and first coefficient 1 for q>=2. They differ by exactly two monomials at qk and qk+1; the intermediate section adds the first. Jensen losses telescope (the common factor's Jensen mean cancels), so at least one single-monomial transition has positive loss >=floor(k/2) log(2)/4. Take r arbitrarily large, k arbitrarily large and q arbitrarily large compared with k: every involved section has at most 2(k+1) supported coefficients, density through its degree tending to zero and exact long blank windows. These are actual Taylor sections of a genuine zero-free entire function: take the formal power series log Q at constant 1, truncate through degree qk+1 and exponentiate that polynomial. The formal identity exp(log Q)=Q through the truncation follows by differentiating and matching the constant term; thus all required jets, including the intermediate section, agree. This is a family, not a single globally upper-sparse entire counterexample.

This falsifies an unconditional O(1) charge for every bad transition, including under these local constraints. The factor m/g in (5) cannot generally be removed by support sparseness or first-jet normalization.

## 6. Actual same-function ledger and residual

For consecutive actual Taylor sections Q_i of a fixed entire F, let C_i(r) be the minimum of the available bounds (3), (4) using (2), and the earlier #143 bound when its hypotheses hold. Then for finite i0<i1,
```
J_Q(i0)(r) - J_Q(i1)(r) <= sum_{i0<i<=i1} C_i(r).
```
The transition estimate itself applies at every radius. At a fixed radius avoiding the finite zeros of F, eventual sections converge uniformly to F, so their log means converge to J_F. The actual remaining coefficient tail is summable on that radius, and eventual section moduli are bounded below by half min|F|; the direct triangle bound then charges their total remaining loss by at most 2 sum_tail |a_i|r^i/min|F|. This is a true fixed-radius passage, not uniform at moving radii. For F=P exp G, J_F is the finite root sum plus a constant from G(0), by the same angular mean argument.

New residual (highest leverage): at cofinal moving radii extract a bound on the *sum* of the stop-loss charges for the actual support transitions, using exterior depth E and reflected defect together. Early targets with little exterior depth can cost m/g; late targets with large E may be cheap, but summability cannot be concluded from zero upper support density alone. The fixed-function link between those regimes is missing. A target-enclosed bound on one transition, a constant per good transition, and finite-jet controls do not imply positive upper density. No new certified reduction of the full problem, and no claim that (2) alone closes it.

## 7. Verification

Exact BigInt regression: node research/reflected-block-517/check.js. Local tool-runtime execution of the identical replay function passed 105 rational Gaussian fixtures, 4,200 block checks (including 550 zero-defect blocks), 9,640 scalar stop-loss/indicator checks, 399 exact binomial angle-count masks and one signed reflection identity. The Gram norm upper bound uses |Re p|+|Im p| in place of the complex modulus for arbitrary rational fixtures; the zero-defect checks retain the sharp b=1. These tests check finite algebra and counts, not Fourier limits, analytic proof or the unrestricted problem. Dedicated exact-head replay workflow supplied. Lean/Lake not in local PATH; no new Lean declaration or axiom audit. Independent branch from pinned main; no external literature, GRH assumption, external submission or merge.
