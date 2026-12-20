# Signed cluster transport across actual Taylor blocks

2026-12-20. WRITTEN supporting theorem, not a resolution of unrestricted #517.

## Scan and pinned spec

Canonical AGENTS.md main blob 19f84f57875843da5acdab4b03d264e073ba605c; exact FC 517.lean blob 41f277cb76d31a525d257cbb79e27149207ec11a; own main 7fc62508983f3710b4a150b4ac5e51ad5965a3ca. Read own README, recent PRs #133–144 and #144 PROOF.md at 654ace9223751a21ebfaa337c5f4d987af272fe2. Scoped own PR queries for Mahler and Jensen block transport. No external literature or GRH premise. This extends #144 from a single monomial to an actual arbitrary later block; it is not the single-monomial estimate with a different gap.

Apex (FC exact quantifiers): for HasFabryGaps n, all a(k) nonzero, and HasSum (a(k)*z^n(k)) (f z) for every z, every fiber of f is infinite. Written reduction: a finite fiber gives a transcendental F=f-w=P exp G, with polynomial finite-zero divisor P, G entire, and Taylor support of upper density zero. Factor the finitely many zeros with multiplicities; the quotient's entire logarithmic derivative has an entire primitive, giving the exponential. Conversely enumerate the infinite support of a transcendental finite-zero counterexample; the count o(N) gives n(k)/k -> infinity. Removing a finite initial zero power or changing the constant term preserves zero upper density. This is a written reduction, not a new Lean certificate.

Backward ledger: (1) exclude one fixed globally upper-sparse F; (2) obtain a cofinal Jensen loss ledger at actual moving radii; (3) eliminate tiny intra-cluster gap charges; (4) match the signed top root moments of the full section and repair block, reflect and control their joint Fourier energy. Selected (3)/(4). Residual (2) cannot discard exterior defects or assume enclosures. All claims below are unconditional finite-polynomial inequalities, not an infinite-function closure.

## Theorem (signed block gap)

Take consecutive actual sections Q=T+B where deg T=n<m=deg Q, B is the entire intervening block of supported terms (no lower terms), and let B=z^(m-w) C, deg C=w, C(0)!=0. The highest coefficients of Q and B agree, including the leading coefficient. Put g=m-n>=1, r>0, and J_V=mean log|V(r exp(i theta))|. Let beta(alpha)=alpha/r for |alpha|<=r and r/conj(alpha) otherwise. For Q use all m roots, and for B use the w roots of C (the omitted zero roots contribute nothing to positive moments). Write p_j and q_j for their reflected power sums, d_j=p_j-q_j. Set
```
E=J_Q-J_B,
V=mean ((log|Q|-log|B|)-E)^2,
L=[J_T-J_Q]_+,
D=2 sum_{1<=j<g}|d_j|,
A=m min(m*g, m+w*(g-1)+D),
H=w*w*g.
```
Then for every r, including roots on the circle,
```
sum_{kg<=j<(k+1)g} |d_j|^2 <= (sqrt(A)+sqrt(H))^2  (k>=1),
V <= (1/2) sum_{1<=j<g}|d_j|^2/j^2 + (sqrt(A)+sqrt(H))^2/g^2,
L <= log 2 + [-E]_+ + sqrt(V)/2.
```
If E>0, the alternative bound L <= exp(-E/2)+4(log 2)V/E^2+V/(4E) also holds. In particular, if both Q and B have all roots in the closed disk, E=0 and d_j=0 for 1<=j<g. Thus
```
L <= log 2 + (sqrt(m*(m+w*(g-1)))+w*sqrt(g))/(2*g).
```
The minimum in A may give a sharper bound. For w=0 this specializes to the single monomial #144 result.

## Proof

Normalize the reciprocal polynomials by their common leading coefficient, so each starts with 1. Their difference has order >=g in the reciprocal variable, because Q-B=T has degree n=m-g. Their formal logarithms therefore agree through degrees 1..g-1: expand log(1+u), noting that each power difference factors the original difference. Factor the polynomials into linear terms and expand the formal log of each. The unreflected positive root power sums agree through those degrees, including the m-w zero roots of B. Consequently
```
d_j = -2 sum_{Q exterior} sinh(j t_i) exp(i j phi_i)
      +2 sum_{B exterior} sinh(j t_i) exp(i j phi_i),
t_i=log(|alpha_i|/r), phi_i=arg alpha_i, 1<=j<g.
```
No matching of root cohorts is assumed. The exterior-depth identity E=sum_{Q exterior} t_i - sum_{B exterior} t_i follows from the common leading coefficient and degree. Reflection preserves the oscillatory circle log: for either polynomial its centered log is -Re sum_{j>=1} p_j exp(-ij theta)/j with its own reflected moments. For roots on the boundary take radial contraction rho<1 and let rho increase to 1; dominated squared Fourier coefficients (bounded by degree squared/j^2) give L2 convergence, and away from the finite set of root angles the elementary logarithms converge to the circle values. Thus V=(1/2)sum |d_j|^2/j^2 by orthogonality.

Construct positive finite measures mu_Q, mu_B on the circle of masses m,w, respectively, by summing the Poisson density (1-|beta|^2)/|exp(i theta)-beta|^2 for |beta|<1 and a point mass for |beta|=1. Geometric series give the positive moments p_j,q_j and conjugate negative moments. For w=0 use the zero measure. On trigonometric monomials of degrees 0..g-1, the Gram matrix for mu_Q equals the Gram matrix for mu_B plus (m-w)I plus the Hermitian Toeplitz matrix with zero diagonal and off-diagonal entries d_j or conjugates. For coefficient vector c, each lag contributes at most 2|d_j| sum |c_l|^2, by Cauchy-Schwarz. The mu_B Gram norm is <=wg by pointwise Cauchy-Schwarz and mass w, and the mu_Q Gram norm is also <=mg. Hence mu_Q Gram norm <= min(mg,m+w(g-1)+D). For the length-g block of moments at kg..(k+1)g-1 apply Cauchy-Schwarz against exp(i((k+1)g-1)theta), whose squared norm is m or w respectively. Euclidean duality bounds the two block vector norms by sqrt(A),sqrt(H). Their difference is bounded by their sum, proving the block estimate. Divide by (kg)^2 and sum using sum 1/k^2<=2 to obtain V.

Put Y=log|Q|-log|B|-E. Since T=Q-B, outside the finite zero sets log|T|-log|Q|<=log(1+exp(-E-Y)). The pointwise log bound log(1+exp t)<=log 2+[t]_+, and [-E-Y]_+<=[-E]_++[-Y]_+, yield the third inequality since mean Y=0 implies mean[-Y]_+=mean|Y|/2<=sqrt(V)/2. For E>0 split Y>=-E/2 (bound exp(-E/2)) and its complement (measure <=4V/E^2). On the complement use log 2+[-E-Y]_+ and the elementary inequality 4E[-E-y]_+<=y^2. All logarithms are integrable by root factorization. The right sides are nonnegative, so they bound the positive loss. When both sections are enclosed the signed low moments vanish, and both exterior-depth sums vanish, yielding the claimed specialization.

## Actual cluster gain and limitations

Consider the deterministic support mask {k^3,k^3+1 : k>=1}. It has zero upper density. At every second term, the single-term enclosed-target charge of #144 contains m/(2g)=(k^3+1)/2 since g=1. Its summed displayed budgets through K^3+1 are of order K^4, larger than the degree. Group the pairs. For k>=2, the preceding endpoint n=(k-1)^3+1, m=k^3+1, w=1, g=k^3-(k-1)^3>=k^2. The enclosed signed block bound is at most log 2 + (sqrt((m/g)^2+(m/g)(1-1/g))+1/sqrt(g))/2, hence <= k+2 (use m/g<=k+1 and sqrt(x^2+x)<=x+1/2). The grouped displayed budgets total O(K^2)=o(K^3). This compares upper bound formulas, NOT actual losses or existence of compatible radii for a globally sparse entire function. Tiny gaps inside the pairs no longer poison the formula.

More generally a block spanning a doubling of degree has g comparable to m, and w<=m, so the enclosed block charge is O(sqrt(m)), without support sparsity. Across dyadic endpoint degrees its sum is O(sqrt(M)). This is a conditional ledger, not a claim of such enclosures: late sections of a finite-zero entire function at fixed r may have mostly exterior roots. The new all-radius bound shows exactly what must be charged instead: the negative signed exterior-depth difference [-E]_+, low-frequency reflected defect, and Gram budget. In particular E may be negative; replacing it by zero silently invalidates the proof.

For actual nested sections at fixed r avoiding the finite zeros of F, uniform convergence on the circle gives convergence of J to J_F. The actual Taylor tail is absolutely summable there and eventual section moduli are at least half min|F|, so late transitions have finite total absolute log-mean difference by the triangle inequality and the Lipschitz bound for log on that positive interval. This does not furnish moving-radius uniformity. Next decisive gap: find cofinal radii and adaptive block partitions where the signed exterior depth and reflected defect charges jointly remain smaller than the initial Jensen pressure; preserve the actual full tail. No density-only inference or complete reduction is claimed.

## Verification and disposition

Local exact Fraction replay of the companion check.py passed 7209 assertions (including Gaussian rational reflected block tests, squared radical comparisons, and paired-support budget checks). It uses Q=C(z)(z^4-c^4)^k, B=z^(4k)C(z), deg C=w<=3, C=(z-b)^w; all roots are explicit Gaussian rationals, both inside and outside configurations tested. For nonzero defects the rational l1 norm of each Gaussian moment upper-bounds its modulus. The tests validate finite algebra, not the analytic proof or entire limit. Lean and Lake are unavailable in the local runtime; no new kernel declaration, --wfail build or transitive axiom audit is claimed. No external submission, third-party contact, or priority claim.
