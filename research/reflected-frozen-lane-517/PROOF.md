# Reflected frozen-lane pressure and cubic depth transport

2026-12-15. WRITTEN supporting theorem and precise obstruction. Not a solution or kernel-certified reduction of unrestricted #517.

## Scan and pinned spec

Canonical Svyable/formal-conjectures AGENTS.md on main read before research (blob 19f84f57875843da5acdab4b03d264e073ba605c). Own root AGENTS.md returned 404. Exact source FormalConjectures/ErdosProblems/517.lean blob 41f277cb76d31a525d257cbb79e27149207ec11a; own Erdos517/Defs.lean blob 63197edf79ccb63958dc8e5515a92b76c4de302f; research base 63694ece9ec11d2afb2df712e711b5bdfb64c859. Scanned 100 recent own PR titles through #128, read README, NOTES, #128 proof and relevant #44/#49/#50/#64/#73/#83/#125–127 summaries. #128 exact-head arithmetic and existing Lean workflows both succeeded; neither certifies the written analytic obstruction.

Apex: StrictMono n and n_k/k -> infinity, all a_k != 0, and HasSum (a_k z^(n_k)) (f z) at every complex z imply every complex fiber infinite. The target in analytic language is positive upper Taylor-support density for every nonpolynomial F=P exp G, with P a nonzero polynomial and G entire. If a fiber is finite, subtract its value and divide out its finitely many zeros with multiplicity; integrate the entire logarithmic derivative of the zero-free quotient to get the factorization. The given series converges normally on smaller disks by bounded summands on a larger disk and n_k>=k. Conversely enumerate the infinite Taylor support; altering the constant changes at most one support index. No new kernel replay of this translation.

Backward gaps: global positive upper density of the SAME F; joint centered-curvature/displacement recovery (#126); moving-denominator joint witness obstruction (#127–128); exploit actual intermediate recovery or analytic log costs. Selected nonduplicative target: force recovery in a single frozen off-lattice lane using the ENTIRE logarithm, not just raw Taylor/log jet occupancy. A positive block Fourier filter charges coherent band pressure, while exact reflection of actual residue-lane zeros cancels the first-order depth error. No assumption of independence or GRH.

## 1. Definitions and precise statement

Let d>=1, r>0, and F=P exp G. Write G=G_lat+H, with G_lat comprising precisely the positive Taylor degrees divisible by d (constant absorbed into H), and g(w)=sum_(m>=1) G_(dm) r^(dm) w^m. For an occupied residue a modulo d, let s be its FIRST supported degree, f_s != 0, and define the normalized entire lane

    L(w)=sum_(j>=0) (f_(s+dj)/f_s) r^(dj) w^j.

Thus L(0)=1 and F_a(z)=f_s z^s L((z/r)^d), where F_a is the exact residue projection. Suppose this lane is frozen through order K-1, namely L(w)=1+O(w^K), K>=1. Define

    h=log max_(|z|=r) |P(z) exp H(z)|,
    D=h-log(|f_s| r^s),
    Mplus=max_(|w|=1) Re g(w).

For any integers p>=1 and 1<=k<=(p+2)/2, put b=p+k-1, m=b+k-1<=2p, and require m<K. Set

    Q(w)=(1+w+...+w^(k-1))(1-w^b),
    W(theta)=|Q(exp(i theta))|^2/(2k),
    B=-integral W Re g = (1/(2k)) sum_(i,j=0)^(k-1) Re g_(b+j-i)
                         - sum_(l=1)^(k-1) (1-l/k) Re g_l.

All angular integrals use normalized Haar measure. If every g_j for p<=j<=2p equals real A>0, B=kA/2 minus the displayed low-mode cost. Let alpha_j=rho_j exp(i theta_j) be the zeros of L in the open unit disk with multiplicity, t_j=-log rho_j>0, J=sum t_j, u=max t_j (zero for no zeros). Then

    0<=J<=D,
    B <= D + (k m^2/3) sum_j t_j^3 exp(m t_j)
      <= D [1+(k/3)(m u)^2 exp(m u)],
    u <= (log 2 + D + Mplus)/K.

These are unconditional inequalities under the exact frozen-lane premise. In particular if D<B/2, then L has a zero of depth >1/(m sqrt(k)), and

    D+Mplus+log 2 > K/(m sqrt(k)).

The two escape charges are actual residual logarithmic pressure or interior zeros with sufficient depth. No outer-tail estimate or dominance of unspecified high log harmonics is assumed in the main inequality.

## 2. Exact lane factor and the positive block filter

Roots-of-unity averaging gives the coefficient projection of an entire function onto degree a modulo d: average its d rotated values times the inverse character. Orthogonality follows by summing the finite geometric progression. Because exp(-G_lat) contains only multiples of d, the residue projection E_a of P exp H is exactly exp(-G_lat) F_a. Its first coefficient is f_s. Its maximum on radius r is at most exp h by the triangle inequality; Cauchy's coefficient formula therefore gives D>=0. On |w|=1 (choose any corresponding z with |z|=r),

    log |L(w)| <= D+Re g(w).

This also bounds M_L(1)<=exp(D+Mplus). The filter W is nonnegative with mean 1 because Q has 2k distinct coefficients of absolute value one. Its Fourier coefficients c_n are real, c_0=1, c_n=0 for n>m, and sum_(n>=1)|c_n|<=k: the sum over all signed frequencies is at most (2k)^2/(2k)=2k by convolution and the triangle inequality. Expanding the two blocks gives the exact displayed B: same-block pair differences l have total multiplicity 2(k-l), cross-block differences b+j-i have opposite sign, and the integral of Re g against W is sum_(n>=1)c_n Re g_n. In particular only the named low band and the active band are used; all other g_n drop out. Integration gives

    integral W log|L| <= D-B.

The ordinary mean of log|L| is J, as shown next, so J<=D.

## 3. Reflected zero formula and cubic depth cancellation

First assume no zero on the circle. L is entire and L(0)=1, so it has finitely many interior zeros, all nonzero. Divide by prod(1-w/alpha_j); the quotient is zero-free on a slightly larger disk and has constant 1. Integrate its logarithmic derivative on that disk to obtain an analytic logarithm V with V(0)=0. Since log L has zero coefficients of degrees 1 through K-1 by the exact blank jet,

    V_n=(1/n) sum_j alpha_j^(-n)  (1<=n<K).

On the boundary each factor satisfies log|1-w/alpha_j|=t_j+log|1-alpha_j/w|. Expand the second log in its convergent geometric-log series. Thus the mean is J and, in every frequency n<=m<K, the reflected analytic coefficient of the real logarithm is the sum of (alpha_j^(-n)-conj(alpha_j)^n)/n. Orthogonality with W gives the exact identity

    integral W log|L| = sum_j R_W(t_j,theta_j),
    R_W(t,phi)= t+2 sum_(n=1)^m c_n cos(n phi) sinh(n t)/n.

This is a genuine entire-lane formula, not a finite-section surrogate. At first order R_W(t,phi)=t W(phi), which is nonnegative. More precisely sinh x-x<=x^3 exp(x)/6 for x>=0: integrate cosh x-1, bounded by x^2 exp(x)/2 by integrating sinh v<=v exp(v). Hence

    |R_W(t,phi)-t W(phi)|
      <= (t^3/3) exp(m t) sum_(n=1)^m n^2 |c_n|
      <= (k m^2/3) t^3 exp(m t).

Summing and using W>=0 proves the two pressure bounds. For the cutoff bound, (L(w)-1)/w^K is analytic on the closed disk. At a zero alpha, its absolute value is exp(K t). Maximum modulus bounds this by 1+M_L(1)<=2 exp(D+Mplus), where D>=0 and Mplus>=0 (zero mean). This gives the displayed upper bound on u. If u<=1/(m sqrt(k)), the factor (k/3)(m u)^2 exp(m u)<=e/3<1, so B<=2D. Contraposition proves the depth and cutoff claims. For a circle with boundary zeros use nearby radii avoiding zeros, keeping the same d,s,K and filter; each newly interior zero has t tending to zero at the boundary. D, Mplus, B and the finite interior-depth sums converge by continuity. This extends the inequalities without assuming a boundary nonvanishing margin.

## 4. Adversarial controls and application boundary

The cubic error is real, not merely a loss in the proof. At phi=0, W(0)=0 and W''(0)=k b^2>0, since Q has a simple zero with angular derivative -i k b. Taylor expansion of the exact finite formula gives R_W(t,0)=-W''(0)t^3/6+O(t^5). This kernel is attained by an actual normalized entire lane-class function with blank jet and one zero: L(w)=(1-w/rho) exp(sum_(n=1)^(K-1) (w/rho)^n/n), 0<rho<1. Its log jet is zero through K-1, and it has just the indicated zero. This is a sharpness control for the lane formula, NOT a claim that it is the projection of an everywhere zero-free F.

Genuine zero-free entire locked-lane controls: choose d>=2, r=1, N>d(2p)+1, prescribe f_0=f_1=1 and all other coefficients zero through N except positive multiples dm in p<=m<=2p. At those multiples choose f_(dm) recursively so g_(dm)=A. This is possible by the triangular identity n f_n=sum_(j=1)^n j G_j f_(n-j). Set G to the Taylor log polynomial through N and F=exp G; the same recurrence proves its actual Taylor jet matches the prescription. The lane a=1 is frozen through floor((N-1)/d), but the specified coherent band is present. Thus arbitrarily long finite blank windows and concentration do not themselves eliminate the residual or depth cost. Also F=exp(A sum_(j=p)^(2p) z^(dj)) is a genuine zero-free entire counterexample to DROPPING m<K: its lane a=0 has D=0 and no zeros, while B=kA/2; first return is K=p so the Fourier window is not blank. These controls are not Fabry counterexamples. Each nonconstant polynomial-log exponential has bounded support gaps by the triangular recurrence (a run of deg G consecutive zeros after its initial term would force every subsequent coefficient zero, contradicting exp G being nonpolynomial; exp G is nonconstant and zero-free).

In #128's setting d is the moving prime, p=d, g_j=A for p<=j<=2p, s=1 with f_1=1, and the raw frozen lane is exact until the chosen prefix ends. The theorem detects analytic cost unless low-lattice pressure already cancels B, without relying on many good lanes or on qualitative residue occupancy. It does not establish the required small residual D or Mplus from global upper sparsity; in fact the existing common cutoff of order d^2 A can be too short to force the depth escape to contradict that growth. Explicitly K is in lane units, not physical degree units. No claim that #128's construction is ruled out. The next decisive target is to charge these cubic interior-lane depths to ACTUAL supported recovery degrees at comparable later cutoffs, or derive a compatible bound on both D and Mplus under all-cutoff zero density. The frozen-lane hypothesis is stronger than sparse lane occupancy; extending the identity to nonblank log jets with an explicit error is also necessary for generic Fabry supports.

## 5. Verification and scope

Exact rational finite regression executed in JS: 528 filter checks, 384 block-pressure checks, 1200 reflected cubic comparisons (log depth enclosed by rational atanh series), 336 cubic/curvature checks, 1404 locked exponential-jet checks, 1404 product-jet checks, and 198 sharp-lane blank-jet checks. These tests do not prove the analytic result; the reflection factorization and exact limit arguments above are the written derivation. Local Lean/Lake unavailable (checked executable paths); no changed Lean theorem, warning-fatal build, transitive axiom audit or independent kernel replay for this analytic result. Existing Lean CI is not its certification. No external literature search, GRH premise, submission, third-party contact, priority claim, or solved-status change. Unrestricted #517 stays open.
