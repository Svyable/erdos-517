# Centered residue curvature at a harmonic scale

2026-12-15. **WRITTEN supporting theorem and precise remaining obstruction. Unrestricted #517 is open. No novelty or kernel-certification claim.**

## Scan, pinned spec, and backward gaps

Canonical Svyable/formal-conjectures AGENTS.md on main read before attack, blob 19f84f57875843da5acdab4b03d264e073ba605c. Exact source statement FormalConjectures/ErdosProblems/517.lean blob 41f277cb76d31a525d257cbb79e27149207ec11a; own Erdos517/Defs.lean blob 63197edf79ccb63958dc8e5515a92b76c4de302f; own main 63694ece9ec11d2afb2df712e711b5bdfb64c859. Own root AGENTS.md returned 404. Read own README and PR inventory through #125, including residue, Mahler and centered projector fronts. Read full #125 proof at 2052e63eae09954d67841f86603de429447825dd; both exact-head workflows succeeded (not an analytic certification). No external source consulted.

Apex: StrictMono n, n_k/k -> infinity, all a_k nonzero, HasSum (a_k z^(n_k)) (f z) for every complex z imply every complex fiber is infinite. In writing reduce to excluding a nonpolynomial entire F=P exp G with nonzero polynomial P, entire G, and zero upper Taylor-support density. Indeed, subtract the putative finite-fiber value, divide by the polynomial of its zeros with multiplicities, and take an entire primitive of the quotient's logarithmic derivative. Exponentiation recovers the zero-free quotient up to a constant. Normal convergence of the original series follows by bounding its terms on a larger radius and summing the geometric majorant using n_k>=k. Conversely enumerate infinite zero-density support in order. Changing the constant changes at most one support index. Translation not newly kernel-certified.

Backward missing-lemma ledger:
1. Global upper support density for the SAME F, or a genuine entire counterexample.
2. #125 charges slow residual lanes at a natural harmonic scale, but a large linear radial slope (even a monomial) incurs a spurious growth charge.
3. Selected gap: remove ALL linear integer radial slopes from the growth charge, allowing each lane's actual coefficients to be centered at its own degree. Prove an explicit two-sided true-series estimate; separate curvature from displacement of the degree center.
4. Remaining high-leverage gap: bound the number of displaced centers and total radial curvature simultaneously at an actual active harmonic, using global upper sparsity and analytic zero-freeness. Do not infer this from qualitative residue occupancy. No GRH hypothesis or transfer theorem.

## 1. Statement

Let F be any nonzero entire function, p>=1 integer, r>0, c complex with A=|c|r^p>=1, and c r^p=A exp(i phi). Write

    F(rw)=sum_(a=0)^(p-1) w^a f_a(w^p),
    F(rw) exp(-c r^p w^p)=sum_(a=0)^(p-1) w^a b_a(w^p),
    f_a(v)=exp(A exp(i phi) v) b_a(v).

These are exact residue projections by cyclic characters. All the lane functions are entire by the root test. For an occupied lane define, with h=pi,

    m(t)=log M_b(exp t),
    s=(m(h)-m(-h))/(2h),
    ell=nearest integer to s (ties upward),
    C=(m(h)+m(-h)-2m(0))/2 + h |s-ell|.

The maximum modulus principle gives s>=0, so ell>=0. Convexity gives C>=0. Define K=ceil(12 A), C0=log(96 pi)/2. Then the actual centered coefficient count satisfies

    k_a = #{j>=0: |j-ell_a|<=K, [v^j]f_a !=0},
    log(512) k_a >= (A-72 C_a-C0)_+.                    (1)

Unlike one-sided relative growth, C is EXACTLY invariant under multiplying b by any nonnegative integer power of v (ell shifts by that power). In particular C=0 for a monomial b of arbitrarily large degree. The result is unchanged by multiplying b by any nonzero scalar. The cost of displacement is explicit: for any integer M>=0,

    log(512) S_F(p(M+K+1)-1)
       >= sum_(occupied a, ell_a<=M) (A-72 C_a-C0)_+.    (2)

This is a statement about the full actual F, without a truncation-as-entire assumption.

## 2. Centered annular logarithmic deficit

Suppress a. Put B(v)=v^(-ell)b(v), a Laurent-analytic function on the punctured plane, and m0=m(0). Set g(t)=log M_B(exp t)=m(t)-ell t. Convexity of m follows by subtracting the affine interpolant of its two boundary log maxima from the subharmonic log modulus on an annulus and applying the maximum principle.

Both boundary values g(-h),g(h) are <=m0+C, since C is their maximum minus m0. Convexity between -h/2,0,h implies

    g(-h/2) >= m0-(g(h)-m0)/2 >= m0-C/2.

Choose a point v0=exp(-h/2+i theta0) attaining that inner maximum. On the strip -h<Re w<0, log|B(exp w)| is subharmonic and 2pi-periodic in Im w. Both boundary maxima are <=m0+C. Its harmonic majorant is the Poisson integral of the boundary values. Here is an explicit lower bound on the outer-boundary harmonic measure at w0=log(v0). Map the strip to the upper half-plane by zeta=exp(i pi(w+h)/h). The point maps to i exp(-pi theta0/h), and the outer boundary maps to the negative real axis. The half-plane Poisson kernel y0/(pi((x-x0)^2+y0^2)) follows from the disk Poisson kernel by the fractional linear map. Changing variable x=-exp(-pi theta/h) gives density

    1/(2h cosh(pi(theta-theta0)/h))

on the outer line. Periodize with period 2pi. For each angle one representative has |theta-theta0|<=pi, so the density relative to probability Haar is >=(pi/h)/cosh(pi^2/h)=1/cosh(pi)>1/16. The periodized kernels give a harmonic majorant on the annulus by the maximum principle. To accommodate boundary zeros apply this first to (1/2)log(|B|^2+eps), subharmonic by direct differentiation, with boundary maximum tending to m0+C, then decrease eps to zero. There are finitely many zeros on each boundary circle, with locally integrable logarithmic singularities, so the limit is justified by monotone convergence of the nonnegative deficits.

The weighted sum of the two nonnegative boundary deficits relative to m0+C is <=m0+C-log|B(v0)|<=3C/2. Keeping just the outer boundary and using its density lower bound yields

    integral (m0-log|B(exp(i theta))|) dmu <=24 C.        (3)

Here mu is probability Haar; the integrand is nonnegative. Crucially, no one-sided growth or first-return degree appears in (3).

## 3. Opposed arcs and the true two-sided coefficient tail

Write T_full(v)=v^(-ell) f(v)=exp(A exp(i phi) v) B(v).
Let E=integral |T_full|^2 dmu. On the opposed arcs E_+ and E_- defined by cos(theta+phi)>=1/2 and <=-1/2, each of measure 1/3, (3) and scalar Jensen give

    E >= (1/3) exp(A+2m0-144 C),
    integral_(E_-) |T_full|^2/E <= 3 exp(-2A+144 C).     (4)

For example the conditional mean log|B| on E_+ is >=m0-72 C. The negative arc uses |B|<=exp(m0) and the opposite exponential factor.

Let T be the actual Laurent truncation of T_full to degrees [-K,K], not a new approximating exponential. On |v|=exp(+-h), its full untruncated maximum modulus is bounded by exp(m0+C+A exp(h)). Parseval on the two circles separately bounds the positive and negative omitted tails V=T_full-T:

    ||V||_2^2 <= 2 exp(-2hK+2m0+2C+2A exp(h)),
    ||V||_2^2/E <= 6 exp(-2hK+(2 exp(h)-1)A+146 C).     (5)

All series converge uniformly on the annulus; negative degrees are in fact bounded below by -ell. If C>A/72, (1) is vacuous. Otherwise use h=pi>3, exp(pi)<24, K>=12A to bound (5) by 6 exp(-22A). For A>=1 this is <1/2 and <=3 exp(-2A+144C). Orthogonality on the unit circle yields E_T=||T||_2^2>=E/2. The triangle inequality on the negative arc then gives

    integral_(E_-) |T|^2 <=12 exp(-2A+144 C) E.           (6)

This treats the entire tail at both sides of the shifted window, including arbitrarily large centers.

## 4. Support cost of a Laurent polynomial on an arc

Reproduce the recurrence argument of #125 to avoid introducing a new dependency. Let k>=1 be the number of nonzero terms in T, allowing negative integer exponents. Sample s_j=T(exp(i(theta+v+j alpha))). This is a sum of k geometric sequences with unit bases lambda_i (aliases allowed). Let D(t)=product_i(1-lambda_i t)=sum d_i t^i. Then |d_i|<=binom(k,i), and the reciprocal formal power series has coefficients |u_j|<=binom(j+k-1,k-1) by expanding the geometric series. Multiplication by D annihilates all terms of degree >=k in the generating series of s_j. Consequently

    s_L=sum_(i<k) q_i s_i,
    q_i=sum_(j=i)^(k-1) d_(j-i) u_(L-j),
    sum |q_i|<= k 2^k binom(L+k-1,k-1).

Take L=16k and alpha=t/L for t in [-pi,pi]. For v in [-1/4,1/4] the first k samples lie in [-1/2,1/2] about theta. Weighted Cauchy-Schwarz, integration in v and averaging t over a period give

    E_T/2 <= R^2 integral_(-1/2)^(1/2)|T(exp(i(theta+v)))|^2 dv,
    R=k 2^k binom(17k-1,k-1)<=512^k.

The bound uses k<=2^k and binom(n,l)<=(en/l)^l (coefficient comparison in (1+l/n)^n<=exp(l)), with n/l<=34 for k>=2; k=1 is immediate. Center theta on E_-. Converting to Haar gives integral_(E_-) |T|^2>=E_T/(4pi R^2). Combine with (6) and E_T>=E/2:

    2 k log512 >= 2A-144 C-log(96pi).

This proves (1), including its vacuous cases. Laurent exponents in [-K,K] correspond exactly to actual original exponents j with |j-ell|<=K. Different lanes are disjoint in the original Taylor series; for ell<=M all counted degrees are <=p(M+K+1)-1. This proves (2).

## 5. Global density obstruction and radial curvature transport

For A>=16 and C<=A/144, (1) gives k>=A/40, since C0<4 and log512<9. For any fixed L>=0 put M=floor(LA), and let Q be the number of occupied lanes with ell<=M and C<=A/144. Since M+K+1<=(L+14)A,

    S_F(p(M+K+1)-1)/(p(M+K+1)) >= Q/(40 p (L+14)).      (7)

Therefore genuine global zero upper density forces Q/p->0 along EVERY sequence with A->infinity, for each fixed L. In particular at fixed p no occupied lane can be both centered at O(A) and have C<=A/144 along cofinal amplitudes. This is a curvature-or-displacement obstruction, strictly different from forcing large one-sided growth. No local density at a moving huge center is assumed.

For a fixed harmonic p,c write the unscaled residual lane as beta_a, and m_a(t)=log M_beta_a(exp t), t=p log r. The factor r^a in the scaled lane adds a constant to its m and cancels. On t_j=t0+jh define Delta_j=m_a(t_(j+1))-2m_a(t_j)+m_a(t_(j-1))>=0. Then

    C_a(t_j)=Delta_j/2+h dist((m_a(t_(j+1))-m_a(t_(j-1)))/(2h), Z),
    sum_(j=0)^(J-1) Delta_j
       = m_a(t_J)-m_a(t_(J-1))-m_a(t0)+m_a(t_(-1)).

The rounding error is <=h/2 per step. Thus curvature charges telescope exactly into slope growth. This is a genuine two-sided radial budget, not a bound on absolute lane amplitudes or a uniform first-return assumption. It does not bound the endpoint slope growth from above; that is a residual target.

## 6. Adversarial examples

(a) For F=exp(A z^p) at r=1, only lane 0 is occupied; C=ell=0 and its actual supported indices j=0,...,K are consecutive. Initial blank window p-1 and energy concentration near j=A (successive squared-coefficient ratio A^2/(j+1)^2) coexist with (1). Density is 1/p, so a p-independent global floor cannot follow from one occupied lane.

(b) Late occupied lanes need not have any appreciable curvature. Fix coprime p,q>=2, choose epsilon>0 with epsilon^p exp(h q)<=1/2, and F=exp(A z^p+epsilon z^q). For a in [0,p-1], choose j_a in [0,p-1] satisfying j_a q congruent a mod p and m_a=(j_a q-a)/p. The residual lane is

    b_a(v)=sum_(l>=0) epsilon^(j_a+pl)/(j_a+pl)! v^(m_a+q l).

All coefficients are positive. On exp(-h)<=|v|<=exp(h), its log maximum minus log(epsilon^j_a/j_a!) minus m_a log|v| lies in [0,log2], by geometric domination of the remaining terms. The secant slope differs from integer m_a by <=log2/(2h)<1/2, so ell_a=m_a and C_a<=log2. Yet by taking q>>pA, all a!=0 have ell_a/A arbitrarily large and their first supported degree lies outside any fixed common natural cutoff. There is no uniform bound on displacement even under a tiny residual logarithm on the enlarged disk (epsilon exp(hq/p) can be arbitrarily small). Every residue is occupied, and every sufficiently large degree is in the semigroup generated by p and q, hence the actual upper density is ONE. This is not a Fabry counterexample. The centered estimate removes the spurious growth cost but honestly retains the genuine displacement obstruction.

## 7. Evidence and next flip

Executed exact BigInt checker: 3,586 aliased signed-root recurrence checks, 81,120 integer-slope/convex-center shift checks, 24,608 factorial-scaled exponential coefficient support checks, and 24,706 centered lane first-return checks. The finite checks cover the recurrence and arithmetic geometry, not the strip Poisson, entire tails, or analytic conclusion. Reproduce: node research/centered-residue-curvature-517/check.js. No Lean or Lake executable was available in the local runtime; no analytic Lean declaration, warning-fatal build, axiom audit or independent kernel replay. Do not claim a certified reduction or full resolution. Dedicated arithmetic workflow. No external literature, GRH premise, priority claim, external submission, merge, or solved-status change.

Next flip: establish a quantitative upper bound, from the same globally sparse entire F=P exp G, on the normalized joint displacement and curvature of a positive fraction of occupied lanes at cofinal active harmonic scales. Alternatively prove that repeated curvature-or-displacement escapes force global upper density during their recovery. The curvature sum now telescopes with no linear slope loss, but its endpoint slope and the centers cannot be controlled merely by small residual maximum modulus or qualitative Borel occupancy.
