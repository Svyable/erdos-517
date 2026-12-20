# Physical radial excess is not a small local budget

2026-12-20. **WRITTEN falsifier of a proposed local upper budget; unrestricted Erdős #517 remains open.** This uses actual entire series, not a finite Taylor jet in place of the function.

## Scan, pinned spec and selected gap

Read Svyable/formal-conjectures main AGENTS.md blob 19f84f57875843da5acdab4b03d264e073ba605c and the exact source FormalConjectures/ErdosProblems/517.lean blob 41f277cb76d31a525d257cbb79e27149207ec11a before proof construction. Read own main README and #140 note and scanned recent own PRs and searches for excess, radial entropy and residue methods, including #132's actual-tail median theorem. Parent #140 head 23a780986e559bd8c5e80d7daf68c08f4525f333: its dedicated push arithmetic check and both PR workflows reported success. These do not certify its analytic statements. No repo-root AGENTS.md was found at the parent. No external search or novelty claim.

Exact FC apex: for HasFabryGaps n (strictly increasing exponents with n(k)/k tending to infinity), all a(k) != 0, HasSum (a(k)*z^n(k)) (f z) at each complex z, every fiber {z | f z = w} is infinite. Existing written reduction: if a fiber is finite, remove its zeros with multiplicities to factor F=f-w=P exp G with P nonzero polynomial and G entire (integrate the entire logarithmic derivative of the zero-free quotient). F is nonpolynomial, and its upper Taylor-support density is zero; changing the constant term does not affect this density. Conversely an entire nonpolynomial F=P exp G of zero upper support density would contradict the apex at w=0 by enumeration of its support. This run does not newly certify the reduction in Lean.

Backward gaps: (1) rule out one fixed nonpolynomial finite-fiber F of globally zero upper support density; (2) jointly force physical radial pressure and a competing budget or an alternate degree-repair cost; (3) #140 established a written lower bound on normalized physical excess at symbol-active shifts, but the upper bound is missing. Selected target: determine whether physical excess is uniformly o(J_d) in the normalized kernel of #140 at actual half-energy cuts with vanishing prefix density, fixed first jet and a pressure slack. We disprove this specific shortcut; the global same-function implication is not disproved. No inference from qualitative residue occupancy, lower density, or finite-jet tests to entire rigidity.

## 1. Exact two-harmonic entire family

Take integers m>=3 and real T>0. Write

    L(z)=exp(T(z^m-z^(2m)/3)),  u=r^m,
    E_T(u)=integral exp(2T(u cos theta-(u^2/3)cos(2 theta))) dtheta/(2 pi).

Angular integrals are normalized. Because the map theta -> m theta preserves the circle integral (split into m equal intervals), E_T(u) is precisely the squared Taylor-energy norm of L on |z|=r. All coefficient series and derivatives converge normally on each compact disk. Define

    A_T(u)=integral exp(-(4T/3)(u cos theta-3/4)^2) dtheta/(2 pi).

The exact square completion gives

    E_T(u)=exp(2T(u^2/3+3/8)) A_T(u).

Let c_T(u) be the expectation of cos theta under the positive angular probability with density exp(2T(u cos theta-(u^2/3)cos(2 theta)) / E_T(u). The sine expectation is zero by reflection.

Use #140 notation with X=1, X0=2^(-2/m), d=m, x=r^2, h_m(x)=mT u. The weighted derivative correlation K_m is the Fourier coefficient of (z L'/L)|L|^2 / E_T(u), because multiplication by conj(L) and angular orthogonality give the exact sum of shifted Taylor products. Since z L'/L=mT(u exp(i m theta)-(2/3)u^2 exp(2 i m theta)), its normalized excess is exactly

    e_m(x)/h_m(x) = (2/3)u c_T(u).                         (1)

This is physical real-radius excess. No complex-radius Parseval comparison is used. The same substitution in the exact kernel W_m=(x/X)^m M(x)/M(X) gives

    h_m(1) J_m = 2T integral_(1/2)^1 u E_T(u)/E_T(1) du.    (2)

For the boundary b_m of #140, |b_m|<= E_T(1/2)/(2 E_T(1)).

## 2. Elementary endpoint concentration and asymptotic kernel mass

We prove

    h_m(1) J_m -> 3/2,
    b_m -> 0,
    (1/J_m) integral_(X0)^1 W_m(x) |e_m(x)/h_m(x)|^2 dx/x -> 1/4.  (3)

The limits as T->infinity are independent of m. Details of the entire integral, including the retreat away from the endpoint, follow.

For u in [7/8,1], use v=u cos theta. The normalized measure of v has density 1/(pi sqrt(u^2-v^2)) on (-u,u), by splitting the two half-circles and the change of variables. On |v-3/4|<=1/16 this density is bounded above and below by positive absolute constants, uniformly in u. On the complement the gaussian factor in A_T is at most exp(-T/192). Thus A_T(u)<=K/sqrt(T) on that interval and A_T(1)>=k/sqrt(T) for T>=1 (adjust constants over bounded T). More precisely, whenever T->infinity and u->1, substitution w=sqrt(T)(v-3/4) on the indicated neighborhood and the integrable gaussian majorant give

    sqrt(T) A_T(u) -> [1/(pi sqrt(1-(3/4)^2))] integral_R exp(-4w^2/3) dw.

The complementary integral times sqrt(T) tends to zero. The limit is positive, so A_T(1-y/T)/A_T(1)->1 for each fixed y>=0. Square completion then gives E_T(1-y/T)/E_T(1)->exp(-4y/3). For u>=7/8 the ratio is at most (K/k) exp(-(2/3)T(1-u)), since 1-u^2>=1-u. For 1/2<=u<=7/8 use A_T(u)<=1 to obtain a bound (sqrt(T)/k)exp(-cT), c=(2/3)(1-(7/8)^2)>0. Its contribution to (2) tends to zero. On the upper interval use y=T(1-u), extend the resulting integrand by zero beyond T/8 and apply dominated convergence. Equation (2) tends to 2 integral_0^infty exp(-4y/3)dy=3/2. The same lower-interval bound proves b_m->0.

For u->1 the angular law of v concentrates on 3/4: outside |v-3/4|<=epsilon the probability is bounded by exp(-4T epsilon^2/3)/A_T(u), tending to zero. Since |v|<=1, its expectation u*c_T(u) tends to 3/4. By (1), e_m/h_m tends to 1/2 for each u=1-y/T. Its modulus never exceeds 2/3 on [1/2,1]. Applying the same integrable majorant as in (2), now with the extra bounded factor |e_m/h_m|^2, proves the last limit in (3) by division by the positive limiting kernel mass. This uses neither statistical independence nor an unverified asymptotic of Taylor coefficients.

The pressure in #140 genuinely has fixed slack: its hit masses always satisfy sqrt(U_m V_m)<=1. From (3),

    (sqrt(U_m V_m)+|b_m|)/(|h_m(1)|J_m) <= 2/3+o(1).

In fact the actual angular correlation c_T(1)->3/4. The lower pressure is therefore real, not produced by inactive shifts or a phase/radius substitution. The proposed matching upper budget o(J_m) is false on this family.

## 3. Preserve fixed first jet, exact sparse prefix and actual half energy together

This strengthens the obstruction to the local conjunction actually sought in the preceding run. Set m=N->infinity through integers >=3, C=mN+1, alpha=1/2, and

    Q_C(z)=sum_(j=1)^C (-1)^(j+1)(alpha z)^j/j,
    F_(m,T)(z)=exp(Q_C(z)+T(z^m-z^(2m)/3)),
    H_(m,T)(z)=(1+alpha z)L(z).

F is genuinely zero-free entire, with F(0)=1 and F'(0)=alpha. The logarithm series on |z|<=1 gives the uniform bound

    |Q_C(z)-log(1+alpha z)| <= eps_C=2^(-C)/(C+1).

Here the logarithm is its convergent power series; differentiating and fixing its value at 0 proves exp(log(1+alpha z))=1+alpha z. The omitted terms begin in degree C+1, so F and H have identical Taylor coefficients through C by power series multiplication. There are at most 2(N+1) supported indices through C and the entire interval [2,m-1] is exactly blank. In particular the actual support fraction through C is at most 2(N+1)/(C+1)->0. This is not an assertion about all degrees of the same function.

On each circle r<=1 we have |F/H| in [exp(-eps_C), exp(eps_C)] and the normalized angular probability densities of F and H have pointwise ratio in [exp(-4eps_C),exp(4eps_C)]. Thus every bounded correlation differs by at most (exp(4eps_C)-1) times its sup norm. For H, averaging the factor |1+alpha r exp(i theta)|^2 over the m rotations kills its first harmonic exactly. In particular its squared norm equals (1+alpha^2 r^2) E_T(u), and its m-th angular correlation is exactly c_T(u). On 1/2<=u<=1, r=u^(1/m)->1 uniformly; hence the ratio of the squared norms of F at r and 1 is E_T(u)/E_T(1) times 1+o(1), uniformly in u and T as m=N->infinity. This also gives the boundary estimate.

For the actual F, z Q_C'(z) has modulus <=sum_(j>=1) alpha^j=1 on |z|<=1. Its actual logarithmic symbol is

    h_m(x)=mT u+(-1)^(m+1)(r/2)^m.

Using the derivative-correlation integral for K_m as above, with the extra z Q_C' term of modulus at most 1, gives uniformly for u in [1/2,1] and large m,T

    e_m(x)/h_m(x) = (2/3)u c_T(u)
                    + O(exp(4 eps_C)-1+1/(mT)).

The denominator is nonzero since mT u>=mT/2 and the correction has modulus <=1. At X=1 also h_m(1)/(mT)->1. These relative perturbation estimates apply to the true entire functions, even when the absolute norms are exponentially large. They imply (3) for F whenever m=N->infinity and T->infinity, by the same positive kernel integral and bounded error. The root cutoff for #140 is automatic because P=1.

It remains to achieve **exact half energy** instead of an asymptotic median. For each sufficiently large m=N, let T vary on [0,infinity). The normalized squared Taylor mass above C for F is continuous in T, by angular integration and continuity of the finite prefix. At T=0 the tail fraction is small: H=1+alpha z has no tail and Parseval plus the uniform quotient bound give ||F-H||_2<= (exp(eps_C)-1)||H||_2. At T->infinity with m,N fixed, the energy through C is a polynomial in T (the finitely many coefficients of exp(T(z^m-z^(2m)/3)) are polynomials); the total energy at r=1 grows exponentially by Section 2 and the lower norm comparison to H. The tail fraction tends to 1. Continuity gives at least one T_m with actual tail fraction 1/2. Every such choice tends to infinity as m=N->infinity: otherwise take a bounded subsequence T<=B. The tail of H beyond C at r=1 has norm squared (1+alpha^2) sum_(k>N)|b_k(T)|^2, where exp(T(y-y^2/3))=sum b_k(T)y^k. The Cauchy estimate on |y|=2 bounds |b_k(T)|<=exp(10B/3)2^(-k), so this tail tends to zero uniformly on bounded T. The perturbation bound and ||F||_2>=1 give the same for F. This contradicts the exact half-energy choice.

We have proved a sequence of actual zero-free functions with fixed first jet, arbitrarily long exact blank windows, exact half-energy cut C, actual support fraction through C tending to zero, a real symbol-active shift m<=C with |h_m(1)|J_m->3/2, boundary tending to zero, and normalized physical radial excess tending to 1/4. In particular a local upper estimate bounded by a function of the prefix density tending to zero, even with these additional conditions and pressure slack, cannot work. Each function has a polynomial exponent of finite degree C and is nonpolynomial since it is zero-free with nonzero first coefficient. Its support is not globally zero upper density: the exact logarithmic recurrence of degree at most C would propagate C consecutive zero coefficients to every later coefficient, contradicting nonpolynomiality. This does not produce one globally sparse F or refute a bound using nonlocal repair information.

## 4. Exact controls and residual target

Replay: python3 research/tail-absorption-517/physical_excess_control.py. Local Python 3.13.5: PHYSICAL_EXCESS_CONTROL_PASS. Exact rational enclosures for the genuine infinite energy, shift correlation, boundary and kernel product at T=12,24,48; the tail is bounded explicitly by Cauchy at |y|=2, using exp(10/3)<32 (elementary rational bounds in the checker). The hJ enclosures lie in (5/4,7/4), the endpoint e/h enclosures in (2/5,3/5) and the boundary upper bound below 1/100. All three yield positive normalized pressure slack using the conservative hit bound 1. Twenty-four exact locked-prefix controls (four m, three N, two T) verify the full signed recurrence and fixed first jet, not just a sparsity mask. Finite checks do not prove the limiting analysis, which was derived separately above. Lean/Lake absent from local PATH; no new Lean declarations, warning-fatal analytic build, axiom audit or kernel replay claimed. Dedicated exact-head arithmetic replay is configured.

Ranked remaining target: (1) obtain a genuinely **nonlocal** upper budget or degree-repair cost for one fixed F with globally zero upper density, across all actual prefixes and intervening radial scales; a bound based only on local density, exact half energy, fixed first jet and pressure slack is now false; (2) extract cofinal pressure on the same function, or bypass this route by charging the later repair coefficients; (3) certify the analytic chain and compose with the exact source theorem. The local counterexample family does not license an assertion about the missing global budget. Unrestricted #517 remains open. No external publication, third-party contact, novelty claim or merge.
