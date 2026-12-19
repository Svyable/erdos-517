# Adaptive radial cross-cut alias transport with genuine entire tails

2026-12-19. **WRITTEN supporting theorem; unrestricted Erdős #517 remains open.**
Exact finite arithmetic regression only; no Lean or priority claim.

## Scan, exact specification, and selected gap

Canonical Svyable/formal-conjectures AGENTS.md on main read first, blob
19f84f57875843da5acdab4b03d264e073ba605c. Exact FC
FormalConjectures/ErdosProblems/517.lean blob
41f277cb76d31a525d257cbb79e27149207ec11a. Research base main
7fc62508983f3710b4a150b4ac5e51ad5965a3ca, toolchain v4.35.0-rc2.
Own root AGENTS.md returned 404; the canonical rules apply.
Read current main README, research inventory, open PRs and recent closed
PRs including #123–127; read the existing large-modulus Fourier wall,
adaptive-log-radius, local-angular-energy-curvature, locally-sparse-regular-concentration,
residue-Wronskian, gcd-coherence and other relevant notes. No external
research, GRH premise, or outside mathematical shortcut.

Apex: strictly increasing natural exponents n_k with real n_k/k tending to
infinity, all complex a_k nonzero, and HasSum of a_k z^(n_k) at every complex z
imply every complex fiber is infinite. Written equivalent target: exclude
nonpolynomial F=P exp G, P nonzero polynomial, G entire, with zero upper
Taylor-support density. Subtract an exceptional value, factor its finitely
many zeros with multiplicity, and integrate the entire logarithmic derivative
of the zero-free quotient; fixed monomial removal and constant normalization
preserve upper sparsity. Normal convergence of the initial sparse series
follows from bounded terms on larger disks and n_k>=k. Enumerating infinite
Taylor support gives the converse at value zero. The existing reduction is
not newly kernel-certified.

Backward ledger: (1) global positive upper support density for the same F;
(2) extract a positive, quantitatively incompatible logarithmic/reciprocal-root
pressure on comparable moduli with true entire tail control; (3) remove the
common-radius restriction from comparable-modulus Taylor-energy aliasing,
with a single exceptional set even for independently chosen radii and grid
origins. Existing large-modulus wall gives the fixed-radius mean defect;
adaptive-log-radius gives a different maximal theorem for logarithmic
root sampling. Selected gap (3): exact cumulative probability transport
gives a maximal coefficient-energy estimate with no log N loss, and
a q-spaced Cauchy estimate removes the usual sqrt N loss in an actual
entire-tail retreat. This supplies a new interface for (2), not its extraction.
No assumption of independent phases or moduli.

## 1. Finite maximal theorem

Let T(z)=sum_(n=0)^N a_n z^n be a nonzero polynomial, N>=1,
S={n:a_n!=0}, k=|S|. Allow padding. Put u=log r and

    E(u)=sum_n |a_n|² exp(2nu),
    p_n(u)=|a_n|² exp(2nu)/E(u),
    mu(u)=sum_n n p_n(u).

For q in Q={floor(N/2)+1,...,N}, define

    C_q={i: i,i+q in S}, c_q=|C_q|,
    A_q(u)=2 sum_(i in C_q) sqrt(p_i(u)p_(i+q)(u)).

Zero c_q contributes zero throughout. The pairs at each q form a matching
and all cross the fixed cut N/2. In particular A_q<=1 by 2 sqrt(xy)<=x+y.
Writing omega=exp(2pi i/q), exact geometric orthogonality gives

    | (1/q) sum_(j=0)^(q-1) |T(r exp(i theta) omega^j)|²/E(u)-1 |
       <= A_q(u).                                             (1)

Indeed the only distinct degrees congruent modulo q differ by exactly q.
The phase theta can be chosen independently at every q and u.

**Maximal weighted budget:**

    sum_(q in Q, c_q>0) (q/c_q) sup_(u in R) A_q(u)^2 <= 4N.    (2)

Consequently

    sum_(q in Q) sup_u A_q(u)^2 <= 4k,
    #{q in Q: sup_u A_q(u)>epsilon}/|Q| <= 8 k/(N epsilon²).    (3)

The same set of good q works on ALL radii and ALL grid origins. This
strengthens the same-circle result in its adaptive quantifier, rather
than merely taking a supremum outside the sum over q.

Proof: define H(u)=sum_(j>N/2) p_j(u). Differentiate the finite sums:

    p_n'=2(n-mu)p_n,
    H'=2 sum_(i<=N/2<j) (j-i)p_i p_j >=0.                      (4)

The second equality follows by expanding mu H, canceling the two
orientations for pairs both on the right. Since 0<=H<=1, integration
over the whole real line gives integral H'<=1. This is a deterministic
probability-current budget: each crossing of the fixed cut is accounted
for in one cumulative marginal, not as an independent event. Reflection
n -> N-n with u -> -u exchanges the two sides and preserves the defect.

Finite Cauchy gives A_q²<=4 c_q sum_(i in C_q) p_i p_(i+q). Each wide
cross-cut pair has a unique q. Hence pointwise and then by integration,

    sum_q (q/c_q) A_q² <= 2 H',
    sum_q (q/c_q) integral_R A_q² du <= 2.                     (5)

For c_q>0, A_q is strictly positive. Each summand sqrt(p_i p_j)
has derivative (i+j-2mu) sqrt(p_i p_j), so |A_q'|<=2N A_q.
Integrating the logarithmic derivative in either direction yields
A_q(u)>=A_q(v) exp(-2N|u-v|) for every v. Squaring and integrating
gives integral_R A_q² >= A_q(v)^2/(2N). Take the supremum over v
separately for each q and apply (5). This proves (2).
Since q>N/2 and c_q<=k/2, sum sup A_q²<=4k. Counting the exceptional
moduli by their positive squared charge and using |Q|>=N/2 proves (3).
There is no assumption that the maximizing v is shared or attained.

For a family with k=o(N), choosing epsilon=(k/N)^(1/4) gives a
vanishing exceptional fraction and vanishing relative defect, without
a log N factor. This is an all-cutoff consequence of global upper
sparsity, not lower density or local sparsity. A union bound also gives
one common good set for any fixed finite family of padded sections if
the sum of their bounds tends to zero.

## 2. True entire-tail retreat, with no sqrt N loss

Let F=sum_(n>=0) a_n z^n be nonzero entire with nonzero prefix T_N.
For R>0 and h>=1/N put r=R exp(-h) and

    E_N(R)=sum_(n<=N)|a_n|² R^(2n),
    E_tail(R)=sum_(n>N)|a_n|² R^(2n), delta=E_tail(R)/E_N(R).

These are actual entire coefficient energies. Fix q in Q and let
D_q(U,r,theta) denote the discrete squared-modulus mean of U over the
q rotated points. Write B=F-T_N. By absolute convergence and geometric
orthogonality, D_q(B,r,theta) is the sum over residue classes b mod q of

    |sum_(n>N, n=b mod q) a_n R^n exp(-hn) exp(i n theta)|².

Cauchy separately on each residue lane bounds this by

    D_q(B,r,theta) <=
        exp(-2hN)/(1-exp(-2hq)) E_tail(R).                     (6)

Indeed the sum of exp(-2hn) over each tail lane is at most
exp(-2hN)/(1-exp(-2hq)); the other Cauchy factor is the lane's
outer energy, and these lane energies sum to E_tail(R).
Pass from finite sums by absolute convergence. No factor q, N or
number of tail coefficients is lost. Also

    E_N(r)>=exp(-2hN) E_N(R),
    E_tail(r)<=exp(-2hN) E_tail(R).

Set tau=delta/(1-exp(-2hq)) <= delta/(1-exp(-1)) <2 delta.
The actual discrete tail energy at r is <=tau E_N(r); the
continuous tail energy is <=delta E_N(r).
At every good q from (3), D_q(T_N,r,theta) is within epsilon E_N(r)
of E_N(r), uniformly in r and theta. Expanding the discrete squared
norm of T_N+B, Cauchy bounds the cross term by
2 sqrt((1+epsilon)tau) E_N(r). The difference between the two tail
energies has absolute value at most tau E_N(r), since both are
nonnegative and <=tau E_N(r). Continuous energies add exactly by
orthogonality. Since E_F(r)>=E_N(r), we obtain

    |D_q(F,r,theta)/E_F(r)-1|
        <= epsilon + 2 sqrt((1+epsilon)tau) + tau.             (7)

In particular for a globally sparse F, along any N->infinity, one
good set of comparable q works for arbitrary *independently chosen*
outer radii R_q, retreats h_q>=1/N, and grid origins, provided the
actual delta_q=E_tail(R_q)/E_N(R_q) tends to zero uniformly on the
chosen good set. This is a genuine infinite-series statement.
The extra outward room is only 1/N in log radius. It does NOT
assert that the tail condition holds at radii with the needed
logarithmic pressure. That joint extraction is still open.

## 3. Adversaries and scope

Order k/N in (3) cannot in general be improved for fixed threshold.
Take integers s>=2, d>=4s, N=d+s-1 and
T=(1+z+...+z^(s-1))(1+z^d). Then k=2s. At r=1 and theta=0,
for q=d,...,d+floor(s/2), there are s-(q-d)>=s/2 equal positive
pairs, so A_q>=1/2 and the absolute alias defect equals A_q.
Thus Omega(k) exceptional q are possible. Both upper-density
and amplitude assumptions matter; a binomial with very separated
degrees is a concentrated control, not a uniform pointwise bound.

These controls can be made genuine entire zero-free functions with
arbitrarily long exact blank windows. All roots of T have modulus one:
the first factor's roots are nontrivial s-th roots of unity and the
second factor's roots solve z^d=-1. The normalized analytic log of T
on |z|<1 has a convergent Taylor series. For M>=N put
G_M=[log T]_<=M, F_M=exp G_M. Then F_M agrees with T through M,
including every blank index (N,M]. Fix outer R=exp(-1/N) and
inner r=exp(-2/N). As M->infinity, G_M converges uniformly on a
slightly larger disk still inside the unit circle, so F_M->T uniformly
there, and its true tail energy at R tends to zero by Parseval
(or Cauchy's estimate). At r, positive prefix coefficients have
r^n>=exp(-2) for n<=N, while E_N(r)<=2s. Hence the same range of q
has defect at least exp(-4)/2 in the limit. The h=1/N tail retreat
does not eliminate the need for an exceptional modulus set.

Each F_M is nonconstant and zero-free, with polynomial nonconstant
log (first derivative is one). It cannot be a polynomial, since
a nonconstant complex polynomial has a root. If L=deg G_M,
the differential recurrence n a_n=sum_(j=1)^L j g_j a_(n-j)
shows that L consecutive zero Taylor coefficients would force
all later coefficients zero. Thus each fixed F_M has positive
lower support density at least 1/L. The family varies F_M and is
not a counterexample to Fabry. Existing locally-sparse-regular-
concentration-517 gives a same-function obstruction at prescribed
finite horizons with dense recovery; our estimate is compatible
with that obstruction. Neither finite jets nor qualitative residue
occupancy is being used as infinite support control.

## 4. Verification and residual

Exact BigInt checker independently tests the cross-cut identity,
nonnegative current, log-slope bound, matching/Cauchy bound, the
pointwise weighted current inequality, sampled maxima on independently
selected rational radii, geometric retreat and sharp block fixtures.
Executed in the tool runtime: 1,102 prefix fixtures; 14,326 current
checks; 29,016 each slope and matching checks; 1,102 sampled maximal
bounds; 1,056 retreat checks; 119 sharp block checks. The exact
arithmetic checker was generated from the executed function and
committed at 10d841705467967fd641fa05268fe289240f0539.
Replay: node research/radial-crosscut-alias-517/check.js.
Finite regressions do not certify the analytic continuum proof.

No Lean/Lake executable in the local environment; no new Lean
declaration, warning-fatal build, transitive axiom audit, or independent
kernel replay. Analytic status WRITTEN. Dedicated arithmetic CI is
configured separately; do not infer success before exact-head results.
No source/target, comparator, solved status or external publication change.

Next flip: on cofinal comparable cutoffs of ONE globally sparse
finite-fiber F, force a positive same-grid logarithmic defect (or
relative arithmetic/geometric mean incompatibility) while the actual
outer tail ratio remains small at the 1/N retreat. The old nested
reciprocal-root moments constrain low frequencies; the new uniform
good-q set allows modulus-specific radii without spending a new
exceptional set or a sqrt N tail penalty. The missing coupling to
logarithmic pressure remains genuine. Do not infer it from qualitative
Borel residue classification or variance alone.
