# All-shift maximal cross-cut budget and same-radius logarithmic pressure

2026-12-19. **WRITTEN supporting theorem and exact obstruction.** Unrestricted
Erdos #517 remains open. Arithmetic regressions are not kernel certification.

## Scan, pinned spec and gap ledger

Canonical Svyable/formal-conjectures AGENTS.md on main, blob
19f84f57875843da5acdab4b03d264e073ba605c, read before proof work (including
the submission gate and hypothesis transport). Source
FormalConjectures/ErdosProblems/517.lean on main, blob
41f277cb76d31a525d257cbb79e27149207ec11a. Research main
7fc62508983f3710b4a150b4ac5e51ad5965a3ca, toolchain v4.35.0-rc2.
Read own README, recent PRs and #130's full proof, #98/#99/#114/#124/#125–
129 summaries and relevant prior transport titles. #130 head
e292007fa693080319b06c247f86a9db2e00261e has both exact-head workflows
completed successfully (50550280902, 50550280854); its analytic proof
remains written, not kernel-certified. This independent branch from main
does not edit #130 or duplicate its fixed-degree, comparable-shift theorem.
No outside search, literature inference, external claims or GRH hypothesis.

Apex (exact local FC theorem): for HasFabryGaps n, every coefficient a_k
nonzero, HasSum (a_k z^(n_k)) (f z) for every complex z, and every complex w,
the set {z : f z = w} is infinite. Here the exponents are strictly increasing
and n_k/k tends to infinity. Written equivalent target: exclude nonpolynomial
F=P exp G, P a nonzero polynomial and G entire, with zero upper Taylor-support
density. If a fiber is finite, subtract w, factor its finitely many zeros with
multiplicity, and integrate the entire logarithmic derivative of the zero-free
quotient. Subtracting a constant changes at most one support index; conversely
enumerate the infinite Taylor support of any such F to obtain a counterexample
at value zero. Convergence on larger disks bounds the terms and gives normal
convergence on smaller disks by n_k>=k. No new formal proof of this reduction.

Backward ledger:
1. Positive upper density for one fixed nonpolynomial finite-fiber F (open).
2. Joint logarithmic pressure on enough actual moduli, with actual low/high
   energy localization and bounded normalized test cost (open).
3. A single exceptional set controlling all radii and all harmonics of each
   modulus, without a degree-span penalty or outward retreat for a weak
   logarithmic test (selected gap).
4. Exact monotone probability-current transport across a fixed cut (proved
   below, written). Fourier duality and entropy then provide the link 3 -> 2
   as an explicit necessary condition, not the open extraction of 2.

The methodological bridge is deterministic marginal transport, reflection and
orthogonality; there is no independence premise and no GRH implication.

## 1. Span-free maximal pair theorem

For a nonzero polynomial T with positive coefficient-energy weights at its
supported exponents, put u=log r and
    E(u)=sum_n |a_n|² exp(2nu),
    p_n(u)=|a_n|² exp(2nu)/E(u), mu=sum_n n p_n(u).
Fix an integer cut C>=0. L={supported i<=C}, R={supported j>C}.
If either side is empty the following cross sums are zero. Otherwise let
    H=sum_(j in R) p_j.
For all u, exact differentiation gives
    p_n'=2(n-mu)p_n,
    mu'=2 sum_n (n-mu)² p_n >=0,
    H'=2 sum_(i in L,j in R) (j-i) p_i p_j >=0.
The last identity follows by cancellation of the two orientations inside R.
H goes from zero to one as u goes from -infinity to +infinity. Choose u0
with mu(u0)=C+1/2, possible by continuity and the endpoint limits of mu
(the extreme supported degrees). For x_ij=p_i p_j,
    x_ij'=2(i+j-2mu)x_ij.
For u<=u0, mu<j and (-x_ij')_+ <= 2(j-i)x_ij.
For u>=u0, mu>i and (x_ij')_+ <= 2(j-i)x_ij.
For any v on either side of u0, integrate the corresponding one-sided
derivative to bound x_ij(v). Taking the supremum gives
    sup_v x_ij(v) <= x_ij(u0)
       + integral_(-infty)^u0 (-x_ij')_+ du
       + integral_u0^infty (x_ij')_+ du.
Sum over ALL cross pairs, with different maximizing radii permitted:
    sum_(i in L,j in R) sup_u p_i(u)p_j(u)
        <= H(u0)(1-H(u0)) + integral_R H'(u) du
        <= 5/4.                                                   (1)
This uses directed variation rather than a global slope bound. A large
degree span or extremely narrow peak never enters the estimate. Reflection
of a finite section n->N-n, C->N-C-1, u->-u exchanges the two directed
bounds. No pointwise domination of a peak by its width is required.

For each positive integer d, define
    c_d = #{i in L : i+d in R},
    A_d(u) = 2 sum_(i in L, i+d in R) sqrt(p_i(u)p_(i+d)(u)).
A zero c_d contributes zero. Cauchy gives
    A_d² <= 4 c_d sum_(i in L,i+d in R) p_i p_(i+d).
Every cross pair has one difference. From (1),
    sum_(d>=1,c_d>0) sup_u A_d²/c_d <= 5,                        (2)
    sum_(d>=1) sup_u A_d² <= 5 min(|L|,|R|).                     (3)
For finite prefix and d>N/2, all pairs cross the cut floor(N/2), so (3)
improves #130's unweighted 4k bound to (5/2)k and additionally controls
all cross-cut shifts with the same budget. No maximum need be attained.

**Entire passage.** For a genuine entire F, E(u) converges by normal
convergence and Parseval, and every finite-section probability p_n^N(u)
dominates p_n(u) for n<=N. For any finite collection of cross pairs, use
a prefix containing those pairs and apply (1). Taking the supremum over
finite collections proves (1) for the entire series. The left side has
finitely many supported indices k=|L|, even when R is infinite; the same
Cauchy step now proves (2), (3) with k in place of min(|L|,|R|).
This argument does not differentiate an infinite series or exchange a
supremum and a limit without a domination argument.

## 2. All harmonics, same-radius primitive transport

For each q>=1 define a radius-independent nonnegative charge
    B_q² = sum_(l>=1) sup_u A_(lq)(u)²/l².
The multiplicative incidence bound is exact: d=lq has at most one q
for each l, hence sum_(l|d) l^(-2)<=sum_(l>=1) l^(-2)<=2
(the last bound follows from comparison to the integral from 1 to infinity).
Nonnegative sums and (3) give
    sum_(q>=1) B_q² <= 10 k.                                    (4)
For every C>=1, at most 10k/eps² moduli have B_q>eps, over ALL positive
integers q. In particular, among q=C+1,...,2C the exceptional fraction
is <=10k/(C eps²). The charges control all radii simultaneously, not
only a single radius per modulus.

Let v_n=a_n r^n/sqrt(E), w(theta)=|F(r exp(i theta))|²/E.
At q>C define
    D_q(phi)= (1/q) sum_(j=0)^(q-1) w((phi+2pi j)/q).
Absolute convergence justifies multiplication and geometric orthogonality.
D_q has constant term one and positive-frequency coefficient at l equal to
    b_(lq)=sum_(i>=0) v_(i+lq) conj(v_i).
For d=lq>C, low-low pairs do not exist. Split b_d into cross x_d and
high-high t_d; |x_d|<=A_d/2 and |t_d|<=H by Cauchy on the actual high
tail and its shift. Define the normalized L2 primitive seminorm for a
real mean-zero periodic f by
    ||f||_-1² = sum_(l !=0) |fhat(l)|²/l².
It equals the squared L2 norm of the unique mean-zero periodic primitive
(by Fourier orthogonality). Thus Minkowski in coefficient l2 gives
    ||D_q-1||_-1 <= B_q/sqrt(2) + 2 H.                           (5)
The same radius tail fraction H appears, not an outer-radius ratio,
not sqrt(N) times a tail, and not an assumed cutoff approximation.
The cross part requires no tail smallness. The high-high contribution
is only 2H in this weak metric. Equation (5) does NOT control pointwise
grid energies; an obstruction below shows that such a strengthening fails.

For a real smooth q-grid test psi(phi), exact Fourier Cauchy (or periodic
integration by parts against the mean-zero primitive) yields
    |integral (D_q-1) psi| <= (B_q/sqrt(2)+2H) ||psi'||_2.         (6)
All circle integrals and norms here use normalized angular measure.
This controls signed tests of arbitrary amplitude with their actual
derivative cost, and arbitrary independently selected radii.
No finite-jet approximation to F is used.

## 3. Actual logarithmic pressure and a density implication

For F=P exp G and any radius not meeting a zero of P, set
    X(theta)=log |F(r exp(i theta))|², m=integral X,
    Lambda=log E - m,
    X_q(phi)= (1/q) sum_j X((phi+2pi j)/q),
    X^(q)(theta)=X_q(q theta),
    R_q=|integral w(theta)(X(theta)-X^(q)(theta))|.
X is smooth on the chosen circle; Lambda>=0 by log Jensen (equivalently
integral log w<=integral(w-1)=0). From x log x>=x-1 for x>0,
    integral w X - log E = integral w log w >=0.
Exact rotation averaging gives integral w(X^(q)-m)=integral (D_q-1)X_q,
since X_q has mean m and D_q mean one. Applying (6) gives the
same-radius necessary inequality
    Lambda <= (B_q/sqrt(2)+2H) ||X_q'||_2 + R_q.                (7)
The derivative here is with respect to phi, not theta; in terms of the
original angular coordinate its L2 norm is ||(X^(q))'||_2/q.
In the zero-free normalized case F(0)=1, m=0 by the analytic log series.
For finite P there is no need to discard its logarithmic contribution:
(7) uses the actual full symbol, avoiding circles meeting its zeros.

Quantitative consequence: fix K>0, 0<=eta<1, h>=0 with
    beta = sqrt(2)*((1-eta)/K-2h)>0.
For a fixed C and a modulus q>C, if at ANY admissible radius
    Lambda>0, H<=h, R_q<=eta Lambda, ||X_q'||_2<=K Lambda,
then (7) forces B_q>=beta. Consequently at most 10 k/beta² such
moduli exist, regardless of independently chosen radii, even beyond
the comparable band. If at cofinal C there are at least alpha C
such moduli (alpha>0 fixed), then
    limsup_C k(C)/C >= alpha beta²/10 >0.
This is a written conditional route from a precise joint extraction
criterion to the target support conclusion. It is not a claim of the
extraction criterion. More generally (7) quantifies the tradeoff:
small B_q and H require high normalized derivative cost or a large
unprojected pressure R_q. It applies to multimode log pressure with
no finite harmonic cutoff or independent-angle assumption.

## 4. Genuine entire adversaries and limits

Pointwise same-radius recovery from small H is false even for entire
zero-free F. For integers a>=1, q>C, set M=2^(8a) and
    g(z)=(a/M) sum_(l=1)^M z^(lq), F=exp(g).
At r=1, the prefix through C is exactly 1 and H<=E_tail.
On the unit circle |g|<=a, integral |g|²=a²/M. Integrating the exponential
series along the segment from 0 to g gives |exp(g)-1|<=e^a |g|.
So E_tail<=e^(2a) a²/M<=a²/2^(4a) ->0, using 2<e<4 directly from
the series. But every q-grid value at phi=0 is exp(a); thus
    D_q(0)=e^(2a)/(1+E_tail) ->infinity.
This exhibits the difference between pointwise energy and its primitive.
The single low index gives sum_d A_d²=4 p_0 H at the chosen radius,
so even the fixed-radius cross-shift squared charge is small. The maximal
budget need not be small on this particular q. The example falsifies
a pointwise bound tending to zero solely from H, even without a
nontrivial low-low alias. The cross contribution to the L2 primitive has norm at most
(2 sum_d p_0 p_d)^1/2 at that radius, and (5)'s high-high bound remains valid.

Fixed first jet and arbitrarily long exact blank windows can be included.
For C->infinity take G_C=[log(1+z)] through C, F0=exp(G_C), q=C+1,
and work at r=1/2 with the same spike polynomial g(2z). The function
F=F0 exp(g(2z)) agrees with 1+z through C, so F(0)=F'(0)=1 and
indices 2,...,C are blank. On |z|=1/2, F0 converges uniformly to 1+z
by convergence of the log series. The triangle inequality gives
    ||F-(1+z)||_2 <= ||F0-(1+z)||_2 + ||F0||_infty e^a a/sqrt(M).
Take a and C tending to infinity. Actual tail energy tends to zero;
E tends to the energy of 1+z, while D_q(0) diverges because
|F0| is uniformly bounded below on the circle and exp(g(2z))=exp(a)
on the q-grid. These are varying entire functions with a fixed first
jet, not one globally sparse function. Each has nonconstant polynomial
log of some finite degree L, and the exact differential recurrence
n f_n=sum_(j=1)^L j G_j f_(n-j) rules out L consecutive zeros in its
Taylor coefficients: that would force a polynomial, impossible for a
nonconstant zero-free entire polynomial by the fundamental theorem
of algebra. Hence each fixed example has positive lower density.
They are not Fabry counterexamples. Prior #98/#99 already rule out
automatic log-pressure extraction from prescribed finite sparse horizons
on a single function with dense recovery; those limitations persist.
No qualitative occupancy assertion or lower-density substitution is used.

## 5. Verification and next flip

Exact BigInt rational checker executed in tool runtime on exhaustive
binary supports up to degree six plus signed weighted fixtures:
259 nontrivial prefixes, 1,345 cuts, 17,485 each current and directed
variation comparisons, 1,345 each sampled maximal pair, shift and divisor
budgets, 130,351 each correlation decompositions and high-tail comparisons,
84,526 weighted norm comparisons, 32 spike arithmetic controls.
All passed. Replay: node research/cut-maximal-sobolev-517/check.js.
The sampled maxima do not prove the continuum maxima; the directed
variation proof is supplied separately above. The spike checker verifies
rational bounds, not numerical entire-function approximations.

Lean/Lake absent from local PATH. No new Lean declarations, warning-fatal
analytic build, axiom audit or independent kernel replay. Dedicated
exact-head arithmetic CI configured; report its result only after lookup.
No upstream source, comparator, solved status or publication change.

Residual selected gap: show for one hypothetical globally upper-sparse
finite-fiber F that actual log pressure cannot evade (7) on essentially all
good moduli via the residual R_q and/or derivative cost. The modulus exceptional set is radius-independent, and outward
true-tail retreat is no longer required for these weak tests. It remains possible for the active log frequencies
to sit far below the Taylor cutoff (concentrated exponentials), or for
the actual derivative cost to concentrate at high harmonics. These are
open joint extraction problems, not assumptions that may be inserted into
the full theorem.
