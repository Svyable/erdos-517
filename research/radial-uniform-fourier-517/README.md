# Uniform-in-radius Fourier defect and the logarithmic sampling wall

Status: WRITTEN unconditional finite theorem and exact computational regression;
core Lean candidate separately gated, not certified at authoring time.
No resolution of unrestricted Erdős #517, no priority claim or submission.

## Scan / spec / concentrate

Read canonical AGENTS.md on main (blob 0e9ed03d43828254182649b4f99e02c3832305dd).
Exact source FormalConjectures/ErdosProblems/517.lean at main, blob
41f277cb76d31a525d257cbb79e27149207ec11a: for strictly increasing n_k with
n_k/k -> infinity, nonzero a_k, and HasSum of a_k z^n_k at every z, each
complex fiber is infinite. Do not replace this by a finite-order or Fejer
variant. Own base main 5cf834053745f20239324e5d5ca9f10b33d66ce3,
Challenge.lean blob a8f5f31c4ca8ac8cf3e0569374ecec127e31af83 (variant only).
No change to that file or PR #27.

Backward skeleton: finite fiber -> nonpolynomial F=P exp G -> positive
upper Taylor-support density (open); try to get an analytic defect
in root/logarithmic-derivative moments -> transport that defect to
a positive fraction of Fourier sampling moduli -> support lower bound.
The existing finite Fourier theorem #38 (head a662c867b2ae427f75f255c53b4096d7e783d7b6)
gives a sharp average defect for *one fixed radius*. That does not a priori
control moduli-dependent adaptive radii or extrema chosen after seeing the
modulus. The following closes that quantifier gap, and then tests the
analytic bridge to Jensen/logarithmic means. Read the main
RECIPROCAL-REFLECTION-DEFECT.md (485fcb025aad2e747b06954cb9c93c6b7ea4b2fa),
DYADIC-ANNULUS-WALL.md (089160278382342ca7e1c18215ab69b8eed60241),
BOREL-RESIDUE-RIGIDITY.md (ec5b3738e08d0c2134e2db64a023bf2464e49da3),
and live #38, #18, and recently closed #36--40 summaries.
No external search, Borel independence, or GRH assumption used.
The branch is independent of #38; no transfer of its proof status.

## Theorem: a single large set of moduli works at every radius and phase

Let T(z)=sum_(i=0)^N c_i z^i be any nonzero complex polynomial of
degree <= N, N>=1, with k nonzero coefficients. Define

    E(r)=sum_i |c_i|^2 r^(2i), r>0,
    A_q(r,theta)=(1/q) sum_(l=0)^(q-1) |T(r exp(i(theta+2pi l/q)))|^2,
    D_q=sup_(r>0, theta real) |A_q(r,theta)/E(r)-1|.

For Q={q integer:N/2<q<=N}, we prove

    0 <= D_q <= 1,
    sum_(q in Q) D_q <= 2k,
    sum_(q in Q) D_q^2 <= 2k.

Consequently the fraction of moduli with D_q>epsilon (epsilon>0) is
at most min(1,4k/(epsilon N)). In particular, for *every* sequence of
Fabry-density prefixes k(N)/N -> 0, all but o(N) moduli have arbitrarily
small relative error uniformly over the entire positive radius axis and
all phases. One may choose r and theta independently after seeing q.
No random variables or independence assumptions enter.

### Proof

The finite geometric sum (roots-of-unity filter) gives exactly
A_q-E = 2 Re sum_(j-i=q) c_j conjugate(c_i) r^(i+j) exp(i q theta).
Indeed every positive multiple of q other than q exceeds N.
Thus for w_i(r)=|c_i|r^i,

    |A_q/E-1| <= H_q(r) := 2 sum_(j-i=q) w_i(r)w_j(r)/E(r).

Each modulus q>N/2 has a matching of pairs: no vertex can be both
a lower and an upper endpoint (otherwise two q-sized gaps fit inside
[0,N]), and each endpoint has at most one partner of the other type.
By 2uv<=u^2+v^2, 0<=H_q<=1, proving D_q<=1.

The key new step is a *uniform radial envelope*, not integrating an
estimate with a hidden radius-dependent exceptional set.

Partition the indices [0,N] into four groups by the quarter intervals:

    I0=[0,N/4], I1=(N/4,N/2],
    I2=(N/2,3N/4], I3=(3N/4,N].

Write k_a for the number of supported indices in I_a. A pair j-i>N/2
can only have group type (0,2), (0,3), or (1,3). For any such type
(A,B), every i in A, j in B, a in A and b in B obey

    2a <= i+j <= 2b.

This follows from the displayed quarter endpoints (and holds whether
or not the particular pair's gap exceeds N/2). The lower and upper
groups have disjoint ordered supports. Empty groups contribute nothing.

For a nonempty supported group pair, write E_A(r)=sum_(i in A)w_i(r)^2
and E_B(r) similarly. There exists r0>0 such that E_A(r0)=E_B(r0)=e>0:
as r->0 the ratio E_B/E_A tends to zero by the strictly larger minimum
exponent in B; as r->infinity it tends to infinity by the strictly
larger maximum exponent in B. Both sums are positive and continuous.

For t=r/r0>=1, the exponent inequality yields
E_B(r)=sum_(b in B)w_b(r0)^2 t^(2b) >= e*t^(i+j).
For 0<t<=1, the other exponent inequality yields the same lower bound
for E_A(r). Thus at *every* r>0,

    2w_i(r)w_j(r)/E(r) <= 2 w_i(r0)w_j(r0)/e.

The same r0 works for all pairs in this group type, not only a single
modulus. For each q, sum the right-hand envelopes over its pairs.
Then sum over q: every pair appears at most once. Dropping the
long-gap restriction gives for the group pair a total bound

    (2/e)(sum_(i in A)w_i(r0))(sum_(j in B)w_j(r0))
       <= 2 sqrt(k_A k_B) <= k_A+k_B,

where the first inequality is Cauchy-Schwarz on the two finite groups.
Now sum over the three allowed types to obtain
k_0+k_2 + k_0+k_3 + k_1+k_3 <= 2k.
Since H_q(r) is bounded above by the sum of its three fixed envelopes
for all r, sum_q sup_r H_q(r) <= 2k. This proves the asserted first
moment. The second moment follows from D_q^2<=D_q. Markov counting
and |Q|=ceil(N/2) give the fraction bound. This is a genuine uniform
statement; taking the supremum before summing is justified by the
fixed group crossover radii, not by interchanging a sum with a sup.

### Reflection and finite families

For padded reversal T*(z)=z^N conjugate(T(1/conjugate(z))),
the normalized envelope at r is exactly the envelope for T at 1/r
(pair reversal i -> N-i). Normalized sample energies transform by
r^(2N) and phase-preserving reversal, so the same good moduli work
for the reverse. Multiplying coefficients by arbitrary fixed weights,
e.g. by i^j for an Euler derivative, gives another polynomial on at
most the same support. A union bound for any fixed finite family of
such weighted sections gives simultaneous uniform sampling on all
but o(N) moduli under k=o(N). If the family size grows with N, its
sum of support counts divided by N must still tend to zero; no claim
for arbitrarily many weights or simultaneously all nested cutoffs.

## Sharp null: quadratic sampling cannot be transported into Jensen means

The most useful attempted analytic bridge is false even with exact
quadratic sampling and no zeros in the open evaluation disk.

For N>=3 set T_N(z)=1-z^N, the exact degree-N Taylor section of the
zero-free entire exp(-z^N). For every integer N/2<q<N, the two
exponents are distinct modulo q. Therefore A_q(r,theta)=E(r) for
every r and theta (D_q=0).

For 0<r<1 put x=r^N. The continuous circle mean of log|T_N| is zero:
expand log(1-z^N)=-sum_(m>=1) z^(Nm)/m on the circle, uniformly
absolutely for each r<1, and integrate real parts term by term.
There are no zeros in |z|<=r. In contrast at phase theta=0 the
discrete logarithmic mean is exactly

    L_q(r) = (g/q) log(1-x^(q/g)),    g=gcd(N,q).

Indeed the numbers exp(2pi i N l/q) run over all (q/g)-th roots of
unity, each g times. Their product factors satisfy
prod_l (1-x exp(2pi i N l/q))=(1-x^(q/g))^g.
The expression tends to minus infinity as r approaches 1 from below.
For any finite M>0, one radius r<1 suffices simultaneously for all
q in the displayed range (finite family), with L_q(r)<-M while all
quadratic defects remain exactly zero. An explicit choice for
M=B log 2, B positive integer: take x=1-2^(-L), L=B N+ceil(log2(N))+2.
Since 1-x^s <= s(1-x), the cyclic product is <2^(-B q).
Thus even an exact, all-radius, all-phase Parseval isometry on
these moduli cannot by itself give an error bound on sampled log
means, including their mean or second moment over the moduli.

This uses actual Taylor sections of zero-free entire functions, but
exp(-z^N) for fixed N has positive Taylor-support density 1/N.
It is **not** a Fabry counterexample. N varies in this obstruction.
The earlier nested zero-free constructions in main give cofinally
sparse sections of a single function; the uniform theorem applies
to their sections too, without controlling their dense repair blocks.
No claim that log sampling of the full entire F behaves like that
of its sections at adaptively growing radii.

## Verification and residual

Run python3 research/radial-uniform-fourier-517/check.py and
python3 -O research/radial-uniform-fourier-517/check.py.
Actual local results in each mode: 640 seeded rational prefix cases,
4 explicit controls, 198 exact cyclic-product log-null checks.
Rational radius grid tests use integer magnitudes, arbitrary signs,
sharp matching, monomial, extreme coefficient crossover and padded
reversal checks; they test only a finite grid, not the theorem.
No floating-point log comparisons. Written proof supplies continuum
supremum and uniform log-null quantifiers.

Lean candidate QuarterEnvelope.lean checks only the finite integer
quarter classification and exponent-order lemmas, not the analytic
or Cauchy-Schwarz argument. Local Lean/Lake unavailable; exact-head
warning-as-error and named transitive-axiom CI gate included.
Do not label it certified without a receipt.

The next flip is an analytic input beyond quadratic Fourier energy:
use true section logarithmic derivative/reciprocal-root moments to
control small values or enforce a *relative* approximation on the
adaptive radius before transferring logarithmic means. A uniform
return bound from qualitative residue occupancy is not assumed.
The original all-cutoff support-density rigidity remains OPEN.
