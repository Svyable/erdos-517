# Sparse dyadic median runs carry all but finite radial movement

2026-12-19. **WRITTEN same-function obstruction, not a Fabry counterexample.**
Unrestricted Erdős #517 remains open.

## Scan and exact specification

Read canonical AGENTS.md on Svyable/formal-conjectures main (blob
19f84f57875843da5acdab4b03d264e073ba605c), exact
FormalConjectures/ErdosProblems/517.lean (blob
41f277cb76d31a525d257cbb79e27149207ec11a), own main README and PR inventory
through #132, full #132 and #98 proofs. #132 head
4130331bb72ae3d8e6f09379552971c4d9b5ad98 has both exact-head workflows
50560888149 and 50560888206 successful; these do not certify the written
analysis. Base main 7fc62508983f3710b4a150b4ac5e51ad5965a3ca.
Toolchain v4.35.0-rc2. No external search, claims or GRH premise.

Exact FC apex: for HasFabryGaps n, all a_k != 0, and HasSum
(a_k z^(n_k)) (f z) for every complex z, every fiber of f is infinite.
The written reduction in #132 excludes one fixed nonpolynomial entire
F=P exp G with zero upper Taylor-support density. A finite fiber gives
the factorization by removing its finitely many zeros with multiplicity
and integrating the entire logarithmic derivative of the quotient.
The converse is enumeration of the infinite support, with value zero.
Adding/subtracting a constant does not affect upper density.

Backward gaps, ranked: (1) exclude global upper density zero; (2) turn
#132's cofinal good dyadic median cuts and low-log-bandwidth support
transfer into a density contradiction; (3) test whether this can be
done using only sparsity on those cuts and their total radial movement.
The present result falsifies (3), even when the sparse good cuts carry
all but finite total median movement. #98 provides the thin-residue jet
construction, but not the consecutive dyadic runs or summable uncovered
median movement proved here. We rederive the jet construction and the
entire-function estimates. No new certified reduction of the apex.

## Theorem (written)

There is one zero-free nonpolynomial entire F=exp G, F(0)=F'(0)=1,
and disjoint integer intervals I_s=[j_s,j_s+p_s-1], s>=1, with
p_s=floor(j_s^2/8), such that, writing C=2^k, k in I_s,
u_C for the unique half-Taylor-energy log radius, and
A(X)=#{n<=X : [z^n]F != 0}:

* u_(2C)-u_C >= log(2)/k^2 for EVERY k in I_s.
* A(X)/(X+1)<=2^(-s) for EVERY integer X from 2^j_s through
  2^(j_s+p_s). The upper endpoint can be extended to any prescribed
  finite nondecreasing horizon of 2^(j_s+p_s) at each stage.
* sum over k outside the union I_s of (u_(2^(k+1))-u_(2^k)) is finite,
  whereas the sum on the union diverges.
* At each k in I_s the genuine G is uniformly approximated on
  |z|<=exp(u_(2^k)) by its Taylor polynomial of degree <3k^3, with
  error <= O(p_s 2^(-12k)). The corresponding exponential model
  satisfies the all-inner-radii support-transfer bound of #132 with
  the actual support of F.
* F has lower support density zero and upper support density one.
  In particular this is NOT a counterexample to #517.

Thus neither the availability of entire-tail-friendly median cuts, nor
even their accounting for essentially all log-radius movement, can
convert LOCAL support sparsity plus approximate exponential support
transfer into positive density ON those cuts. A proof must charge the
intervening degree recovery even if its total median movement is finite.

## 1. Pure lattice energy median, with explicit error

For t>=1 let w_b=t^b/b!, and q_b=exp(-t)w_b for integers b>=0.
The exponential series gives sum q_b=1, sum b q_b=t and
sum (b-t)^2 q_b=t (shift the factorial twice). Markov gives mass
>=1/2 on b<=ceil(2t). Cauchy then gives sum q_b^2>=1/(16t).
For eta=1/8, the mass on |b-t|>=eta t is <=1/(eta^2 t) by the
second moment. Squaring the sum bounds the sum of squares on that set.
Consequently the normalized squared factorial weights obey

    sum_(|b-t|>=t/8) w_b^2 / sum_b w_b^2 <= 65536/t.             (1)

This is an exact variance estimate, not an independence premise.
It applies to the full infinite positive series, with absolute
convergence and all moments given by the exponential series.

For a nonzero polynomial B of degree L<p and beta>0, put
M=B exp(beta z^p). Each Taylor degree of M has a unique representation
a+pb with 0<=a<=L and b>=0. Its coefficient is B_a beta^b/b!.
At radius r the squared norm factorizes exactly into
(sum_a |B_a|^2 r^(2a))(sum_b (beta r^p)^(2b)/(b!)^2).
Thus any event in b has exactly the normalized weights of (1), even
for complex coefficients of B. No independence hypothesis on F
or on exceptional moduli has been introduced.

Assume p<=C/8. At t=beta r^p=3C/(4p), on |b-t|<t/8 we have
a+pb <= L+(27/32)C<C. At t=5C/(4p), on the same typical set,
a+pb > (35/32)C>C. If 65536/(3C/(4p))<=1/16,
the wrong-side squared energy fractions of M at both radii are <=1/16.

If an entire F on either circle satisfies ||F-M||_2<=||M||_2/8,
orthogonal Taylor projection and the triangle inequality bound its
wrong-side fraction by ((1/4+1/8)/(1-1/8))^2=9/49<1/2.
This transports a median bracket from the exact lattice model to the
actual F, with no finite-jet substitution for the energy.

## 2. One stage: a consecutive run, not an isolated good cut

Fix the earlier polynomial log g with g(0)=0 and earlier locked jet
through D, and a previous protected radius Qprev. Take
R=Qprev exp(2^(-s)), and eps=2^(-s-10). Before choosing j, approximate
exp g by its Taylor section B of degree <=L on |z|<=16R, with
L>=max(D,deg g,1), such that the analytic function
h=log(B/exp g) defined by the log(1+w) series has sup <=eps there.
Indeed exp g is bounded away from zero on this disk and the Taylor
sections converge uniformly; we may require the ratio error <=eps/2.
Also h has order >=L+1. For ANY finite H>=L, its Taylor section h_H
satisfies on |z|<=4R the bounds

    |h_H| <= (4/3)eps,  |h-h_H| <= (4/3)eps (1/4)^(H+1).         (2)

They follow directly from Cauchy coefficient estimates and the
geometric series, independent of the chosen horizon H.

Now choose j arbitrarily large, p=floor(j^2/8), C0=2^j,
beta=(C0/p) R^(-p), Q=2R 2^(1/p). Require p>L, p>=2^s, and
(L+1)/p+(L+1)/C0<=2^(-s), p<=C0/8 and
65536/(3C0/(4p))<=1/16. Require j beyond the preceding interval,
C0>D, and beta Qprev^p<=eps. These are all compatible since
beta Qprev^p=(2^j/p) exp(-p 2^(-s))->0 as j->infinity for this
fixed stage. The parameter order is important: the previous log,
R and L are all fixed before j is chosen.

Choose H>=2^(j+p) as large as the prescribed finite horizon requires.
Set g*=g+h_H+beta z^p. Its exponential jet through H is exactly
that of M=B exp(beta z^p), since h-h_H=O(z^(H+1)).
Every supported n<=H is in the residue box n=a+pb, 0<=a<=L.
Hence for X<=H

    A(X) <= (L+1)(floor(X/p)+1),
    A(X)/(X+1) <= (L+1)/p+(L+1)/(X+1).                         (3)

Next add a polynomial D_s supported on H+1,...,J with J=(s+2)H.
Its coefficients can be chosen successively as small as needed
so that every Taylor coefficient of exp(g*+D_s) from H+1 to J is
nonzero. At degree n the new log coefficient enters affinely with
slope 1, while higher coefficients do not enter; avoid one forbidden
complex number at each step. Choose the sum of monomial sup norms
on Q <=eps. Set g_s=g*+D_s and lock through J.
All earlier locks survive, and the dense block lies AFTER H.

The log increment on Qprev has sup <=4eps by (2) and the choice of
beta and D_s. On Q<=4R, the stage log differs from the analytic
log of M by at most 2eps. We will retain this property for the
final entire F after subsequent stages.

For each integer k from j through j+p inclusive, define C=2^k and
r_C^- = R[(3/4) C/C0]^(1/p),
r_C^+ = R[(5/4) C/C0]^(1/p).
Both lie inside Q. At these circles beta r^p is precisely
3C/(4p) or 5C/(4p), so section 1 bounds the actual median of any
F sufficiently close to M on Q by

    log R + ((k-j)log 2+log(3/4))/p
       < u_C <
    log R + ((k-j)log 2+log(5/4))/p.                            (4)

Subtract the upper bracket at C from the lower bracket at 2C.
For every k=j,...,j+p-1,

    u_(2C)-u_C > log(6/5)/p >= log(2)/k^2,                     (5)

because p<=j^2/8<=k^2/8 and (6/5)^8>2.
The stage carries total movement at least
log 2 - log(5/3)/p. These are consecutive actual dyadic medians,
over a whole fixed-length radial interval, not just one regular
maximum-term cutoff.

## 3. Infinite construction and the summable complement

Start g_0=z, Q_0=1 and lock D=1. Repeat section 2, with j_s
strictly past the previous run and with Q_s=2R_s 2^(1/p_s).
Since Q_s>2Q_(s-1), the disks exhaust the plane. The log increments
are summable on each earlier disk, so g_s converges uniformly on
compacts to an entire G (Cauchy's integral formula passes to the
limit on smaller disks). Later increments on Q_s have sum
<=4 sum_(l>s) eps_l =4eps_s. Consequently on Q_s the final log
differs from the analytic log of M_s by <=6eps_s, and pointwise
|F-M_s|<= (exp(6eps_s)-1)|M_s| <= |M_s|/8.
All medians in (4)-(5) therefore refer to the FINAL entire F.
The estimate is uniform over the full circles. Cauchy's formula
also passes the exact jet locks to the limit; F(0)=F'(0)=1 and
F is nonpolynomial by its arbitrarily late dense blocks.

For such an F, H_C(r)=tail squared energy divided by total
squared energy is strictly increasing from 0 to 1. Cross multiply
high/low odds at two radii: each high-low pair contributes a positive
factor because its degree is larger. Infinite sums converge on
every fixed circle; the limits follow from the constant term at
zero and any supported degree>C at infinity. Thus the median exists
uniquely for all C>=0, is nondecreasing in C, and tends to infinity
as C grows (at each fixed radius the actual tail tends to zero).

The complement of the runs consists of an initial finite set and
gaps between runs. Each gap's entire median movement telescopes
to u_(2^j_(s+1))-u_(2^(j_s+p_s)). By (4) and
R_(s+1)=Q_s exp(2^(-(s+1))), this nonnegative difference is bounded by

    2^(-(s+1)) + [log 2+log(4/3)]/p_s
                    + log(5/4)/p_(s+1).                      (6)

Since p_s>=2^s, the sum of (6) is finite. By (5) and the endpoint
bound each run carries movement >=log 2-log(5/3)/p_s, so the
movement on the union is infinite. In particular the complement
has asymptotically zero fraction of cumulative median movement.
Dense degree recovery can occur wholly between these runs despite
this finite movement budget. Equation (3) gives the advertised
support bound through H_s; at J_s the support fraction is at least
(J_s-H_s)/(J_s+1)->1. The lower density is zero, upper density one.

## 4. Absolute logarithm bandwidth and genuine support transfer

For completeness, the actual G on each stage has the low-bandwidth
property without invoking an unproved #132 dependency. On Q_s,
G-(g+beta z^p) is bounded by (4/3)eps_s+eps_s+4eps_s<7eps_s,
from (2), the dense perturbation, and all later perturbations.
The subtracted polynomial has degree <=p. For r<=exp(u_C),
C=2^k and j<=k<=j+p, the ratio r/Q_s is at most (5/8)^(1/p)
by (4). Put x=(5/8)^(1/p). Since 1-x^p<=(p)(1-x),
1-x>=3/(8p). Since p<=k^2/8 and (5/8)^2<1/2,

    x^(3k^3) <= (5/8)^(24k) <= 2^(-12k).
    sup_(|z|<=r) |G-G_{<3k^3}|
       <= 7eps_s x^(3k^3)/(1-x)
       <= (56/3)eps_s p 2^(-12k).                             (7)

Use Cauchy estimates on the actual entire log remainder and sum the
infinite geometric tail. This is stronger than the absolute accuracy
needed for #132 on these cuts. For T=exp(G_{<3k^3}), the relative
difference T/F-1 is bounded on the disk by exp(error)-1. Parseval
on every inner radius r therefore yields

    sum_(n notin supp F) |[z^n]T|^2 r^(2n)
       <= (exp(error)-1)^2 sum_n |[z^n]F|^2 r^(2n).

This uses the same exact actual support, the same polynomial log,
and the full infinite energies, simultaneously across inner radii.
The finite horizon H_s may have been prescribed before the stage
construction, however fast it grows. No infinite horizon at a single
stage is claimed.

## 5. Verification and remaining target

Exact finite controls in check.js replay the factorial-moment
identities via binomial analogues, unique radix energy factorization
including signed coefficients, median bracket constants, dyadic
movement and log-tail inequalities, and exact exp/log coefficient
locks and post-horizon recovery. These are finite arithmetic
regressions only. No Lean/Lake in local PATH; no analytic Lean
declaration, transitive axiom audit, or kernel replay claimed.
Dedicated exact-head arithmetic CI is separate from the analytic
proof. See actual workflow status before making CI claims.

The residual target is stronger than forcing density on the good
median cuts or charging a fixed amount of radial movement to every
dense recovery. One must exploit global upper sparsity across the
rapid degree jumps themselves, e.g. a quantitative cost on repairing
a residue box into the next thin residue box without any dense block.
The explicit dense recovery here is voluntary; this construction
does not prove that dense recovery is necessary in general, or that
it can be omitted while keeping global upper density zero.
No solution, external submission, novelty claim, merge or status
change.
