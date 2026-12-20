# Dyadic median gaps force low logarithmic bandwidth

2026-12-19. **WRITTEN supporting theorem and global obstruction.** The
unrestricted Erdős #517 remains open. This is not a certified reduction or
an analytic Lean theorem.

## Scan and specification

Read the canonical Svyable/formal-conjectures AGENTS.md on main, blob
19f84f57875843da5acdab4b03d264e073ba605c, and
FormalConjectures/ErdosProblems/517.lean on main, blob
41f277cb76d31a525d257cbb79e27149207ec11a, before proof construction.
Base research main 7fc62508983f3710b4a150b4ac5e51ad5965a3ca, toolchain
v4.35.0-rc2. Read own README, recent PRs, full #131 note at
d926c447d90c3532fa6a33f0af5f4d46c68e8ab6, and #72/#73/#108/#125
metadata; own-repository searches for median/quantile and bandwidth work
did not locate this dyadic escape argument. Both #131 exact-head workflows
50555519895 and 50555519888 completed successfully. Their green results
do not certify its written analytic theorem. Independent branch from main;
does not edit #130/#131. No external sources, GRH assumptions or priority
claim.

Exact FC apex: for HasFabryGaps n, all a_k != 0, HasSum (a_k z^(n_k))
(f z) for every complex z, and every complex w, the set {z : f z = w}
is infinite. Strict increase and n_k/k -> infinity mean zero upper
Taylor-support density. Normal convergence on smaller disks follows
from term boundedness at larger radii and n_k >= k. A finite fiber gives
F=f-w=P exp G by removing all zeros with multiplicity and integrating
the entire logarithmic derivative of the zero-free quotient (integrate
its entire Taylor series). Conversely a nonpolynomial F=P exp G with
zero upper density yields a counterexample by enumerating its infinite
support and taking w=0. Changing the constant coefficient has no effect
on upper density. This is the existing written reduction, not a newly
certified Lean equivalence.

Backward gap list:
1. Exclude one fixed nonpolynomial finite-fiber F with zero upper density.
2. Force log pressure incompatible with globally sparse actual Taylor
   support at a cofinal collection of cutoffs (open).
3. #131's joint extraction needs a positive projected log-pressure
   fraction for many q>C with H_C small, and controlled test cost (open).
4. Selected attack: transport that pressure across successive dyadic
   energy medians without independence or prescribed-radius assumptions.
   Determine whether a cofinal sequence of actual-tail-friendly cuts
   can itself guarantee high-modulus log pressure.
5. Prove an unconditional median escape and genuine entire log-tail
   theorem below. The answer to step 4 is negative. The remaining route
   must handle low-frequency pressure or exceptional fast median jumps.

## 1. Energy medians and their unavoidable escape

Let F(z)=P(z) exp G(z)=sum a_n z^n be nonpolynomial, P nonzero polynomial,
G entire, with D=deg P, leading coefficient p, and all roots of P of
modulus <=rho (rho=0 for a constant polynomial). For r=e^u>0 write

    E(r)=sum |a_n|^2 r^(2n),
    H_C(r)=sum_(n>C) |a_n|^2 r^(2n)/E(r).

For C at least the first supported index there are both low and high
nonzero terms. H_C(e^u) is continuous and strictly increasing in u.
For two increasing radii, cross-multiplying the high/low odds gives
a sum of strictly positive terms indexed by i<=C<k, since (R/r)^(2k)
exceeds (R/r)^(2i). Normal convergence makes all sums finite at each
radius and justifies the passage from finite positive sums. H_C tends
to 0 at r->0 and to 1 at r->infinity (a single supported degree >C
eventually dominates the whole finite prefix). Define u_C uniquely by

    H_C(exp u_C)=1/2.

u_C is nondecreasing in C because H_C decreases in C. Moreover
u_C -> infinity: at every fixed radius the true Taylor tail tends
to zero, so eventually that radius is below the median. All medians
refer to the actual entire series, never to a finite Taylor jet.

Let j>=1, C=2^j, delta_j=(log 2)/j^2, L_j=3j^3. Then infinitely many j
satisfy

    u_(2C)-u_C >= delta_j.                                      (1)

Otherwise the telescoping median increments would have finite sum
(the sum of 1/j^2 is finite, by 1/j^2 <= 1/(j(j-1)) for j>=2),
contradicting u_C -> infinity. In fact the sum of increments over
indices satisfying (1) is infinite, since the other increments have
finite sum. This is a deterministic transport of the exceptional
scales, not an independence or return-time assertion. More generally
any prescribed positive summable delta_j yields the same conclusion.

## 2. Actual outer energy controls the complex log coefficients

Write G(z)=sum g_n z^n. On circles r>rho define X=log|F|^2,
m(r)=log|p|^2+2D log r and Lambda(r)=log E(r)-m(r). The power series
for log(1-alpha/z) at each root alpha gives mean m(r); for n>=1
the positive Fourier coefficient is exactly

    Xhat_r(n)=g_n r^n - (1/(n r^n)) sum_alpha conj(alpha)^n,       (2)

where roots are counted with multiplicity. All Fourier integrals use
normalized angular measure. Parseval gives integral exp X=E(r).
For Y=X-m, its mean is zero, so the tangent inequality for log gives

    integral |Y| = 2 integral Y_+
        <= 2 integral log(1+exp Y)
        <= 2 log(1+exp Lambda) <= 2(Lambda+log 2).               (3)

The last step uses Lambda>=0, from the same tangent inequality applied
to exp Y. Therefore every nonconstant Fourier coefficient satisfies
|Xhat_r(n)|<=2(Lambda(r)+log 2). In particular for R>r>rho,

    |g_n| r^n <= [2(Lambda(R)+log 2)+(D/n)(rho/R)^n] (r/R)^n,
    |Xhat_r(n)| <= 2(Lambda(R)+log 2)(r/R)^n
                        +(2D/n)(rho/r)^n.                     (4)

The finite polynomial correction is retained; no assumption about
angular signs or independent modes.

Choose r0>=1, r0>rho, r0>=2rho, with Lambda(r)>=1 for r>=r0.
This exists since a nonzero Taylor coefficient above degree D gives
Lambda(r)>=constant+2(n-D)log r. At a dyadic cut satisfying (1),
take ANY r>=r0 with H_C(r)<=1/2, and set R=r exp(delta_j). We have
log r<=u_C, so log R<=u_(2C) and H_(2C)(R)<=1/2. The actual outer
prefix through 2C thus has at least half the energy. Retreating its
terms gives

    E(r) >= (1/2) exp(-4C delta_j) E(R),
    Lambda(R) <= Lambda(r)+4C delta_j+log 2.                    (5)

(The dropped term -2D delta_j is nonpositive.) This outer-tail
condition is automatic at every eligible r on these cuts, not
assumed to occur at independently chosen pressure radii.

Group the integers n>=L_j into consecutive blocks of j^2 terms.
In block k>=0, (r/R)^n=2^(-n/j^2)<=2^(-3j-k). Consequently

    sum_(n>=L_j) (r/R)^n <= 2j^2 C^(-3).                        (6)

The bound holds for the infinite tail by summing the geometric
majorant. Combining (4)-(6), and rho/r<=1/2, yields

    2 sum_(n>=L_j) |Xhat_r(n)| / Lambda(r)
       <= (24j^2+32C)/C^3 + (8D/L_j) 2^(-L_j) =: epsilon_j.     (7)

Here Lambda>=1 and delta_j<=1/j^2. This is a uniform bound over all
eligible radii on the same cut. epsilon_j -> 0. It controls the
entire high-frequency log tail in sup norm, not just a single
harmonic or a finite-jet approximation.

## 3. The projected-pressure route has globally dead scales

Put w=|F|^2/E, and for q>=1 let X^(q) be the average of X over its
q rotations (the projection onto multiples of q). It has mean m.
For every q>=L_j the centered projection contains only frequencies
of absolute value >=L_j. Thus at every radius allowed in (7),

    |integral w (X^(q)-m)| / Lambda <= epsilon_j.                 (8)

This uses integral w=1 and the full absolute Fourier tail, so it
also applies to arbitrarily concentrated w. In particular it
holds simultaneously for all comparable q>C at large j, since
L_j<C eventually. No derivative test cost or modulus-dependent
radius selection survives this bound.

For comparison with #131, entropy gives integral w(X-m)>=Lambda:
integral w log w>=0 follows directly from t log t>=t-1.
If its residual R_q=|integral w(X-X^(q))| satisfies
R_q<=eta Lambda for any fixed eta<1, then

    integral w(X^(q)-m) >= (1-eta) Lambda.

Equations (7)-(8) rule this out on EVERY sufficiently large cut
satisfying (1), for ALL q>=L_j and ALL r>=r0 with H_C(r)<=1/2.
Thus any fixed finite-fiber F has infinitely many completely
pressure-dead dyadic cuts. They carry an infinite total amount
of median radial movement. Conversely for fixed eta<1 the
sufficiently large dyadic cuts having even ONE such high-mode
pressure event must have increment <delta_j; their increments
have finite sum. This is stronger than a varying-function
blank-window objection. It does not exclude events on another
cofinal sequence of fast-jump cuts and is not a Fabry counterexample.
The result uses no density hypothesis at all, so sparsity alone
cannot be replaced by an assertion of pressure on arbitrary
cofinal tail-friendly cuts.

## 4. Absolute complex-log approximation and support transfer

The normalization in (7) is not needed to approximate G itself.
A fixed F admits a uniform growth bound at its half-energy cuts.
For R>=r0 with H_(2C)(R)<=1/2,

    E(R)<=2 E(1) R^(4C),
    Lambda(R)<=K0+4C log R                                    (9)

with a fixed K0 enlarged to be positive. Since F is nonpolynomial,
G is nonconstant; choose any fixed s>=1 with g_s!=0. By (2)-(3),

    |g_s| R^s <= 2(Lambda(R)+log 2)+D/s.

For u=log R>=1, (9) then gives e^(s u)<=K(C+1)u with K fixed
depending on F. From u<=2 exp(u/2) (the exponential series)
and s>=1 it follows u<=2 log(2K(C+1)); u<1 is harmless.
Thus uniformly at these cuts

    Lambda(R)=O_F(C log(C+1)).

Using (4) for g_n and (6) proves

    sup_(|z|<=r) |G(z)-sum_(n<L_j) g_n z^n|
        <= 2j^2 C^(-3) [2(Lambda(R)+log 2)+D]
        = O_F(j^3/C^2) -> 0.                                  (10)

In particular take r=exp u_C at the cofinal cuts (1), eventually
r>=r0. One polynomial Q_j=sum_(n<L_j) g_n z^n of degree less
than 3(log_2 C)^3 approximates the entire logarithm on that
whole disk with absolute error e_j=O_F(j^3/C^2), not merely
relative log error on a circle. The analytic quotient
T_j/F=exp(Q_j-G), T_j=P exp Q_j, extends through zeros of P
and differs from 1 by at most exp(e_j)-1 on the disk
(by the power series for exp).

Writing T_j=sum t_(j,n) z^n and S={n:a_n!=0}, for EVERY
0<r<=exp u_C, Parseval yields the genuine support-transfer inequality

    sum_(n notin S) |t_(j,n)|^2 r^(2n)
        <= sum_n |t_(j,n)-a_n|^2 r^(2n)
        <= (exp(e_j)-1)^2 E(r).                                (11)

The same T_j and S work for all these radii. This is a finite-order
model with controlled degree and a true infinite tail, not a claim
that approximate support equality is exact. A larger constant in
L_j gives arbitrary fixed inverse-power accuracy. In particular
the next attack can use one low-degree model across all radii and
try to disprove (11) for one globally sparse S with the exact
coefficient lock a_n=0 off S. A single-radius energy concentration
argument is inadequate; it would not control the union of the
moving energy windows. Nor does the degree-dependent gap bound
for an exponential polynomial give a positive fixed upper density.

## 5. Adversaries and verification

For a genuine zero-free family take F(z)=exp(4 z^d), C=2^j,
d=2^(j-4), j>=20, and r=1. Then q=d>=L_j, Lambda>=log 17>1.
Only multiples of d are supported; every blank window between
consecutive support indices has length d-1. The squared Taylor
weights at r=1 are w_k=16^k/(k!)^2. The prefix through C=16d
has energy >=17. At k=17, w_17<1 since 4^17<17!;
for k>=17 the successive ratio is <=16/18^2<1/16.
The infinite tail is <16/15, hence H_C<1/2. But the full
centered log is a single q harmonic, so its q projection
is identical and the normalized pressure is >=1 by entropy.
These examples therefore cannot satisfy (1) at their chosen
cuts once epsilon_j<1. This tests both the concentrated
energy regime and arbitrarily long exact blanks, and shows
the median condition cannot be dropped universally. Each
fixed example has positive density 1/d and is not a Fabry
counterexample. The cofinal escape theorem is for a fixed F,
not a sequence of independently chosen examples.

Exact BigInt regression executed in tool runtime:
53,550 odds comparisons, 30,266 energy retreat comparisons,
21,420 monotonic cut checks, 1,920 geometric block comparisons,
79 telescoping summability checks, 63 concentrated family
arithmetic checks. All passed. Replay:
node research/dyadic-median-log-bandwidth-517/check.js.
These are exact finite algebra controls, not a substitute for
the infinite analytic proofs above. No Lean/Lake in local PATH;
no analytic declarations added, no warning-fatal analytic build,
transitive axiom audit or kernel replay claimed. Dedicated
arithmetic workflow configured; its exact-head status must be
looked up separately.

Residual target: prove that for one fixed nonpolynomial finite-fiber
F of globally zero upper support density, the uniform
model-support transfer (11) is impossible on the cofinal dyadic
median-escape scales, or derive a quantitative positive upper
density from the fast-jump scales instead. This requires a shared
low-frequency mechanism, not another assumption of cofinal
high-modulus pressure. The original theorem is unsolved.
No publication, external correspondence, merge or novelty claim.
