# Local Euler projectors for Fabry support

Research attack, 2026-12-08. Written proof only; not a kernel receipt, priority claim, or solution of unrestricted Erdős #517. This is a different analytic lane from the existing rank, Mahler, Hankel and finite-rotation arguments. The external [Jordan receipt](https://conjectures.io/results/aadf8628-bd7f-4665-b75b-91f841128c5c) is still in review; the public result page does not expose the proof source. No independent replay is claimed.

## 1. Exact local recovery theorem

Let S be an infinite subset of the positive integers with A(t)=#(S intersect [1,t])=o(t). Let F(z)=b_0+sum_{n in S} b_n z^n be any entire function, allowing zero coefficients on S. Put H(w)=F(exp w) and D=d/dw.

For every n in S union {0} there is an entire symbol L_n with
    L_n(m) = 1 if m=n and 0 otherwise, for m in S union {0}.
Moreover, for every epsilon>0 there is C_epsilon independent of n such that
    |L_n(xi)| <= C_epsilon exp(epsilon n + epsilon |xi|).                 (1)

Writing L_n(xi)=sum_{j>=0} c_(n,j) xi^j, the infinite differential series is absolutely convergent and gives
    b_n exp(nw) = L_n(D) H(w) = sum_{j>=0} c_(n,j) H^(j)(w).             (2)

This gives a local coefficient extraction formula: it is evaluated from the germ at any nonzero point of F, not from the full Taylor circle or a finite rotation orbit.

### Construction and uniform estimate

Define
    Q(xi) = prod_{m in S} (1-xi^2/m^2).
The product converges locally uniformly since sum 1/m^2 converges; it vanishes exactly at +/-S. For t>=0 let U(t)=prod_{m in S}(1+t^2/m^2). The nonnegative sum of logs has the integral identity (Tonelli, integrate each term from m to infinity)
    log U(t) = integral_0^infty [2 t^2 A(x)/(x(x^2+t^2))] dx.
For any a>0 choose X with A(x)<=a x for x>=X. The contribution on [1,X] is bounded independently of t by integral_1^X 2 A(x)/x dx. The tail is at most pi a t, by the elementary integral of 1/(x^2+t^2). Thus log U(t)=o(t) as t->infinity. In particular U(t)<=C_epsilon exp(epsilon t) for every epsilon>0.

For n>0 in S put
    B_n = prod_{m in S, m!=n}(1-n^2/m^2),
    L_n(xi) = (xi/n) prod_{m in S, m!=n}(1-xi^2/m^2)/B_n,
and put L_0=Q. These are entire, B_n is nonzero (the finite factors are nonzero and the tail product converges to a nonzero number), and the interpolation identity holds, including at zero.

The key uniform estimate is log^+(1/|B_n|)=o(n). Bound the sum of negative logs of its individual factors:
* m<=n/2: absolute factor >=3, so there is no negative log.
* m>=2n: -log(1-n^2/m^2)<=2n^2/m^2. By dyadic summation, for n large with A(x)<=a x for all x>=2n,
      n^2 sum_{m>=2n,m in S} m^(-2)
      <= n^2 sum_{j>=1} A(2^(j+1)n)/(2^j n)^2 <= 2 a n.
  Since a is arbitrary this part is o(n).
* n/2<m<2n, m!=n: the absolute factor is >=|m-n|/(2n). Let k be the number of these m. Then k<=A(2n)=o(n). At most two m have any given positive distance from n. In increasing order the j-th distance is >=j/2. Therefore the sum of negative logs is <=sum_{j=1}^k log(4n/j) <= k log(4 e n/k) = o(n), with zero understood for k=0.

This proves the denominator estimate. The numerator modulus is bounded by |xi| U(|xi|)/n. Absorb the polynomial factor into exp(epsilon |xi|) and use the denominator estimate with a smaller epsilon. After enlarging the constant for finitely many small n, this proves (1), also for n=0.

### Differential operator convergence

Fix any delta>0 and any eta>0. Choose epsilon>0 with epsilon<=eta and e epsilon/delta<=1/2. Cauchy's coefficient estimate for L_n on the radius j/epsilon for j>=1 gives
    |c_(n,j)| <= C_epsilon exp(epsilon n) (e epsilon/j)^j.
Using j!<=j^j, the same bound in factorial form is
    |c_(n,j)| j! <= C_epsilon exp(epsilon n) (e epsilon)^j.
It holds also at j=0 by evaluation at zero. Cauchy's derivative estimate for an entire H gives
    |H^(j)(w)| <= j! delta^(-j) max_{|u|<=delta}|H(w+u)|.
Hence the operator converges absolutely and has the uniform bound
    |L_n(D)H(w)| <= 2 C_epsilon exp(eta n) max_{|u|<=delta}|H(w+u)|.       (3)
It is continuous for uniform convergence on that disk. The exponential monomial exp(mw) is an eigenfunction with eigenvalue L_n(m) by absolute convergence of the symbol. The Taylor sections of F(exp w) converge uniformly on every compact w-disk. Apply the operator to those sections and pass to the limit by (3), proving (2). No growth restriction on F or H is used.

## 2. Uniform local growth comparison

For each delta, eta>0 there is K(S,delta,eta)<infinity such that, for every entire F supported in S union {0}, r>0 and real theta,
    M_F(r exp(-2 eta))
      <= K(S,delta,eta) max_{|u|<=delta}|F(r exp(i theta+u))|.           (4)

Indeed apply (2)-(3) with w=log r+i theta, multiply by exp(-2 eta n), and sum over n in S union {0}. The resulting geometric series is bounded by sum_{n>=0}exp(-eta n). The triangle inequality bounds M_F at the smaller radius by this sum. The constant is independent of the coefficients of F, r, and theta. This is stronger than merely detecting a large coefficient along some angle; the radius loss can be chosen arbitrarily small while the local observation disk remains fixed.

For any fixed c>0 choose delta>0 with exp(delta)-1<=c. The logarithmic disk in (4) is contained in |z-z0|<=c|z0| for z0=r exp(i theta). In particular, for any fixed eta>0,
    max_{|z-z0|<=c|z0|}|F(z)| >= K^(-1) M_F(|z0| exp(-2 eta)).         (5)
For transcendental F the right-hand side grows faster than every fixed power of |z0|, by Cauchy's estimate at any fixed supported degree of sufficiently large size.

Consequences for #517:
* For every polynomial p, the same assertion applies to F=f-p after adjoining finitely many positive degrees to S. It is still transcendental. Thus a set on which |f-p| is bounded by any fixed power of |z| cannot contain relative disks of any fixed positive radius fraction at arbitrarily large |z| (for radius fraction >=1, use a smaller subdisk).
* A hypothetical exceptional value w must have all its bounded sublevel components asymptotically thin in this precise disk sense. In particular, an unbounded fixed-width sector of fixed opening on which |f-w| is bounded is impossible. This assertion alone does not rule out thin asymptotic tracts, nor does it establish a new historical value-distribution theorem.

## 3. Exact minimal-type annihilator reformulation

For H=F(exp w) the symbol xi Q(xi) is nonzero and of minimal exponential type: for every epsilon>0 its modulus is O_epsilon(exp(epsilon|xi|)). The differential series annihilates H by the same argument as in section 1, since all its eigenvalues on the support (including zero) vanish.

Conversely, suppose F is transcendental entire and some nonzero minimal-exponential-type entire symbol L annihilates F(exp w) through its infinite differential series. The convergence argument above applies to a single L, and termwise extraction gives
    0=L(D)H(w)=sum_{m>=0} b_m L(m) exp(mw).
For instance equality follows by continuity on Taylor sections; the displayed series converges on compact sets because L(m)=O(exp(m)) and F is entire. Setting z=exp w and using uniqueness of Taylor coefficients gives b_m L(m)=0 for every m. A nonzero minimal-type entire L has o(t) zeros in |xi|<=t counted with multiplicity. To see this, remove any zero at the origin and apply Jensen on |xi|=2t: each zero in |xi|<=t contributes at least log 2, while log maximum modulus on radius 2t is o(t). Hence the positive Taylor support of F has density zero.

Therefore the full Erdős #517 question is equivalent to:
    For nonzero polynomial P and nonconstant entire G, the function
    H(w)=P(exp w) exp(G(exp w))
    admits no nonzero minimal-exponential-type entire annihilator L(D).

Both directions use finite-zero factorization and subtraction of a constant, as in the standard support-density reduction. An entire P exp G is transcendental when G is nonconstant: otherwise its quotient by P would be a rational zero-free entire function and hence constant. This equivalent target is an infinite-order, constant-coefficient differential equation, rather than a finite recurrence. The exact annihilator can be represented as a continuous functional on germs at w, with arbitrarily small Cauchy disk. The local recovery theorem gives more than existence of one annihilator: it gives uniformly controlled cardinal projectors for the whole support.

## 4. Critical barrier

There is no justification here for upgrading the local-growth comparison to infinitely many zeros. A candidate finite-zero function can have narrow oscillating tracts, and local sup bounds are not lower bounds on pointwise modulus. The Borel independence theorem for finite sums of exponentials does not imply independence for arbitrary continuous functionals on germs; taking a limit of finite identities is insufficient. The oscillating-density construction of [Cinna Davis](https://itsdavis.com/solved-conjectures/docs/fejer-polya-density-obstruction/) rules out replacing upper density by lower density in section 3.

The next mathematical step is to use the annihilator plus the zero-factorization to obtain a contradiction for arbitrary G (or to demonstrate that a proposed strengthening of (4) is false). Neither spectral synthesis nor a finite Taylor-jet computation alone supplies that step.

Related background, not a claim that it proves the missing implication:
* [Zikkos (2015), Solutions of infinite order differential equations without the grouping phenomenon and a generalization of the Fabry–Pólya theorem](https://www.sciencedirect.com/science/article/pii/S0022247X14010336) (related infraexponential symbols and interpolation; not used as a proof dependency).
* [Entire Mean Periodic Functions (1975)](https://www.cambridge.org/core/journals/canadian-journal-of-mathematics/article/entire-mean-periodic-functions/62ABD0846BE91A0D4B5EEBC99BCC426B) (spectral synthesis context).
* [Formal Conjectures exact statement](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/517.lean) and [HasFabryGaps definition](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjecturesForMathlib/Analysis/HasGaps.lean): the current definition is StrictMono plus real n/k tending to infinity, not natural-number division.

This note's proof uses elementary canonical products, Cauchy estimates, Jensen and density counting; it has not been checked in Lean, and no historical novelty is asserted. No source from the external claimant was available. The unrestricted theorem remains the target.
