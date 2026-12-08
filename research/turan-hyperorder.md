# A Turán–Harnack partial result for Erdős 517

Status: research proof, not Lean-formalized or independently reviewed. No claim of priority or resolution of the full conjecture.

## Statement

Let F be transcendental entire and let A(x) count the nonzero Taylor coefficients of degrees <= x. Suppose

    A(x) = o(x / (log x log log x))

and F has finite lower hyperorder, i.e.

    liminf_{r -> infinity} log log log M(r,F) / log r < infinity.

Then F takes every complex value infinitely often.

This includes some functions of infinite lower order and with divergent reciprocal exponent sum; it is not just the known finite-lower-order or Fejer gap case.

## Proof

Subtract an arbitrary value w and continue to call the resulting function F. This changes the counting function by at most 1, and preserves lower hyperorder (by the two triangle inequalities for maximum moduli and transcendence). Write t = log r and L(t) = log M(e^t,F). L is continuous, nondecreasing, and L(t)/t -> infinity: apply Cauchy's coefficient inequality at arbitrarily high nonzero Taylor degrees.

Suppose F has only finitely many zeros. Then F = Q exp(g) for a monic polynomial Q and an entire g: remove its finitely many zeros with multiplicities, then take an entire logarithm of the zero-free quotient. In particular, for r beyond all zeros,

    mean_theta log |F(r exp(i theta))| = deg(Q) log r + Re g(0) = o(L(t)).

### 1. Arbitrarily large slow-doubling times

Choose K > 0 with K log 2 strictly greater than the finite lower hyperorder. Put h(t) = 1/(K log L(t)), for large t. There are arbitrarily large t with

    L(t+h(t)) <= 2 L(t).

Otherwise start at a sufficiently large t_0 and recursively let t_{j+1}=t_j+h(t_j). Then L(t_j) >= 2^j L(t_0), and

    t_j <= t_0 + sum_{i<j} 1/[K (log L(t_0)+i log 2)]
        <= (log j)/(K log 2) + O(1).

The times tend to infinity by continuity and boundedness of L on compact intervals. For t between t_j and t_{j+1}, monotonicity gives log log L(t) >= log j + O(1). Hence liminf log log L(t)/t >= K log 2, contradiction.

### 2. A low-modulus angular set of measure at least c h

At one of these times write L=L(t), h=h(t), r=e^t, R=r e^h. For R sufficiently large, |Q| >= 1 on its boundary (including the case Q=1), so Re g <= 2L on that boundary. The positive harmonic function H=3L-Re g on the disk of radius R satisfies H(0)<=4L for large L. Harnack's inequality gives H(z)<=4L (R+r)/(R-r) for |z|=r. Thus log|F(z)| >= -C L/h on that circle, using |Q|>=1 there as well; C is absolute.

Let E be the set of angles for which log|F(r exp(i theta))| <= L/2. With normalized angular measure p=|E|/(2 pi), the mean of log|F| is at least (1-p)L/2 - p C L/h. Its actual mean is o(L), so p >= c h for some positive constant c and all sufficiently large slow-doubling times.

### 3. Sparse truncation and the contradiction

Let N=ceil(3L/h), and let P(z) be the Taylor polynomial through degree N. The Cauchy estimate at R bounds the tail on |z|=r by

    sum_{n>N} |a_n| r^n <= exp(2L-h(N+1))/(1-exp(-h))
                         <= exp(-L)/(1-exp(-h)) = o(1).

The last equality follows from h=1/(K log L). Consequently the circle supremum of |P| is at least exp(L)-1, and its supremum over E is at most exp(L/2)+1, for large L.

As a function of the angle, P(r exp(i theta)) is a trigonometric polynomial with m=A(N) nonzero terms. The Turán–Nazarov inequality (purely imaginary frequencies, so no real-frequency exponential factor) gives

    exp(L)-1 <= (C_0/p)^(m-1) (exp(L/2)+1).

Taking logarithms, L/2-O(1) <= (m-1) log(C_0/p). Since p >= c h,

    log(C_0/p) = O(log log L),
    N = O(L log L), log N ~ log L, log log N ~ log log L,
    m = o(L/log log L).

The right-hand side is o(L), a contradiction. This establishes the claimed partial theorem.

## Non-vacuous example outside the classical cases

For sufficiently large k set n_k=ceil(k log k log log k log log log k), using natural logarithms, and F(z)=sum_k (log n_k)^(-n_k) z^(n_k). The exponents are eventually strictly increasing, n_{k+1}/n_k -> 1, and the reciprocal sum diverges by the integral test. The counting hypothesis follows since A(n_k)/(n_k/(log n_k log log n_k)) -> 0, and consecutive exponent ratios tend to 1. The coefficient root test proves entire convergence.

For large r there exists n_k ~ exp(r/2); its term gives log M(r,F) >= c exp(r/2) for a positive constant c. For an upper bound, split the sum at exp(2r). Terms beyond the split are <= 2^(-n); each earlier term is <= r^n, since log n>=1. Thus log M(r,F) <= exp(2r) log r + 2r + O(1). It follows that log log M(r,F) is bounded above and below by positive multiples of r, giving infinite lower order and hyperorder 1. The partial theorem applies.

## What remains

The general hypothesis A(x)=o(x) does not imply A(x)=o(x/(log x log log x)). Nor does Fabry sparsity imply finite lower hyperorder. The argument therefore does not prove 517. The quantitative obstruction is the cost of the truncation N ~ L/h and the Remez/Turán cost log(1/h) in the exponent. An unrestricted proof needs to avoid or absorb those losses or find a different mechanism.

Murai's 1983 construction of a Fabry-gap entire function of deficiency one at zero also cautions against trying to prove zero deficiency from Fabry gaps alone; deficiency one is not equivalent to finitely many zeros.

## References

- Problem: https://www.erdosproblems.com/517
- F. Nazarov, Local estimates of exponential polynomials and their applications to inequalities of the uncertainty principle type (1993): https://m.mathnet.ru/php/archive.phtml?jrnid=aa&option_lang=eng&paperid=397&wshow=paper
- T. Murai, The deficiency of entire functions with Fejér gaps (1983): https://aif.centre-mersenne.org/item/AIF_1983__33_3_39_0/
