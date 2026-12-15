# Erdős #517: the rank-truncation criterion

This is a reduction of the unrestricted problem, not a resolution. It proves a new case relative to the finite-lower-order and Fejér cases: the explicit family below can have infinite lower hyperorder and divergent reciprocal exponent sum.

## Statement

Write K_f(X) for the number of nonzero Taylor coefficients in degrees at most X and M_f(r) for maximum modulus. Let f be entire with Fabry gaps, i.e. its increasing nonzero exponent sequence satisfies n_j/j→∞. If for some constant A the bound
\[
K_f\!\left(\left\lceil6\log M_f(2r)\right\rceil\right) = O(r^A)
\]
holds along an unbounded sequence of radii, then every complex value has infinite fiber.

Equivalently, any counterexample to #517 must have more than polynomially many support points below this truncation scale, eventually for **every** power of the radius. The cutoff is on the **support count**, not just the degree. A bound on log M_f(2r) by a power of r is the classical finite-lower-order subcase. Merely assuming finite lower hyperorder (one further logarithm) does **not** imply the criterion.

## Proof

Suppose F=f−w has only finitely many zeros. Then F=P exp G with P monic of degree m and G entire (divide out the zeros with multiplicity and take a holomorphic logarithm on C). Let H=log M_f(2r). For sufficiently large r, |P|≥1 on both circles of radii r and 2r, and M_F(2r)≤2 M_f(2r). The nonnegative harmonic function H+log 2−Re G on the disk of radius 2r obeys Harnack's inequality, with factor 3 on the circle of radius r. Thus Re G≥3 Re G(0)−2(H+log 2) there and
\[
\min_{|z|=r}|F(z)|\ge \tfrac14 e^{3\operatorname{Re}G(0)} e^{-2H}.
\]
For N=⌈6H⌉, Cauchy's coefficient bound at 2r gives
\[
\max_{|z|=r}|F-T_N F|\le 2e^H\,2^{-N}=o(e^{-2H})
\]
since 6 log 2>3 and H→∞. In particular |T_NF|≤(3/2)|F| on the circle eventually. Averaging logarithms and using the mean of Re G and the root factors of P gives a Mahler measure bound M(T_NF(r·))≤(3/2)e^{Re G(0)}r^m. Here M without a subscript denotes Mahler measure on the unit circle.

The essential input is the **rank** binomial in [Akhtari–Vaaler, Theorem 1.1](https://arxiv.org/pdf/1810.12413#page=2): for a polynomial with L+1 nonzero terms, the coefficient at zero-based rank j is at most the Mahler measure times the binomial coefficient (L choose j). Write b_j z^{n_j} for the terms of F in increasing order. For fixed j this term appears in T_NF for all large r and has the same rank. Adding/subtracting w can change the support count by at most one, so L≤K_f(N). We get
\[
|b_j|r^{n_j}\le \tfrac32 e^{\operatorname{Re}G(0)} r^m
\binom{L}{j}\le \tfrac32 e^{\operatorname{Re}G(0)}r^m K_f(N)^j .
\]
In the proposed cofinal regime choose fixed j with n_j>m+Aj. The inequality is then impossible for arbitrarily large r. The same inequality, without assuming the regime, gives a quantitative family of necessary lower bounds on K_f(N), one for every tagged coefficient.

## The case is strictly beyond the two classical lanes

Here is an explicit sparse family satisfying the criterion although it is not Fejér and has infinite lower hyperorder. Start R₀=1, N₁=4. For j≥1 recursively put
\[
R_j=4N_j,\quad L_j=2^{(16R_j)^{j+1}},\quad N_{j+1}=100 L_j R_j,\quad
D_j=\{N_j+jk:0\le k\le \lfloor N_j/j\rfloor\}.
\]
Define f by assigning coefficient (8R_{j−1})^{−n} to degree n in D_j∪{L_j}, and zero otherwise. The radii 8R_{j−1} tend to infinity, so the sum converges locally uniformly by comparison with a geometric series. The support has density zero: from any stage J onward the ordinary blocks contribute at most X/J plus one per intersected block up to X, and the isolated terms add only one per stage; the number of stages is O(log X). Taking J→∞ proves the claim. On the other hand each block contributes at least 1/(2j) to the reciprocal sum.

For 16R_{j−1}≤r≤16R_j the isolated term in stage j has value at least 2^{L_j} on the positive axis. Therefore the lower hyperorder, defined here by liminf log log log M_f(r)/log r, is infinite, since log log L_j≥(j+1)log(16R_j)+O(1). At 2R_j the later stages have tail at most ∑_{n≥N_{j+1}}4^{−n}<1. The earlier and current stages have at most 2N_j+2 terms, each of magnitude at most (2R_j)^{L_j}, so M_f(2R_j)≤(2N_j+3)(2R_j)^{L_j}. Hence ⌈6 log M_f(2R_j)⌉<N_{j+1}, and K_f(⌈6 log M_f(2R_j)⌉)≤2N_j+2≤R_j. The criterion applies with A=1.

This example asserts the value-distribution conclusion by the proved criterion, not by testing a finite jet. It does not show that every Fabry support satisfies the criterion. For an explicit barrier to this method, take n_j=⌈j log j⌉ for j≥2, and assign coefficient (log(n_j+e))^(−n_j). This is entire, Fabry, and non-Fejér. For large r there is an exponent n_j in [e^r/2,e^r], since consecutive ratios tend to one. At 2r its term is at least (3/2)^{e^r/2}, so log M_f(2r) ≳ e^r, and K_f(⌈6 log M_f(2r)⌉) ≳ e^r/r. Thus the polynomial support-count hypothesis does not follow from Fabry gaps. This tests the reach of the method, not the value distribution of this example.

## Source and verification boundary

Jordan's [Conjectures.io result](https://conjectures.io/results/aadf8628-bd7f-4665-b75b-91f841128c5c) reports single-kernel acceptance of the full formal target, pending human review, with the public API marking the proof source unavailable. The [pinned HasFabryGaps definition](https://github.com/google-deepmind/formal-conjectures/blob/7d1a8c9912747679d0093f6d1216420c33ee5ffa/FormalConjecturesForMathlib/Analysis/HasGaps.lean#L35-L37) includes strict increase and n_j/j→∞. No independent verification of that proof is claimed. This reduction is written independently and uses the published Akhtari–Vaaler theorem. A targeted search did not locate this particular rank-count formulation; no priority claim.

[Lean source](../Erdos517/SparseTruncation.lean): five declarations compile on Lean 4.33.1 and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474` with the standard three axioms and warnings as errors. They check the numerical forward/reverse derivative combination, extraction of an exponent exceeding m+Aj from the Fabry ratio, and the contradiction from cofinally polynomial support counts and ranked coefficient bounds. The Harnack–Cauchy–Mahler bridge, the external analytic theorem itself, and the explicit family are written mathematics, not an end-to-end Lean formalization.
