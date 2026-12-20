# Rectangles among large coefficients of a hypothetical finite fiber

**Equation (1) is formalized as Erdos517.Significant.finite_forces_large in Erdos517/LargeCoefficients.lean.** The Lean proof uses a direct harmonic mean bound for the pruned polynomial in place of the zero-count argument below. It uses levels C·2^l, h = min(1,δ/2), and unit bins of log m. The dyadic refinement below is a written argument. This strengthens the location of the rectangle obstruction. It leaves the unrestricted conjecture open. No priority claim.

Write f−w = F = Σ a_j z^j, with coefficients indexed by degree, using zero at missing degrees. Suppose f is an entire Fabry series with infinitely many nonzero coefficients and w has finitely many preimages. For every fixed ε>0, put

    E = { j ≥ 3 : |a_j| ≥ j^(−εj) }.

Then

    Σ_{j in E} (log log j)/j = ∞.                                      (1)

Consequently, for every η>0 there are arbitrarily large dyadic X for which E has more than X/(log X)^(1+η) elements in [X,2X). In particular, a rectangle-free tail of E suffices to exclude a finite fiber. E only tracks positive degrees, so it is unaffected by w. This restriction uses the finite-zero assumption, beyond the bare nonsummability of the reciprocal support.

## Levels and good radii

Write F=P exp G where P collects the finitely many zeros including multiplicities, and G is entire. G is transcendental. Indeed polynomial G would give finite order, excluded by the finite-order case in Erdos517/Main.lean. Alternatively the equation P zF′=(zP′+P zG′)F for polynomial G contradicts arbitrarily long gaps immediately before supported degrees, after dividing out the zero at the origin.

Let T(t)=max_j (log |a_j|+jt), ignoring zero coefficients. On any compact t interval only finitely many terms can maximize by entireness. This function is continuous and eventually strictly increasing. For large integer l choose t_l with T(t_l)=U_l=2^l, and write δ_l=t_{l+1}−t_l.

We have t_l=o(l). Indeed for every positive m with G_m≠0, Fourier extraction from the nonnegative function max Re G−Re G on the radius-r circle gives max Re G ≥ Re G(0)+|G_m|r^m/2. On large circles |P|≥1. Also max |F| at radius exp(t−1) is at most exp(T(t))/(1−exp(−1)) by the geometric series. Thus limsup t_l/l ≤ (log 2)/m for arbitrarily large m.

Use indices with δ_l≥l^(−2) and δ_{l−1}≤2δ_l. Their δ_l sum diverges. Indeed the total sum diverges, the first failure costs a summable sequence, and through every finite endpoint the second failure costs at most half the total plus a fixed initial term.

Fix such l and abbreviate U=U_l, t=t_l, δ=δ_l, h=min(1,δ). For a maximizing degree m at t, comparison with the adjacent levels gives

    U/(4δ) ≤ U/(2δ_{l−1}) ≤ m ≤ U/δ.                                (2)

Thus log m is asymptotic to l log 2, since l^(−2)≤δ≤o(l). In particular m log m divided by U/h tends to infinity, also when δ>1.

## Delete small coefficients without changing the zero count

On the circle of radius exp(t+h/2), max |F| ≤ exp(2U)/(1−exp(−h/2)), by comparing with level l+1. Since |P|≥1 there, Re G ≤ 3U on the whole disk for large l. Apply the positive harmonic Harnack inequality to 3U−Re G on this disk (or directly bound the Poisson kernel by (1+exp(−h/2))/(1−exp(−h/2)) ≤ 8/h). It follows that on |z|=exp t,

    log |F(z)| ≥ −32 U/h

for all sufficiently large l, using |P|≥1 again.

Set N=ceil(100 U/h²). Keep all coefficients up to m, and above m keep only E through N. Call this polynomial Q. The omitted tail above N on the radius-exp(t) circle has modulus at most exp(2U−Nh)/(1−exp(−h)). The remaining omissions have total modulus at most

    Σ_{j>m} exp(−ε j log j/2),

because t=o(log m). This sum is at most exp(−ε m log m/2)/(1−m^(−ε/2)). Both bounds are o(exp(−32 U/h)) by (2). Thus Rouché gives exactly deg P zeros of Q inside this circle. There is also a fixed small radius ρ>0 on which the first nonzero term dominates the sum of all higher absolute terms. Every Q has only the common zero at the origin, if any, inside that small disk. By the polynomial root formula the circle mean of log |Q| at exp t is at most log |a_s| + (deg P)t + (deg P−s)|log ρ|, where s is the first nonzero degree and ρ≤1.

Apply the repository's polynomial Mahler elimination estimate to Q at the tag m (research/mahler-fejer-root-escape/PROOF.md, equation (1)). Each larger supported j costs log(j/(j−m)) by eliminating the top degree with I−D/j, D=z d/dz. Since the tagged log modulus is U and the circle mean is O(1+t), we obtain

    U/(2m) ≤ Σ_{j in E, m<j≤N} log(j/(j−m))/m.                         (3)

This use of the finite estimate is on the selectively pruned polynomial, not the full Taylor section.

## Avoid charging a stationary maximizing degree repeatedly

In each nonempty dyadic bin 2^q ≤ m < 2^(q+1), retain only the last good l in the bin. Each bin is finite by (2). The sum of all good δ_l in the bin is at most Σ_{i≤l} 2^i /2^q ≤ 4 U_l/m_l by (2). Hence the retained left sides of (3) have divergent sum.

For the right sides there are three ranges.

* If 1≤j−m≤m/l², the cost even without restricting to E is O((1+log l)/l²): sum log(2m/r) over r up to floor(m/l²) and use log(k!)≥k log k−k. This is summable in l.
* If m/l²<j−m≤m, the cost per j is O((log l)/j). Each j occurs for at most two retained bins here, and log l=O(log log j).
* If j>2m, the cost is at most 2/j. By (2) we have N/m ≤ 4δ(100/h²+1/U) = O(l²), and l=O(log j). Thus all eligible m for this j lie between j/(C(log j)²) and j/2 for an absolute constant C and large j. There are O(log log j) dyadic bins there, with one retained tag each.

Summing proves (1). If the asserted dyadic cardinality lower bound failed eventually, the dyadic contributions would be bounded by a constant times (log q)/q^(1+η), a summable series.

## Equal shifts and a scaling check

Split one such block of K large coefficients into its first and last floor(K/2) members. A positive difference below X occurs at least floor(K/2)²/X times across these two lists, with distinct endpoints. Any two of these pairs are a genuine rectangle. The ratio injection from Rectangles.lean applies algebraically, so at least one of the original or Euler-weighted modulus ratio lists has at least floor(K/2)/sqrt(X) distinct entries. Lean block_pressure proves the finite counting implication for arbitrary filtered blocks. The extraction of these blocks from E is written.

The argument still permits k log k-type exponents with large coefficients, for instance n_k=ceil(k log(k+2)), k≥1, with coefficients exp(−n_k log log(n_k+3)). The series is entire by root decay and meets the magnitude threshold eventually for every ε. This illustrates compatibility of the necessary size condition with Fabry sparsity. No finite fiber is asserted for the example.

## What the signed equations decide

LargeRectangles.lean proves a direct consequence of (1) without using the dyadic refinement. Enumerate E in increasing order. For every L and m, there is a shift d > L with more than m² pairs of degrees from E in two separated index intervals beyond the initial L terms. One of the two ratio lists has more than m values. Otherwise bounded pair counts give quadratic lower growth of the enumerated degrees. The weighted series then converges by comparison with a constant multiple of k^(−3/2).

LogRows.lean treats the signed recurrence. Given any sequence u with u₀ ≠ 0, all of the equations

    (k+1) u_{k+1} = Σ_{j=0}^k b_j u_{k−j}

have one unique simultaneous formal solution b. This includes all equations arising from zeros of u and from overlapping rectangles. Solving for b_k only divides by u₀. The solution may have finite radius of convergence.

For a nonzero entire F, LogRows.finite_iff gives an exact coefficient test. The zero set is finite iff its Taylor sequence is a convolution P * u for some polynomial P and entire series u with u₀ ≠ 0, and the formal solution b for u converges everywhere. In the reverse direction, summing b gives an entire B, and comparing Taylor coefficients gives U′ = B U. An integrating factor proves U has no zeros. The divisor P accounts for all remaining zeros, including those at the origin.

For #517 one takes F = f − w. The missing step is to rule out everywhere convergence of b for **every** such division. The forced large rectangles concern F, whereas the recurrence acts on the quotient U. The size and ratio bounds alone give no lower bound for the signed residual defining b_k after division.
