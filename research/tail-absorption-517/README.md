# Erdős 517 | Absorbing the finite divisor before energy transport

**Scope.** This gives a necessary inequality for every finite-fiber candidate. It removes the separate reverse-error alternative in [Svyable/erdos-517 #136](https://github.com/Svyable/erdos-517/pull/136) at the cost of a fixed shift and an enlarged forward symbol. The unrestricted conjecture remains open.

## Fixed-radius elimination

Suppose an entire nonpolynomial $F=f-w$ has finitely many zeros. Then $F=P e^G$ by dividing out its zeros and taking an entire logarithm. Write $F=\sum a_n z^n$, $zG'=\sum h_jz^j$, and let $\alpha_i$ be the $d$ roots of $P$ counted with multiplicity. Fix $\rho>0$ exceeding every root modulus. Set

$$
A_m=|a_m|\rho^m,\quad H_j=|h_j|\rho^j,\quad
B_j=\left|\sum_i\alpha_i^{j+1}\right|\rho^{-j-1},\quad
K=d+\sum H_j+\sum B_j.
$$

All three sequences are summable by entireness and geometric convergence. On the circle of radius $\rho$, expand $z/(z-\alpha_i)$ in negative powers. Multiplying the resulting Laurent series for $zF'/F$ by $F$ and comparing coefficients is legitimate by absolute convergence. The triangle inequality gives

$$
(m-d)A_m\le\sum_{v<m}H_{m-v}A_v+\sum_{j\ge0}B_jA_{m+j+1}.
$$

Write $E_j=\sup_{k\ge j} H_k$. For $m\ge n>K$, all terms involving indices at least $n$ on the right cost at most $(K-d)\sup_{k\ge n}A_k$. Each earlier coefficient has multiplier at most $E_{n-v}$. Taking the supremum yields

$$
(n-K)A_n\le(n-K)\sup_{k\ge n}A_k\le\sum_{v<n}E_{n-v}A_v.
$$

Thus at **every** $r>\rho$ the same forward inequality holds for $|a_n|r^n$ with symbol $E_j(r/\rho)^j$. The shift $K$ stays fixed. For any nonnegative nondecreasing $D_j$, put $q=(\rho/r)^2$, $W_j=D_j(r/\rho)^{2j}$. Whenever the right side is finite,

$$
(1-q)\sum W_j E_j^2\le\sum W_j H_j^2.
$$

Indeed $E_j^2\le H_j^2+E_{j+1}^2$ and $W_j\le qW_{j+1}$. The Lean proof establishes summability before subtracting. The estimate applies to monotone incidence bounds, not arbitrary exact incidence masks.

## A necessary condition at every half-energy cut

Let $S$ be the actual support. Choose an integer $C>K$ with nonempty prefix $S_0=S\cap[0,C]$, tail $S_1=S\setminus S_0$, and $g=\min S_1-\max S_0$. Take $r$ with equal prefix and tail squared energies. Such a radius exists uniquely by continuity and strict increase of the ratio from zero to infinity, and tends to infinity with $C$ since the tail vanishes at every fixed radius. Use cuts large enough that $r>\rho$.

Let $c$ be nonnegative, nondecreasing, convex with $c(0)=0$ and at most linear growth. Put $b_n=0$ on the prefix and on the tail sum $c$ of consecutive support gaps starting at the last prefix index. Convexity gives $b_n-b_v\le c(n-v)$ for supported $v<n$ by superadditivity. Normalize $u_n=e^{b_n}|a_n|r^n$ by dividing by the original prefix norm. Its tail energy $Z$ is finite and at least $e^{2c(g)}$.

The forward inequality gives $u_n\le\sum_{v<n}L_{nv}u_v$ for supported tail rows with

$$
L_{nv}=E_{n-v}(r/\rho)^{n-v}e^{b_n-b_v}/(n-K).
$$

Let $X,Y$ be sums of squared entries over prefix and internal tail columns respectively. Set $V_j=|h_j|^2r^{2j}e^{2c(j)}$. Then

$$
X\le X_* = \frac{\sum_{j\ge g}\min(j,|S_0|)V_j}{(1-q)(C+1-K)^2},\qquad
Y\le Y_* = \frac{\sum_j V_j}{1-q}\sum_{n\in S_1}(n-K)^{-2}.
$$

For the first bound count crossing pairs at each distance, then use the weighted estimate. For the second, each row sees each distance at most once. Both sums converge.

For any $t>0$ scale the prefix vector by $\sqrt t$ and divide its columns by the same factor. Cauchy–Schwarz bounds $u_n^2$ by the rescaled squared row norm times $t$ plus preceding tail energy in parentheses, i.e. by $(X_n/t+Y_n)(t+\sum_{C<v<n}u_v^2)$ where $X_n,Y_n$ are row contributions. Telescoping logarithms and passing to the limit gives

$$
\log(1+Z/t)\le X_*/t+Y_*.
$$

Taking $t=e^{2c(g)-Y_*-1}$ proves **$X_*>e^{2c(g)-Y_*-1}$**. There is no alternative involving an amplified reverse error. The price is the enlarged symbol, so this does not dominate all earlier estimates.

## Remaining obstruction

It would suffice to find one such cut and cost violating this strict inequality for every globally zero-density candidate. Sparsity makes the reciprocal-square sum small but gives no bound here on the growing weighted symbol at the same radius. The argument does not produce that cut.

## Verification boundary

TailAbsorption.lean proves the infinite sequence elimination, weighted envelope energy and finite logarithmic telescope in Lean 4.35.0-rc2 with matching Mathlib. The analytic specialization, counting, Cauchy–Schwarz application and limiting argument above are written mathematics. No unrestricted Lean theorem is claimed.

## Stress test of the cut strategy

**Theorem (Lean, violation_at_zero).** For the displayed scalar bound, optimizing the cost cannot help. If the inequality fails for some admissible cost it fails for zero cost at that very cut. Indeed every crossing index is at least g, so the crossing sum increases by at least exp(2c(g)), while the internal sum cannot decrease. This statement is specific to the displayed upper bounds. It does not preclude using actual cumulative gap costs in the lower bound for Z.

**Falsifier for the relaxed argument (written).** Fix any initial length L. Start at n₀=0, take the first L increments equal to 1 and thereafter take increments ⌈log(k+1)⌉ at step k, k≥1. Write S for the resulting range. Then nₖ is asymptotic to k log k, so support has zero density and the reciprocal sum diverges. Set H(z)=exp(z)−1. Start a₀=1, set aₙ=0 off S, and on positive supported indices set

    n aₙ = Σ_{v<n} aᵥ / (n−v)! .

All supported coefficients are positive. Coefficientwise induction bounds this series by the entire exp(Σ_{j≥1} zʲ/(j j!)), which has the same recursion without deletions. It is even of infinite lower order. Keeping only each immediate predecessor gives

    −log a_{nₖ} ≤ Σ_{i=1..k} (log nᵢ + log((nᵢ−nᵢ₋₁)!)) = O(nₖ log log nₖ).

For every fixed p>0 take k=⌊r^(p+1)⌋. Then log M(r) ≥ nₖ log r + log a_{nₖ} ≥ nₖ log(r)/2 eventually, proving the claim.

This single fixed series satisfies the absolute row inequality at every radius and even the exact signed recurrence on every supported row, with d=0 and B=0. Thus the argument above proves all the proposed cut bounds simultaneously for it. At the first omitted degree m the required signed identity fails because the convolution is at least 1/m! while m aₘ=0. H is a trial symbol, not the actual logarithmic derivative. This falsifies an inference based only on sparsity, growth, the majorant, and the supported rows. It does not falsify Erdős 517.

**Recovering a discarded condition.** For a genuine candidate put Q=P zG′+zP′. Then P zF′=Q F. Take consecutive supported indices s and s+g. For d<j<g put m=s+j. The degree-m left side vanishes since every possible input lies strictly inside the gap. Hence

    a_s Q_j + Σ_{v<s} a_v Q_{s+j−v} = 0.

When the first term is nonzero rotate it positive and take real parts. The Lean theorem gap_counterterm gives an earlier negative projection of magnitude at least |a_s Q_j| divided by the number of earlier nonzero projections. Its input a is the projected row of products, not the Taylor sequence. The other row is the projected derivative convolution. In particular if all products in such a row lie in the closed half-plane centered on the terminal direction, the candidate is impossible. The same earlier coefficient vector must solve these equations simultaneously for every j in the gap. No proof here excludes that simultaneous cancellation for general complex coefficients.
