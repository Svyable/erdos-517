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
