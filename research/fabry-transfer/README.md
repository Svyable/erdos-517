# Fabry gaps under differential operators

[Lean source](../../FabryTransfer.lean) · [Formal Conjectures statement](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/517.lean)

Let $f(z)=\sum_{k\ge0} a_k z^{n_k}$ converge on the whole plane, with every
$a_k\ne0$, strictly increasing natural exponents and $n_k/k\to\infty$.
Put $\theta=z(d/dz)$ and take $L=\sum_{s=0}^D z^s T_s(\theta)$ with
complex polynomials $T_s$ and $T_D\ne0$. The case $D=0$ is included.

**Unconditional.** For every polynomial $P$, the entire function $Lf-P$ has
infinite Fabry support (`operator_fabry`). In particular $Lf$ cannot equal
a polynomial identically (`no_polynomial_rhs`).

**Conditional.** Given the unrestricted assertion `Main517`, for every
polynomial $Q\ne0$ and polynomial $P$, infinitely many distinct $z$ satisfy
$Q(z)\ne0$ and $Lf(z)=P(z)/Q(z)$ (`operator_rational`). The identity
operator and constant targets recover the original question mathematically.
There is no proof of `Main517` in this module. Jordan's
[reported solution](https://conjectures.io/results/aadf8628-bd7f-4665-b75b-91f841128c5c)
is neither imported nor replayed here.

## Proof

1. On each monomial $z^j$, the Euler derivative acts by multiplication by $j$.
   Thus each input exponent feeds at most $D+1$ consecutive output positions.
   After a prefix of length $M$, if $m_i$ enumerates surviving positions,
   $m_{M+K(D+1)}\ge n_K$ by counting. This yields Fabry gaps once the
   output support is infinite.
2. Arbitrarily late gaps exceed $D$, since an eventual bound would give
   $n_k=O(k)$. At these cuts the coefficient at $n_k+D$ is exactly
   $a_kT_D(n_k)$ beyond the prefix. Earlier inputs fall short and later ones
   start too high. A nonzero polynomial has finitely many roots.
3. For rational targets repeat this argument with the multiplier $Q$ and
   subtract $P$. Apply `Main517` at zero and remove the finitely many roots of $Q$.

The strict cut matters. At gap one, multiplying $1-z$ by $1+z$ destroys
the degree-one term. CI weakens the strict inequality in `edge` and checks
the resulting arithmetic failure.

## Written extension to ordinary derivatives

For $A=\sum_{r=0}^m p_r(z)(d/dz)^r$ with $p_m\ne0$, expand
$z^m A=\sum_r z^{m-r}p_r(z)\theta(\theta-1)\cdots(\theta-r+1)$.
At each shift, distinct derivative orders give falling factorials of distinct
degrees, so the largest occupied shift has nonzero symbol. Multiply the
numerator of a rational target by $z^m$ and discard zero afterward. This
normalization is a written argument. Lean takes the Euler form as input.

## Check

Run `lake exe cache get`, then `lake env lean -DwarningAsError=true -o FabryTransfer.olean FabryTransfer.lean`
and `LEAN_PATH=. lake env leanchecker FabryTransfer` at the repository root.
The isolated module reuses the repository's Taylor uniqueness and gap arguments
from Erdos517/Coeff.lean and Erdos517/Main.lean. No Palomar claim is made.
