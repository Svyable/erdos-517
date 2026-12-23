# An exact coefficient criterion for Erdős 517

[Lean module](../../FabryTransfer.lean) · [Formal Conjectures statement](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/517.lean)

Write $A(z)=\sum_j a_j z^j$ with infinite support $n_0<n_1<\cdots$ and
$n_k/k\to\infty$. Here $a_j$ denotes the coefficient at ordinary degree $j$,
including zeros. An entire sequence means its power series converges at every
complex argument. Write $D=\deg P$ and $p_s=[z^s]P$.

## What would settle the problem

`main_iff_noRelation` makes the following exclusion equivalent to unrestricted 517.
Prove that no entire sequence $a$ with this support admits a nonzero polynomial
$P$ and an entire sequence $h$ satisfying, for every $m\ge0$,

$$\sum_{i=0}^m i a_i p_{m-i}=\sum_{i=0}^m a_i h_{m-i}.$$

This exclusion is open in this branch. The theorem proves both implications
without assuming the exclusion.

For a finite fibre, replace the function by $A=f-w$. The earlier operator
theorem retains infinite Fabry support under this edit. Factor $A=P\exp(q)$
using Erdos517/Factor.lean. Then $PzA'=AH$ for
$H=z(P'+Pq')$, and expanding products gives the identity.
Conversely, the identity gives the same differential equation. A nonzero
zero of $A$ outside the roots of $P$ is impossible since differentiation lowers
its order by one. Thus its zero set is finite, including the possible origin.

## What each long gap forces

Take $N=n_k$ and $D\le s<n_{k+1}-N$. Reading degree $N+s$ gives

$$\sum_{i<N} a_i h_{N+s-i}=a_N(Np_s-h_s).$$

The symbol $h$ has infinite support. Otherwise its last nonzero index above
$D$ contradicts this row at a sufficiently wide gap. If no such index exists,
two different long gaps give incompatible values of $h_D=Np_D$.

For a finite linear combination $b_d=\sum_{s\in S}u_s h_{s+d}$ with
$D<s<n_{k+1}-N$ and $b_0\ne0$, the $k$ earlier ratios
$a_{n_j} b_{N-n_j}/(a_N b_0)$ sum to $-1$. One has real part at most $-1/k$.
The same predecessor works for the chosen combination. It may depend on that combination.

## Removing close predecessors

Fix any $r\ge0$. The linear functional at distance zero cannot belong to
the span of those at distances $1,\ldots,r$ on finitely supported weights.
Otherwise $h_s=\sum_{i=1}^r c_i h_{s+i}$ for all $s>D$.
Choose $R=1+\sum_i |c_i|$ and maximize $|h_s|R^s$ on this tail.
The maximum exists and is positive by entire convergence and infinite
support. The recurrence bounds it by at most $(R-1)/R$ times itself.

Linear separation now gives a single finite filter with $b_0\ne0$ and
$b_1=\cdots=b_r=0$. For every gap wider than the largest filter shift,
with $k>0$, an opposing predecessor must lie more than $r$ degrees back.
This is `distant_opposition`.

The cutoff depends on $r$ and the symbol. No estimate yet ties its growth to
the actual gap lengths. An arbitrarily distant predecessor can still win
because the earlier coefficient may be much larger. This is the remaining
quantitative issue for this approach.
