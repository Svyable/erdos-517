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

## An explicit cutoff by reflecting two prefixes

Fix a support endpoint $M=n_l$, write $G_M=n_{l+1}-M$, and let $p_D$ be the leading coefficient. Define

$$B_M(d)=\frac{\sum_{i=0}^M a_i h_{M+D+d-i}}{a_M p_D},\qquad
R(M,N)=\sum_{j<N}\frac{a_j}{a_N}B_M(N-j).$$

The coefficient row gives $B_M(0)=M$ if $G_M>D$, and $B_M(d)=0$ for
$0<d<G_M-D$. Including the endpoint $j=N$ makes the double sum symmetric
in $M,N$. Consequently, whenever both gaps exceed $D$,

$$R(M,N)-R(N,M)=N-M.$$

Each side only uses distances at least the opposite gap minus $D$. This equality
needs no convergence or relative gap-size assumption. In particular, if
$G_N>D+M$, then $R(N,M)=0$ exactly.

Choose $G_M>D+r$. At every later $N=n_k$ with $G_N>D+M$, one of the $k$
earlier support indices $j$ satisfies $N-n_j>r$ and

$$\operatorname{Re}\left(\frac{a_{n_j}}{a_N}B_M(N-n_j)\right)\ge\frac{N-M}{k}.$$

The same prefix works for all these cuts. They occur cofinally and the lower
bound diverges. This replaces a cutoff depending on the unknown multiplier
by $D+M$ computed from the support once $D$ is fixed. The size of $M$ still
depends on where a sufficiently long gap first occurs.

The control `delay_one` explains why using the coefficient identity matters.
A finite edit can give an entire nonpolynomial sequence an arbitrarily long
constant prefix. Then every filter confined to that prefix which annihilates
distance one also annihilates distance zero. This example concerns arbitrary
entire multipliers only.

The exclusion required by #517 remains open in this branch. The ratio
$a_{n_j}/a_N$ can be large, and an upper bound for the normalized sum
does not follow from convergence alone.
