# Paying for many cuts at once

This is a necessary inequality, a counterexample to its sufficiency, and a signed sufficient criterion. The unrestricted exclusion remains open here.

Use the [coefficient criterion](FiniteFibre.md) and write $D=\deg P$. Fix $G\ge1$ and a finite set $S$ of support endpoints in $[0,L]$, each followed by a gap of length at least $D+G$.

## Before taking norms

For a pair $M,N$, take the strip with $0\le M-i<G$ and $G\le N-j$, where both input degrees are nonnegative and $i\le M$, $j\le N$. Its sum is

$$T(M,N)=\sum_{i,j}a_i a_j h_{D+(M-i)+(N-j)}.$$

Including the omitted near corner $0\le N-j<G$ makes this $N a_M a_N p_D$ by the gap equations. The corner is symmetric, hence

$$T(M,N)-T(N,M)=(N-M)a_M a_N p_D.$$

The charged triple $(i,j,d)$ with $d=(M-i)+(N-j)$ determines the whole cell. The intervals just below distinct eligible endpoints are disjoint, so $i$ determines $M$. The equation for $d$ gives $N$. This is the injection in `Charge.unique_charge`.

## The unsigned inequality and its limitation

With $w_i=|a_i|R^i$, for every $R\ge0$,

$$|p_D|\sum_{M,N\in S}w_Mw_N |N-M|
\le 2\left(\sum_{i=0}^L w_i\right)^2\sum_{d=G}^{2L}|h_{D+d}|R^d.$$

There is no extra factor counting cuts or decompositions of a shift. But when $a_0=1$, the comparison $P=1$, $h_j=j a_j$ satisfies this bound for every allowed set and radius. Indeed distinct endpoints are at least $G$ apart, so each distance is paid by the larger endpoint, and the total input mass is at least one. This comparison is entire whenever the input is. If $m$ is the first positive occupied degree, the exact recurrence fails at $2m$ by $m a_m^2\ne0$.

## Keeping phases

Choose any finite list of ordered eligible pairs with complex weights. Normalize their weighted sum of $(N-M)a_M a_N$ to one. For each $d$ collect their signed strip differences at that degree into $Y_d$, without the factor $h_{D+d}$. Then $p_D=\sum_d Y_d h_{D+d}$.

It suffices, for each degree $D$, to find one fixed $R>0$ and such tests at arbitrarily large $G$ with

$$\sum_{d=G}^{2L}|Y_d|R^{-D-d}\le1.$$

Entire convergence forces $|h_j|R^j\to0$, which would imply $p_D=0$. The open step is constructing these normalized tests for general Fabry support and coefficients. The proof does not assume a bound on the unknown multiplier.
