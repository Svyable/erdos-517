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

Entire convergence forces $|h_j|R^j\to0$, which would imply $p_D=0$. This gives a sufficient test for infinite zeros of the input series. Requiring these tests for every Fabry sequence would be too strong.

## Why a single width loses information

Consider the support $n_k=4^k$. At width $G>0$ take the smallest support point $B$ with $3B\ge G$. Put
$$h^{(G)}_d=d\,a_{B+d}/a_B.$$
For $P=1$ this gives $T(M,N)=a_M a_N(N-B)$ simultaneously for every eligible pair. Its reflection therefore passes the exact strip test. For a nonzero cell, $i+j+(B+d)=M+N+B$. Separation by factors of four and the strip restrictions force $i=M,j=B$. The proof of this uniqueness is in `shifted_strip`.

The Lean theorem `fixed_width_obstruction` rules out the signed tests under a uniform tail estimate for these comparison sequences. The Lean theorem `factorial_countermodel` instantiates this with $a_j=1/j!$ on the support and zero elsewhere. Then $|h^{(G)}_d|R^d\le dR^d/d!$ uniformly in $B$, which tends to zero. This example is already in the classical Fejér case. It refutes the universal test strategy only.

A genuine solution of the coefficient recurrence must use the **same** $h$ at all widths, and must satisfy all the original rows. The constructed sequences can vary with $G$.

## Even a common multiplier can pass all reflected pairs

Take $A=1+U$, where every occupied degree of $U$ is $1\bmod 5$ and the linear coefficient is nonzero. No gap growth assumption is needed. Write $\theta=z\,d/dz$. The single entire comparison
$$H=(1-U)\theta A$$
has exact residual
$$AH-\theta A=-U^2\theta A.$$
It fails the recurrence at degree three, where the residual is the negative cube of the linear coefficient. Yet it passes every strip difference for $P=1$, simultaneously at every width. Indeed, the rows exposed by a pair of cuts have degree $M+N-i$ for occupied degrees $M,N,i$. Their residues lie in $\{0,1,2,4\}$ modulo five. The residual lies entirely in residue three.

Thus allowing the width to vary cannot by itself restore the omitted equations. Any extension must constrain the omitted degrees as well. This is a counterexample to sufficiency of the reflected identities, not to Erdős 517.
