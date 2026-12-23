# Counting the occupied input degrees

The equation is $P\theta A=AH$, with $\theta=z\,d/dz$. Write $a_i,h_i$ for the two coefficient sequences. Choose $a_m\ne0$, $T>\deg P$, and $W\ge1$. The theorems in `FabryTransfer.Balance` use arbitrary complex phases and need no convergence assumption for the count.

## A bound on every prefix

Assume $h_s\ne0$ for $s\ge T$ and put $r_s=|h_{s+1}/h_s|$. A sufficient hypothesis is $10r_{s+d}\le r_s$ whenever $s\ge T$ and $d\ge W$. Then

$$N\le m+(T+W)\#\{i<N:a_i\ne0\}.$$

This forces lower density at least $1/(T+W)$, hence rules out Fabry support. The actual separation inequality used in the proof is

$$10|h_x h_{y+d}|\le |h_y h_{x+d}|\qquad(T\le x<y,\ d\ge W).$$

**Charge the forced rows.** Ignore the first $m$ positions. Each occupied input degree $i$ pays for rows $i$ through $i+T-1$. At every remaining row $j$ the polynomial side vanishes. The complex contributions $a_i h_{j-i}$ sum to zero and the contribution from $m$ is nonzero.

**Cut at a quarter.** No one contribution exceeds half the total absolute mass. Cut immediately after the first column where cumulative mass reaches a quarter. The cut column is occupied. The masses $L_j,U_j$ on the two sides differ by a factor of at most three.

**Charge once per residue.** Suppose rows $j<k$ choose the same cut and agree modulo $W$. Multiply across pairs of columns on opposite sides and sum the separation inequalities. They give $10L_k U_j\le L_j U_k$. The quarter bounds give $L_j U_k\le9 L_k U_j$, a contradiction. Each occupied column therefore pays at most $W$ more times.

The selected-row theorem also permits a subset of rows. It requires the pivot contribution only on its unforced rows and separation only for pairs of selected rows agreeing modulo $W$.

## Limitation

The factorial tail $h_s=1/s!$ is entire and nonvanishing but $r_{s+W}/r_s=(s+1)/(s+W+1)$ tends to one. Thus entireness alone cannot supply separation. This example tests the hypothesis only. It supplies no Fabry solution to the recurrence. Unrestricted #517 still requires a way to count rows when a cut is reused, including tails with zeros.
