# One Fabry series with large Jensen losses on almost all logarithmic radii

**Written obstruction.** The [orthogonal block argument](PROOF.md)
excludes a uniform variance-only bound using a family of entire functions.
Here a single fixed Fabry series violates every such bound outside a set
of finite logarithmic measure. The series has infinitely many zeros.
Consequently this tests the support hypothesis alone and leaves the
finite-fiber question in Erdős #517 open. This AI-assisted proof has
no Lean verification claim.

Use normalized angular measure on $|z|=r$. Write $J_H$ for the mean of
$\log|H|$ and $s(H)$ for its standard deviation. For a consecutive block
$B$ of the actual Taylor coefficients of $F$, put

$$
q=\frac{\|B\|_2^2}{\|F\|_2^2},
\qquad D=\frac{J_B-J_F}{1+s(F/B)}.
$$

**Theorem.** There is a transcendental entire $F$ with positive nonzero
Taylor coefficients and support of natural density zero, and a set
$E\subset[1,\infty)$ with $\int_E dr/r<\infty$, such that for every
$r\ge e^2$ outside $E$ there is a block $B=B_r$ satisfying

$$
q>1-1/j,\qquad D>\sqrt j,\qquad j=\lfloor\log r\rfloor.
$$

The block can depend on the radius. The entire function is fixed.

## Finite polynomials with a strict margin

Fix $j\ge2$. At radius one consider
$Q(z)=\exp(t\sum_{a=1}^j z^a)$ with $t=L^4$ and $L$ an integer tending
to infinity. Write $p_n=e^{-tj}[z^n]Q$. These form a probability law
with mean $\mu=tj(j+1)/2$ and variance $\sigma^2=t\sum_{a=1}^j a^2\le tj^3$,
by differentiating its generating function. Take the block $B$ with
$|n-\mu|\le W=L^3j^3$. For fixed $j$ and large $L$, its lower index is
positive.

For $H=2L^2j^2$ the mass within $H$ of $\mu$ is at least $3/4$ by
Chebyshev. Hence $\sum p_n^2\ge9/(16(2H+1))$. The sum of squares outside
$W$ is at most the square of the tail mass, bounded by
$\sigma^4/W^4\le L^{-4}j^{-6}$. Thus $q\to1$ by orthogonality.

The block contains a coefficient at least $e^{tj}/(2(2W+1))$.
Stripping its initial monomial leaves a polynomial of degree at most
$2W$. For degree $d$, each coefficient is at most $2^d$ times the
Mahler measure, by expanding the linear factors. Also $s(B)\le2W$.
Indeed the centered log modulus of a single linear factor has squared
norm at most $\frac12\sum_{m\ge1}m^{-2}\le1$ by the Fourier expansion
of $\log|1-we^{i\theta}|$ with $|w|\le1$, reflecting exterior roots.
The boundary case follows by square-summability and almost everywhere
radial convergence. Sum the norms over the factors. Since $J_Q=0$ and
$s(Q)=t\sqrt{j/2}$, we obtain

$$
D\ge \frac{tj-\log(2(2W+1))-2W\log2}
{1+t\sqrt{j/2}+2W}
\longrightarrow \sqrt{2j}.
$$

Choose $L$ large enough for the desired strict inequalities. Replace
$Q$ by a sufficiently long Taylor polynomial $P_j$ containing the
whole block, now denoted $B_j$. Uniform convergence on the closed unit
disk preserves absence of zeros there and gives uniform convergence
of the boundary log moduli. Hence both strict inequalities persist.

There are $\eta_j,\delta_j>0$ such that they still hold for the block
$B_j(ue^{i\theta})$ and a function differing uniformly by at most
$\delta_j$ from $P_j(ue^{i\theta})$, whenever $1\le u\le e^{\eta_j}$.
Indeed $P_j$ stays bounded away from zero for sufficiently small
$\eta_j$, and the log modulus of the moving block is continuous in
$L^2$ in the radius. For the latter claim factor the polynomial and
apply dominated convergence to the squared Fourier coefficients of
each centered linear factor (dominated by a constant times $1/m^2$).
The means are continuous by the linear-factor Jensen formula. Decrease
$\delta_j$ further so it is less than half the minimum modulus of $P_j$
on the closed unit disk.

## Put all the polynomial examples into one series

In each open logarithmic interval $(j,j+1)$, $j\ge2$, retain finitely
many disjoint closed intervals of positive length at most $\eta_j$
whose complement has length at most $2^{-j}$. This is possible by
subdividing and trimming both ends of each piece. Enumerate the retained
intervals $[a_i,b_i]$ in increasing order starting at $i=1$. Write
$j_i=\lfloor a_i\rfloor$, $R_i=e^{a_i}$, and $b_0=0$.
The complement of the corresponding retained radii in $[1,\infty)$
has finite logarithmic measure. Use it for $E$.

Inductively construct polynomial terms

$$
T_i(z)=A_i(z/R_i)^{n_i}P_{j_i}(z/R_i).
$$

First choose $A_i>0$ so large that
$1+\sup_{|z|\le e^{b_i}}|\sum_{h<i}T_h(z)|< A_i\delta_{j_i}$.
Then choose the positive integer $n_i$ so large that

* its coefficient interval starts beyond all earlier intervals,
* $\sum_{h\le i}(1+\deg P_{j_h})\le n_i/i$, and
* $\sup_{|z|\le e^{b_{i-1}}}|T_i(z)|\le2^{-i}$.

The last condition is possible because $e^{b_{i-1}}/R_i<1$.
Consequently $F=\sum_i T_i$ converges normally on every compact set.
Its nonzero coefficients occupy disjoint intervals. From $n_i$
through $n_{i+1}-1$ the fraction of occupied indices in a prefix
is at most $1/i$. This proves the global Fabry condition.

For $a_i\le\log r\le b_i$, divide $F$ and the actual shifted block
$A_i(z/R_i)^{n_i} B_{j_i}(z/R_i)$ by $A_i(z/R_i)^{n_i}$. The common
factor has constant modulus on the circle, so $q,D$ are unchanged.
The normalized full function differs from $P_{j_i}(z/R_i)$ by less
than $\delta_{j_i}$ since the earlier terms meet the chosen bound
and the later terms sum to less than one in sup norm. Apply the strict
margin with $u=r/R_i$. This proves the theorem.

Finally, on $|z|=R_i$ we have $|F-T_i|<|T_i|$. By Rouché's theorem $F$
has exactly $n_i$ zeros counted with multiplicities in that disk.
The radii and counts tend to infinity. Thus finite zero count remains
an essential extra hypothesis for this line of attack. ∎
