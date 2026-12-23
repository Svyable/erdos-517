# Counting cancellations by eliminating columns

The exponential case escapes the ratio test in [Balance.md](Balance.md). Here it admits a sharp prefix inequality without any ratio assumption. All support counts below are over $[0,N)$.

## The inequality and its equality cases

Let $A$ be a formal complex series with first occupied degree $m<N$. For $b,c\ne0$ let $B=c e^{bz} A$. Write $S$ and $U$ for the occupied degrees of $A$ and $B$ below $N$. Then

$$|S|+|U|\ge N-m+1.$$

The pivot counts on both sides. For $m=0$ every assignment of positive degrees to exactly one of the two sides is attained by a formal series. Set $a_0=1$. At each successive degree set either the input coefficient to zero or choose it to kill the output coefficient, using the nonzero diagonal $c$. The bound on each prefix prevents any simultaneous zero. These series need not converge.

## Why cancellations are counted collectively

Divide row $j$ by $c b^j$ and rotate and scale so the pivot becomes one. Taking real parts preserves all complex zeros and leaves the pivot positive. Column $i$ now has the form $v_i(j)=w_i/(j-i)!$ for $j\ge i$ and vanishes below $i$.

More generally take any strictly increasing real nodes $u_j$ and triangular columns satisfying
$$v_i(j)=(u_{j+1}-u_i)v_i(j+1).$$
Start at a positive value of their sum $f$. Each later zero may be assigned either sign, so $k$ zeros give $k$ alternating weak signs. For the earliest column $q$, form
$$g(j+1)=(u_{j+1}-u_q)f(j+1)-f(j).$$
This multiplies column $i$ by $u_i-u_q$ and kills column $q$. Between the initial positive value and the first nonpositive value, $g$ must be strictly negative somewhere. Each later weak sign change forces a corresponding weak sign in $g$ on a disjoint interval. Negate $g$ to restart. Thus each elimination costs at most one turn. The last surviving column permits none. The number of zeros after the pivot is strictly less than $|S|$.

## Application to the entire quotient

Suppose $P\theta A=AH$ and let $E$ contain each shift $d<N$ where either $P_d\ne0$ or $h_d\ne cb^d/d!$. Then

$$N-m+1\le |S|+|(S+E)\cap[0,N)|.$$

Indeed the output $B=P\theta A+A(c e^{bz}-H)$ is supported in that sumset. Each reached row is counted once even if several exceptional shifts explain it. In particular if $T>\deg P$ and $h_d=cb^d/d!$ for every $d\ge T$, then $N\le m+(T+1)|S|$. Fabry support is impossible.

For a general entire multiplier the defect set can occupy nearly every shift. The bound then permits sparse inputs. That is the remaining limitation of this method for unrestricted Erdős 517.
