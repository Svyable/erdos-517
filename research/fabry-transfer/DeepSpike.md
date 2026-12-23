# A single large coefficient deep inside each gap scale

The unrestricted statement remains open on this branch. `Spine.main_iff_deepSpike` gives an exact target. It replaces the existential entire multiplier in the finite-zero criterion with a finite recursion. It also permits the test to ignore every fixed-width neighborhood of the exponents.

## The target

Let $A=\sum a_i z^i$ be entire, with exact infinite support $n_0<n_1<\cdots$ satisfying $n_j/j\to\infty$. Write $m=n_0$ and $\theta A=zA'$. For a nonzero polynomial $P$ define $q_k$ successively by

$$
a_m q_k = [z^{m+k}]P\theta A - \sum_{i<k} a_{m+k-i}q_i.
$$

Only input coefficients through $m+k$ enter this calculation. Given any such $A,P$, the missing assertion asks for **one** natural radius $R$ such that for every depth $D$ there is one $k$ with

$$
\min_i |m+k-n_i|>D,\qquad |q_k|R^k>1.
$$

At $D\ge\deg P$ the forcing term at the tested row vanishes. Its value comes entirely from earlier columns. All intermediate rows remain in the recursion. In particular, for the mod-five example from [Simultaneous.md](Simultaneous.md), $P=1$ and $a_0=1$ give $q_1=a_1$, $q_2=-a_1^2$ and $q_3=a_1^3$. The common surrogate had zero cubic coefficient.

## Why the test is exact

Triangular division gives the unique formal solution of $AH=P\theta A$, even when $A$ vanishes at the origin. By the earlier finite-fibre theorem, finitely many zeros are equivalent to this solution being entire for some nonzero $P$. An entire solution would give $|q_k|R^k\to0$. The condition at $n_0$ forces $k>D$.

For the converse one must show that large coefficients survive discarding arbitrarily thick fixed neighborhoods. The key estimate is `Spine.sparse_recovery`. Let $t(k)$ count omitted indices below $k$. Suppose $t(k)=o(k)$ and all retained terms satisfy $|q_k|(2R)^k\le B$ for an integer $R>0$. At $r=2R$ put

$$
S=\sum |a_j|r^j,\qquad K=\max\{1,(1+S)/(|a_m|r^m)\}.
$$

Choose $E\ge1$ bounding both $B$ and the weighted coefficients of $P\theta A$. At a discarded row the recursion multiplies the previous bound by at most $K$. At every retained row the original bound applies. Induction gives

$$
|q_k|r^k\le E K^{t(k+1)}.
$$

Choose $L$ with $K\le 2^L$. Thinness gives $L t(k+1)\le k+C$. Thus $|q_k|R^k\le E 2^C$ **on every row**. No gap between omissions is required. The same proof allows any nondecreasing counter with sublinear growth that increases at each omission.

## One radius for many polynomials

On a finite-dimensional linear family of polynomials, parameters giving bounded weighted coefficients form decreasing subspaces as the integer radius increases. A subspace of minimum dimension is the intersection and detects exactly the entire quotients. Doubling a sufficiently large radius now works for every thin counter. A finite subcover gives a common finite interval of test indices for any compact parameter set avoiding the zero polynomial.

`Spine.mask` constructs counters from Fabry ranks and thickens them one step at a time. `Spine.deep_windows` therefore permits arbitrary depth, starting index and threshold after fixing the radius. The interval can depend on all three. The witnessing index may vary with the polynomial.

The argument proves equivalence. Proving the required large coefficient directly from the Fabry condition is still the missing step.
