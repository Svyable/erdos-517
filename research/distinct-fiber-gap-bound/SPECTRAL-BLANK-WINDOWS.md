# A spectral bound for blank Taylor windows

**Working proof, December 2026.** This is a quantitative finite-fiber refinement related to Erdős #517, not a solution of the unrestricted problem. It strengthens the density bound in PP-0016. Priority is not claimed.

## Theorem

Let P and Q be complex polynomials of degrees m and d respectively, with P ≠ 0 and d ≥ 1. Write b_k for the Taylor coefficients of P exp Q at zero. There are at most **m** nonnegative starts n with b_n = ⋯ = b_{n+d−1} = 0, counting overlapping windows separately. More precisely, every such n is an eigenvalue of a single explicit m-by-m matrix. In particular the eventual gaps between nonzero coefficients are at most d and the lower natural density of the support is at least 1/d. For finite nonempty or empty fibers in the finite-lower-order setting of PP-0016, apply this to f−w: d is the positive integer lower order and m counts the fiber with multiplicity. Subtracting w does not affect the eventual and density conclusions.

### Proof

Write a_k = [z^k] exp Q for k ≥ 0 and set a_k = 0 for k < 0. Put c_j = j[z^j]Q for 1 ≤ j ≤ d. Differentiation gives
\[
k a_k=\sum_{j=1}^d c_j a_{k-j}
\]
for all integers k, including k = 0 and the negative indices under the zero convention. We have a_0 ≠ 0 and c_d ≠ 0.

Fix n ≥ 0. Collect the d+m coefficients a_{n-m},…,a_{n+d-1} into a column, with the first d entries x and the remaining m entries y. This column is not zero. If n−m ≤ 0, it contains a_0. Otherwise if the first d entries were all zero, apply the recurrence at k = n−m+d−1 to get c_d a_{n-m-1}=0; iterate backward until a_0=0, a contradiction.

Write p_j=[z^j]P. If the output window is blank, the convolution gives d equations
\[
0=b_{n+i}=\sum_{k=0}^m p_{m-k}a_{n-m+i+k},\quad 0\le i<d.
\]
In block form this says T x+U y=0. T is upper triangular with all diagonal entries p_m, so x=−T^{-1}U y. In particular y ≠ 0.

Apply the recurrence at k=n−m+d+i for 0 ≤ i<m. Its block form is Vx+(nI+W)y=0. V and W depend only on P,Q,d,m, not on n: put the lag terms on the left, and split the diagonal coefficient k into n and d+i−m. All lagged indices belong to the same input column. Substituting for x gives
\[
\bigl(VT^{-1}U-W\bigr)y = n y.
\]
The characteristic polynomial is monic of degree m, so at most m distinct window starts are possible. For m=0 the argument simply says T x=0 is impossible. In the first N Taylor positions, at least N−d+1−m of the contained d-windows are nonblank (when this quantity is positive); a nonzero coefficient can witness at most d such windows. This gives the density bound.

### Sharpness

Take Q=z^d and P=∑_{j=0}^J (−z^d)^j/j!. The constant coefficient is 1, and the next nonzero coefficient of P exp Q occurs at degree d(J+1): in the variable u=z^d the intermediate coefficients vanish by the binomial theorem and the coefficient of u^{J+1} is (−1)^J/(J+1)!. The initial gap alone contributes dJ=m blank d-windows, so the theorem is sharp for every d with m a multiple of d. For density and eventual gap sharpness take P=1 and Q=z^d.

### Relation to the literature and verification

[Sons (1970)](https://doi.org/10.1112/plms/s3-21.3.525) is prior work for the qualitative finite-lower-order value-distribution consequence, not a priority claim for the bounded-window refinement. [The literature on zero sets of polynomial recurrences](https://arxiv.org/abs/1105.6078) is relevant, but its recurrence hypotheses do not immediately give this degree-m count. A targeted search for the exact window count, the exponential-polynomial support bound, and the characteristic-root reduction turned up related work, but no matching statement in the accessible sources. This is not an exhaustive priority check.

The rational replay builds the matrix from the two blocks, tests eigenspace witnesses in 120 seeded cases and 20 sharp examples, and is not the proof. Lean status is listed separately, so an abstract checked lemma is not confused with a checked analytic theorem.

### Lean receipt

[`Erdos517/SpectralGap.lean`](../../Erdos517/SpectralGap.lean) proves nonvanishing of a recurrence input window, eliminates an invertible first block, identifies the surviving parameter as a root, and proves the degree-m count for the upper-triangular block system. Five standard-axiom audits passed locally on Lean 4.33.1 with Mathlib `0df444a360eaa60ab8c11dca51a86af692955474` and warnings as errors. The complex Taylor extraction, indexing into the two blocks, and sharpness are written mathematical arguments and not yet kernel-checked here. Repository-pin audit is separate. To replay the rational test use `python research/distinct-fiber-gap-bound/spectral-gap-check.py`.
