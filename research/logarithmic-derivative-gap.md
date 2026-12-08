# Logarithmic derivative across Taylor gaps

Research reduction, not a proof of 517.

Suppose F has finitely many zeros. Divide out its zero at the origin, if any, and normalize F(0)=1. Neither operation affects zero-density support. Write F=Q exp(g), Q(0)=1, g(0)=0. Let P_N be its Taylor truncation at a nonzero coefficient of degree N, and let M>N be the next nonzero degree.

In formal power series, F/P_N=1+O(z^M). Therefore log F-log P_N=O(z^M). If the reciprocal roots of P_N are beta_1,...,beta_N, counted with multiplicity, and those of Q are alpha_1,...,alpha_d, then for 1<=k<M,

    sum_i beta_i^k - sum_i alpha_i^k = -k [z^k]g.

For every fixed R>0 the right side is bounded by k M(R,g) R^(-k). Thus every long gap supplies a block of power sums of the reciprocal roots of the truncation that agrees with the fixed finite root multiset to superexponential accuracy in k (uniformly over truncations for which k<M).

This is an exact constraint, not merely a growth estimate. A possible attack is to combine it with power-sum lower bounds that depend on the number of nonzero coefficients rather than the degree N.

Obstacle: ordinary power-sum bounds depend on the number N of roots, and Fabry gaps do not imply M-N comparable to N. Also the reciprocal roots of successive truncations vary, and cancellations may be exact: P_N=1-z^N has vanishing power sums for k not divisible by N. Thus no uniform lower bound on a short block follows from the root radius alone. Any proposed improvement must account for this example and use the nested truncations or the entire logarithm hypothesis.

No novelty or independent verification claimed.
