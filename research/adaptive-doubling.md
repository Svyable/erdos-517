# Adaptive doubling obstruction

Research note; not a solution of 517, not independently reviewed. Uses the Turán–Harnack estimate in turan-hyperorder.md.

Let F be transcendental entire with finitely many zeros, A its Taylor support count, L(t)=log M(exp(t),F). For all sufficiently large t, and 0<h<=1 with L(t+h)<=2L(t) and exp(-L(t))/h<=1/2, the preceding proof gives absolute constants c,C>0 such that

    c L(t) <= A(ceil(3 L(t)/h)) log(C/h).

Indeed the harmonic mean is o(L), Harnack gives a low-modulus set of normalized measure >= c' h, and the Cauchy tail is <= exp(-L)/(exp(h)-1) <= 1/2. Turán–Nazarov then gives the estimate. Constants are independent of h and t; the threshold in t can depend on F.

## Dyadic inverse growth

Choose t_j with L(t_j)=2^j, for all sufficiently large integers j. These exist and are unique since L is continuous, strictly increasing for a nonconstant entire function, and unbounded. Write d_j=t_{j+1}-t_j. For any sequence 0<h_j<=1 satisfying exp(-2^j)/h_j<=1/2 and

    A(ceil(3*2^j/h_j)) log(C/h_j) = o(2^j),

we must have d_j<h_j eventually. Otherwise L(t_j+h_j)<=2 L(t_j) and the estimate contradicts the displayed little-o condition. In particular

    t_j <= O(1) + sum_{i<j} h_i.

If the sum converges, there can be no such F. If it diverges, it supplies a quantitative necessary growth condition without assuming any order in advance.

## Example: borderline non-Fejer support

Suppose A(x)=O(x/log x). Choose h_j=D log(j)/j, for a sufficiently large fixed D (ignore initial j). Then

    A(ceil(3*2^j/h_j)) log(C/h_j) <= (B/D) 2^j

for a constant B depending on the support bound and absolute constants. Choose D so B/D<c. The same contradiction works with this strict constant bound in place of little-o. Consequently d_j<h_j eventually and t_j=O((log j)^2). For arbitrary t between t_j and t_{j+1}, log log L(t)>=log j+O(1), and t<=O((log j)^2). Hence

    liminf_{r->infinity} log log log M(r,F)/sqrt(log r) > 0.

In particular, if A(x)=O(x/log x) and the last liminf is zero, every value is assumed infinitely often (subtracting a constant changes A by at most one and does not affect this growth condition). This includes functions of infinite lower order with sufficiently slow triple-log growth.

## Exact remaining obstruction

For A(x)=o(x) alone, a fixed h gives the inequality's contradiction, and hence d_j->0. This only forces infinite lower order. To conclude the full conjecture via this approach one needs summable bounds on d_j, or an independent restriction on the joint behavior of support and growth. No such bound follows from the current estimate for arbitrary zero-density support. The adaptive argument does not resolve that obstruction.
