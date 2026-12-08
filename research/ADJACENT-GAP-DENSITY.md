# Beyond the single gap: adjacent-gap exclusion and exact residue tails

A written extension of [the distinct-fiber bound](DISTINCT-FIBER-GAP-BOUND.md).
No Lean replay or priority claim for this extension. The unrestricted #517 is not addressed.

## 1. Two adjacent gaps cannot both be long
Keep the notation of the first note: g=f−w=P exp Q, d=deg Q≥1, s=# distinct
nonzero w-points, L=d+s, D squarefree, and D z g′=Bg. Extend polynomial
coefficients by zero. Write a_i for the nonzero Taylor indices of g. At the
central index n=a_i let a=n−a_{i−1}, b=a_{i+1}−n.

Call j∈{1,…,L} active when (D_j,B_j)≠(0,0). For any active j satisfying
                      L−a < j < b,
the equation at Taylor index n+j has exactly one potentially nonzero term,
namely the central coefficient multiplied by B_j−nD_j. Indeed n+j is before
the next nonzero index, and n+j−L is after the previous one. Thus the pattern
forces B_j=nD_j. For a fixed active lag there is at most one exceptional
central index n (and none if D_j=0). There are only finitely many active lags.

In particular, if s>0, lag j=s is active since D_s≠0. Apart from at most one
central index we have
              a>d  ⇒  b≤s       (equivalently b>s ⇒ a≤d).
A gap as wide as L must therefore be preceded by a gap at most d and followed
by one at most s, up to the indicated exception. If all lags are active,
the forbidden open interval gives the stronger eventual bound a+b≤L+1.

## 2. Improved universal density
Put M=max(d,s), m=min(d,s). If m=0, the first note already gives mean gap ≤d.
Otherwise each gap >M pairs with one of size at most m: its right neighbor if
d≥s, its left neighbor if s≥d. Ignore a finite initial segment to remove the
exception and at most one boundary gap in any long finite prefix. The pairs
are disjoint (their small partners are never large). A pair totals ≤L+m=M+2m;
unpaired gaps are ≤M. Therefore, for the counting function
N(X)=#{i:a_i≤X},
             liminf N(X)/X ≥ 1 / max(M,(M+2m)/2).
This strictly improves 1/(d+s) whenever d,s>0. In particular if d≥2s the
lower density is ≥1/d independent of multiplicities and of s within that range.
If every lag is active, summing the pair bound over overlapping adjacent gaps
gives the alternative lower density 2/(d+s+1).

For a particular D,B the finite graph on gap sizes 1,…,L has an edge a→b
exactly when the integer interval (L−a,b) has no active lag. After the finitely
many exceptions, the gap sequence is a path in this graph. Weight an edge
a→b by b. Decomposing a finite path into cycles and a simple path bounds its
asymptotic mean by the maximum cycle mean. This is a necessary test, not a
claim that graph paths are realizable by an entire function.

## 3. Exact tail for a monomial exponent, including every order-one case
Suppose Q(z)=c+q z^d with q≠0. For each r=0,…,d−1, let p_{r+jd} be the
coefficients of P, and let n=r+kd. For k sufficiently large the coefficient
of g at n equals
   (exp(c) q^k/k!) · Σ_j p_{r+jd} q^(−j) (k)_j,
where (k)_j=k(k−1)…(k−j+1), and j ranges over the finite support of P in
residue r. The falling factorials have distinct degrees and leading
coefficient 1, so the sum is a nonzero polynomial exactly when P has a
nonzero coefficient in that residue. It then vanishes at only finitely
many integers k. Consequently:

- The Taylor support eventually equals the union of exactly the residues
  occupied by P; its density is their number divided by d.
- The eventual gap pattern is the cyclic spacing of those residues, and
  the largest gap is ≤d. For d=1 every sufficiently late coefficient is
  nonzero, regardless of the number or multiplicity of w-points.
- Adding w changes only the constant term, so these tail conclusions also
  hold for f. The earlier single-gap examples with a gap of d+s have it
  at the beginning, not recurring in these tails.

The universal lower bound 1/d is attained at s=0 by P=z^m and Q=q z^d.
For s>0 no sharpness at a fixed pair (d,s) is asserted.

A concrete next question is whether every P exp Q with deg Q=d has lower
support density at least 1/d. The monomial case settles it and the
adjacent-gap argument settles d≥2s. The remaining cases require information
not present in a one-gap argument. In particular, the graph only screens
coefficient patterns; it does not settle their realizability.
