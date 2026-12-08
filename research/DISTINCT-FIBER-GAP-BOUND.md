# A quantitative Erdős #517 variant: Taylor gaps force distinct preimages

**Written proof, not Lean-checked.** This is a candidate quantitative refinement of the
finite-lower-order case, not a solution of the unrestricted Fabry-gap conjecture.
The closest routes checked were [Pólya's case as recorded by Bloom](https://www.erdosproblems.com/517),
[Sons, Corollary 5](https://doi.org/10.1112/plms/s3-21.3.525), and
[Erdős–Macintyre (1954)](https://www.renyi.hu/~p_erdos/1954-01.pdf).
These checks are not a priority determination.

## Theorem
Let f be transcendental entire with finite lower order λ. Suppose f(z)=w has finitely
many solutions, of which s are nonzero (counted without multiplicity). Write the nonzero
Taylor support of g=f−w as a₀<a₁<⋯. Then λ is a positive integer d and
**aᵢ₊₁−aᵢ ≤ d+s for every i**.

The same bound applies to all successive *positive* Taylor exponents of f, since
subtracting w changes only the constant coefficient. Thus one observed gap G between
positive exponents implies at least max(0,G−λ) distinct nonzero w-points for every w,
with the assertion automatic for infinite fibers. If f(0)=w, add the known point 0
when counting the total fiber. The lower asymptotic density of the Taylor support is
at least 1/(d+s) in the finite-fiber setting.

## Proof
Use the finite-lower-order factorization from the [Lean proof](https://github.com/Svyable/erdos-517/blob/fba8fb2eb9181d55359a0c323e606efcfeb91008/Erdos517/LowerOrder.lean):
g=P exp Q for polynomials P≠0 and Q. This follows by dividing out the finite zero
divisor, taking an entire logarithm, then using growth on arbitrarily large circles and
Cauchy estimates. Since f is transcendental, d=deg Q≥1. The elementary estimate
log M_f(r)=Θ(r^d) follows by bounding Q above on the circle and bounding Re Q below
along a ray where its leading term is positive real. The nonzero polynomial P is
uniformly of size Θ(r^deg P) at large radius, and adding w does not affect these bounds.
Hence λ=d.

Write P(z)=c z^m ∏(z−α_j)^{ℓ_j}, where α_j are the s distinct nonzero roots. Define
D(z)=∏(z−α_j). The logarithmic derivative gives the identity of entire functions
    D(z) z g′(z) = B(z) g(z),
where
    B(z)=zD(z)Q′(z)+mD(z)+z Σ_j ℓ_j D(z)/(z−α_j).
Here D(0)≠0, B(0)=mD(0), and deg B=d+s; the first term has that exact degree
and the others have degree ≤s.

If c_n is the nth Taylor coefficient of g, extend c_n=0 for n<0.
Writing D_j and B_j for polynomial coefficients (zero beyond their degrees) gives
    D_0(n−m)c_n = Σ_{j=1}^{d+s} (B_j−(n−j)D_j)c_{n−j}.
For n>m, its left coefficient is nonzero. If two consecutive nonzero indices have a
gap >d+s, apply the recurrence at the later index; every summand is zero, a contradiction.
The first nonzero index of g is m, so this handles every gap, not just eventual ones.
The counting density follows by iterating aᵢ≤a₀+i(d+s).

The logarithmic-derivative identity has optimal width among polynomial identities of
the form A(z) z g′=C(z)g, A≠0. At each α_j the rational function z g′/g has a genuine
simple pole (its residue is ℓ_j α_j≠0), hence D divides A. At infinity z g′/g has
degree d, so deg C=deg A+d≥s+d. This does not claim optimality among higher-order
recurrences or assert a stronger asymptotic gap formula.

## Sharp examples and boundary check
Take d≥1, J≥0, w=0, and
    f(z)= exp(z^d) E_J(−z^d),      E_J(t)=Σ_{k=0}^J t^k/k!.
For J>0 the J roots of E_J are simple and nonzero: a common root with its derivative
E_{J−1} would be a zero of t^J/J!, contradicting E_J(0)=1. Each gives d distinct
nonzero roots after substitution, so s=dJ (also valid when J=0). The identity
    (d/dt)[exp(t) E_J(−t)] = (−1)^J exp(t)t^J/J!
shows that the coefficient support begins at 0 and then d(J+1)=d+s, attaining the
bound. When s=0 the same examples attain d in every gap; no assertion about recurring
equality for s>0 is needed.

The subtraction of w is necessary if including the first gap out of the constant term:
f=w+z^m exp z with w≠0 and m≥2 has an initial Taylor gap m, but f−w has all gaps 1.
Its unique w-point is at the origin, and it has d=1, s=0.

## Lean next step
Package the coefficient recurrence for independent polynomials D and B with D(0)≠0,
B(0)=mD(0), and a common degree bound. Specialize it via the product over distinct
nonzero roots and reuse the checked finite-lower-order factorization. Keep this branch
separate from the existing Comparator-certified statements until the stronger proof
itself passes Lean.
