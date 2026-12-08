# Two-center rigidity for finite exceptional fibers

**Statement.** Let \(f\) be transcendental entire. Call \(a\in\mathbb C\) a sparse-residue center if some arithmetic progression of degrees (modulus at least two) contains only finitely many nonzero Taylor coefficients of \(f(a+z)\). This definition permits finitely many nonzero coefficients in the progression; it is unchanged by adding or subtracting any polynomial.

1. If \(f\) has two distinct sparse-residue centers, then for every polynomial \(h\), the equation \(f(z)=h(z)\) has either no solutions or infinitely many distinct solutions.
2. If one of those two centers has a witnessing **odd modulus**, or there are three noncollinear sparse-residue centers, then \(f(z)=h(z)\) has infinitely many distinct solutions for every polynomial \(h\).
3. In the finite-fiber case of item 1, \(f-h\) is zero-free; the set of all sparse-residue centers is exactly \(a+\frac12\Lambda\), where \(a\) is any such center and \(\Lambda\) is the nonzero cyclic period group of an entire logarithm of \(f-h\).

These are additional sufficient conditions, not implications of Fabry gaps. The exact residue theorem and its classical [Borel independence input](https://doi.org/10.1186/1029-242X-2013-587) are recorded in [Borel residue rigidity](BOREL-RESIDUE-RIGIDITY.md).

## Proof

Suppose \(F=f-h\) has finitely many zeros, and write \(F=P\exp G\), where \(P\ne0\) is a polynomial and \(G\) is nonconstant entire. At a sparse-residue center \(a\), apply the exact residue theorem to \(F(a+z)=P(a+z)\exp(G(a+z))\). A residue of finite occupancy must be empty. If its modulus is \(q\), the theorem gives \(m=\gcd(q,d_a)>1\), where \(d_a\) is the gcd of the positive Taylor degrees of \(G(a+z)\). Thus \(G\) is invariant under the rotation \(R(z)=u z+(1-u)a\) by a primitive \(m\)-th root \(u\). If \(m=2\), the missing class also forces all Taylor monomials of \(P(a+z)\) to have the other parity.

For two distinct centers \(a,b\), take rotations \(R,S\) with multipliers \(u,v\ne1\). The two compositions differ by translation through \(\tau=(1-u)(1-v)(a-b)\ne0\). Because \(SR\) is onto and \(G\) is invariant under both compositions, \(\tau\) is a period. A rotation of multiplier \(u\) sends a period \(\tau\) to \(u\tau\), by conjugating the translation. If *any* sparse-residue center admits a nonreal multiplier, these two real-linearly independent periods would make \(G\) bounded on a compact fundamental parallelogram and hence constant by Liouville. So all witnessing \(m\) are two. In particular no odd modulus can witness at any center.

It follows that \(P(2a-z)=sP(z)\) and \(P(2b-z)=rP(z)\) for signs \(s,r\in\{1,-1\}\). Composing twice makes \(4(a-b)\ne0\) a period of \(P\). A polynomial with any nonzero period is constant: subtract its value at zero and use its infinitely many roots \(n\cdot4(a-b)\). Thus \(F\) has no zeros, proving item 1.

For completeness, all periods of \(G\) lie on one real line (otherwise Liouville applies again), and the period subgroup is discrete, since nonzero periods approaching zero would force \(G'=0\) by the difference quotient. So it is a nonzero cyclic group \(\Lambda\). Composing half-turns shows every sparse-residue center \(b\) satisfies \(2(b-a)\in\Lambda\). Conversely, for every such \(b\), the half-turn about \(b\) preserves \(G\) and hence \(F\); every positive odd Taylor coefficient of \(F(b+z)\) vanishes. The corresponding odd class of \(f(b+z)\) is therefore finite because \(h\) is polynomial. This proves item 3 and excludes three noncollinear centers, completing item 2.

## Sharpness and certification

- \(f(z)=\exp(\cosh z)\), \(h=0\), has sparse-residue centers on \(\pi i\mathbb Z\) and omits zero: two centers alone cannot give full surjectivity. The period assertions used here need only the explicit \(2\pi i\) period and reflection symmetry, not a computation of the full period group.
- \(f(z)=z\exp(z^3)\), \(h=0\), has one center with missing classes modulo 3, yet takes zero only once.
- Arbitrary zero-density support need not omit any class. [The arithmetic-residue note](BOREL-RESIDUE-RIGIDITY.md#5-precise-barrier-and-a-next-unrestricted-target) gives zero-density support with every congruence class occupied infinitely often. Neither this theorem nor the two examples resolve the general conjecture.

[Erdos517/CenterRigidity.lean](../Erdos517/CenterRigidity.lean) verifies the period operations and the two-parities polynomial lemma. Classic Borel independence, the analytic reflection/occupancy bridge, and the Liouville classification are written proofs, not dependencies discharged by Lean in this file. No priority claim.
