# Sharp Mahler derivative contraction by orthogonal compression

Scope: written first-principles proof of the missing sharp M3 inequality, not a kernel certificate or a solution of #517. Canonical AGENTS.md main blob 6f3b9eab03dd442afa5014603b950a9f7841450e read. Challenge.lean main blob a8f5f31c4ca8ac8cf3e0569374ecec127e31af83: retain HasFabryGaps, all nonzero coefficients, HasSum at every complex point, and infinite fiber at every value; remove only hord from finite_order. No external search or claims used.

Backward ledger: finite fiber -> normalized P exp G -> sparse Taylor sections -> sharp rank/Mahler elimination -> quantitative growth/support contradiction. The final unrestricted growth/support bridge remains open. PR #19 establishes only the weak derivative inequality and identifies critical-point majorization as missing; PR #20 handles polynomial Rouche. PR #18 concerns annulus transport, not this lemma. This attack supplies an explicit elementary derivation of the sharp M3 input, without subharmonic theory or an imported majorization theorem. It does not duplicate the weak Lean proof. 

## Exact lemma

For a complex polynomial Q of degree n>=1, define M(Q)=|a_n| product_i max(1,|alpha_i|), with roots counted with multiplicity. Then M(Q')<=n M(Q). Degree zero and zero polynomial have zero derivative and satisfy the inequality with M(0)=0.

Let D=diag(alpha_1,...,alpha_n), v=(1,...,1)/sqrt(n), H=v-perp. Choose an orthonormal basis of H and let U be the n by n-1 matrix of its columns. Put B=U* D U, where star is conjugate transpose. The polynomial det(z I-B) equals Q'(z)/(n a_n).

Proof: complete U by v to a unitary matrix V. The bottom-right cofactor of V*(zI-D)V is det(zI-B). For z outside the finite root set, the inverse formula for this cofactor gives
 det(zI-B)=det(zI-D) v*(zI-D)^(-1)v
 = (1/n) sum_i product_(j != i)(z-alpha_j).
Both sides are polynomials, hence agree everywhere, including repeated roots. This also works for n=1 with empty determinant 1.

## Direct partial-product bound (no majorization input)

Order the eigenvalues beta_i of B by decreasing modulus. For each k<=n-1 there exists an invariant k-dimensional subspace E with determinant of B restricted to E equal to product_(i<=k) beta_i. To see this, choose a unit eigenvector for beta_1, extend to an orthonormal basis, and write B in upper block triangular form with that eigenvalue first. The remaining block has the remaining eigenvalues by determinant factorization. Repeat on that block in the desired order. The first k columns span E. This construction requires only existence of complex roots and Gram-Schmidt; no normality of B.

Let W have orthonormal columns spanning E, and X=UW. Then X*X=I_k and W*BW=X*DX. By expanding determinants multilinearly (Cauchy-Binet),
 det(X*DX)=sum_(I subset {1,...,n}, |I|=k) |det X_I|^2 product_(i in I) alpha_i.
Here X_I is the square matrix of rows indexed by I in increasing order. The identity follows by expanding the determinant of a product, grouping tuples of row indices: repeated indices cancel by alternation, and the permutations of each distinct tuple yield the two minors. Applying the same identity with D=I gives sum_I |det X_I|^2=det(X*X)=1. Thus the determinant is a convex combination of products of k original roots. Taking absolute values,
 product_(i<=k)|beta_i| <= max_(|I|=k) product_(i in I)|alpha_i|.
This is the full multiplicative partial-product inequality, including zero roots and repeated roots, derived directly.

Take k to be the number of beta_i with modulus >1. If k=0 use the empty product 1. Otherwise the preceding bound is at most product_i max(1,|alpha_i|). Since the leading coefficient of Q' is n a_n, the desired sharp Mahler inequality follows. Equality holds for Q=(z-a)^n when |a|>=1, and also when |a|<=1.

## Verification and residual target

The proof uses only finite-dimensional complex linear algebra, determinant expansion, and the root-product definition. No subharmonic API, external theorem about critical-point majorization, or growth assumption is required. Formalization target: construct U via an orthonormal basis of v-perp; prove the cofactor identity by invertibility off the root set; obtain ordered invariant flags by induction; prove the displayed minor convex combination using Cauchy-Binet; then apply the root-product Mahler interface from M3. These are explicit missing Lean bridges, not asserted available declarations. No Lean build or axiom audit of this proof was performed. The sharp inequality is a written supporting lemma, not a certified reduction of the full conjecture. Queue the sharp Lean bridge and the unrestricted support-growth obstruction separately. No publication or third-party contact.
