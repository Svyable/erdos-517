# An exact Hankel reduction of Erdős #517

This is an equivalent coefficient problem, not a solution. It specializes classical [Hadamard pole detection](https://www.numdam.org/item/JMPA_1892_4_8__101_0/) to a logarithmic derivative with residues that record zeros. The proof below needs only a Vandermonde determinant and Cauchy's estimate, and only examines matrix sizes that stop at a full equal-modulus cluster.

## The remaining coefficient problem

Let a_0=1 and let a_n be a complex sequence with limsup |a_n|^(1/n)=0, infinitely many nonzero terms, and support of natural density zero. Compute u_n by the triangular rule
\[
u_n=(n+1)a_{n+1}-\sum_{j=1}^{n}a_j u_{n-j}.
\]
For positive integer k let
\[
D_{k,n}=\det(u_{n+i+j})_{0\le i,j<k}.
\]
**Equivalent target:** for arbitrarily large k, there is an η>0 such that |D_{k,n}|≥η^n for infinitely many n. This involves no unknown factorization or choice of a polynomial that depends on the function. Each D_{k,n} is explicitly computable from the a's through degree n+2k−1. A finite jet cannot certify the required tail rate.

## Exact pole count, including the two directions

For F(z)=∑a_n z^n, the recurrence is exactly the Taylor series of F'/F at zero, by F·(F'/F)=F'. Every zero α≠0 gives a simple pole of F'/F with residue its positive multiplicity μ. The nonzero constant coefficient makes α=0 impossible. In particular p is a count of **distinct** zeros, not their multiplicities.

Fix a disk radius R avoiding all zeros on the boundary. Let α₁,…,α_p be all the zeros inside, with β_j=1/α_j and c_j=−μ_jβ_j, and write
\[
u_n=\sum_{j=1}^p c_j\beta_j^n+e_n.
\]
Subtracting these principal parts leaves a function holomorphic on the disk. Choose a circle of radius s strictly between max |α_j| and R: Cauchy gives e_n=O(s^{−n}). If p≥1, form the p-by-p Hankel matrix. The pure-pole part is Vᵀ diag(c_j β_j^n)V, where V_{ji}=β_j^i. Distinct β_j make V invertible. Conjugating the error by (Vᵀ)⁻¹ and V⁻¹ preserves its entrywise O(s^{−n}) bound; dividing the j-th column by c_jβ_j^n sends this normalized error to zero. Continuity of the determinant gives
\[
D_{p,n}=(1+o(1))(\det V)^2\prod_{j=1}^p c_j\beta_j^n.
\]
The root limit is ∏_{j≤p}|β_j|>0. This avoids assuming the radii themselves are distinct; the cutoff does not split a cluster.

If all zeros form a finite set of size p, the same error is entire and so, for every ε>0, e_n=O(ε^n). For any fixed k>p, the pure-pole Hankel matrix has rank at most p. In the column expansion of the determinant of pure poles plus error, the term taking all pure columns is zero; every remaining term has an error column. The other columns have some fixed exponential bound O(B^n), independent of ε (use the decomposition and the bound with ε=1). The whole determinant is O((ε B^{k−1})^n). As ε is arbitrary, its root limsup is zero. When p=0 this covers every k≥1.

Consequently the supremum of sizes k with positive root limsup is exactly the distinct zero count (supremum of the empty set is 0). For infinitely many zeros, let R increase past arbitrarily many complete modulus clusters. The compact-disk counts p are unbounded and each corresponding rate is positive.

## Translation to the original value question

For an arbitrary Fabry-gap f and any target w, the normalized function
F(z) = (f(z)−w)/(b z^s), where s is the vanishing order at zero and b is the corresponding nonzero coefficient, is entire with F(0)=1. Removing/adding a constant and translating the exponent set by a fixed integer preserve density zero and infinitude. Any zeros removed are at the origin only and do not affect whether the fiber is infinite. Conversely a normalized F with only finitely many zeros gives a failed fiber for f=F−1 at w=−1. This makes the coefficient target equivalent to the unrestricted original problem.

One can also state the missing assertion in recurrence form: the computed u cannot satisfy any nontrivial constant-coefficient linear recurrence modulo a superexponentially decaying error. To see the equivalence, the finite pole expansion is annihilated by the characteristic polynomial ∏(X−β_j), leaving only a superexponential error. In reverse, if ∑_{j=0}^m q_j u_{n+j} has root limsup zero and q_m≠0, then z^m(∑_j q_j z^(−j))F'/F has an entire Taylor series (the first m coefficients are irrelevant). By meromorphic continuation, all poles of F'/F must be zeros of that fixed nonzero polynomial. The obstruction is thus about approximate recurrences with an exceptionally small error, not about rationality or exact vanishing of Hankel determinants.

## Sanity examples

* F=(1−2z)^2(1−3z) gives u_n=−4·2^n−3·3^n, D_{2,n}=12·6^n and D_{k,n}=0 for k>2. The detector returns two, not three.
* The zero-free F=exp(exp z−1) gives u_n=1/n!. All the shifted Hankel determinants are nonzero despite there being no zeros at all:
\[
D_{k,n}=(-1)^{k(k-1)/2}\frac{\prod_{j=1}^{k-1}j!}{\prod_{i=0}^{k-1}(n+i+k-1)!}.
\]
Indeed multiplying row i by (n+i+k−1)! leaves falling-factorial polynomials of degrees k−1−j in n+i+k−1. Reverse the columns and use the monic change of basis to the monomial Vandermonde. The determinants have zero root rate; exact nonvanishing is the wrong target.
* F=sin(z)/z has symmetric zeros ±π, ±2π, … . For k=2m the limit is (π^m m!)^(−2), illustrating completed clusters.

This concentrates the unsolved step into proving geometric survival of arbitrarily large determinants (or ruling out approximate recurrences) from sparse input coefficients. It does not follow from finite determinants being nonzero, from output coefficients having long gaps, or from the rank bound of a finite Taylor section.

## Verification

The [Lean module](../Erdos517/HankelReduction.lean) checks uniqueness of the triangular recurrence, its extraction from the formal derivative identity, the exact Vandermonde and determinant factorizations, and annihilation of geometric moments. The exact hosted source passed five audits with only the standard axioms on Lean 4.33.1 and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`, warnings as errors. The analytic asymptotic and fiber equivalence are written mathematics, not yet end-to-end Lean. Exact rational sanity replay: `python research/hankel-517-check.py`. The application to #517 is a research reduction; the cited pole-detection method is classical.
