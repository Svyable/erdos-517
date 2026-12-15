# Two-frequency chord transport: an all-angular-law obstruction

2026-12-13. WRITTEN supporting theorem / obstruction, not an unrestricted resolution.

## Scan, exact spec and gap ledger

Canonical Svyable/formal-conjectures AGENTS.md on main read (blob 0e9ed03d43828254182649b4f99e02c3832305dd). Source-faithful FormalConjectures/ErdosProblems/517.lean on main (blob 41f277cb76d31a525d257cbb79e27149207ec11a): strictly increasing natural n_k, n_k/k -> infinity, all a_k nonzero, HasSum(a_k z^n_k) at every complex z; every fiber infinite. Own main 5cf834053745f20239324e5d5ca9f10b33d66ce3, Challenge.lean a8f5f31c4ca8ac8cf3e0569374ecec127e31af83 (finite-order statement, not unrestricted proof), Lean v4.35.0-rc2. Own root AGENTS.md absent. Read ten latest own PRs through #69 and its full PROOF.md at 3eda46208406427ddf5328c36d1d3ee651104c87; both workflows 49094100988 and 49094100814 returned success for that head. Own PR searches for Bezout and chord transport empty; not a proof of novelty outside those results. No external searches or claims.

Apex dependency: if a finite fiber exists, subtract its value, remove its finite order zero at 0 and normalize the constant. The support stays zero upper density: with increasing supported degrees, at N between n_k and n_(k+1), count/N <=(k+1)/n_k -> 0. Finite shifts/edits preserve that limit. Factor the finitely many remaining roots into P, P(0)=1; integrate the entire logarithmic derivative of the zero-free quotient to obtain G, G(0)=0, hence F=P exp G nonpolynomial. Conversely any nonpolynomial entire F=P exp G with zero upper support density gives a counterexample at zero (enumerating its support yields n_k/k -> infinity). This is the prior written reduction, not a newly kernel-certified implication. Exact residual rigidity: every such nonpolynomial F has positive limsup support count/N.

Rank gaps: (1) rigidity itself; (2) simultaneous true coefficient product, tail energy, angular cost at one radius of one fixed hypothetical F; (3) whether a change of angular distribution alone can eliminate the coherence/separation tradeoff from #68-69. This round targets (3), for *all* angular distributions including arbitrary shift tuples, using an exact transport metric. The selected gap was isolated before proof; no GRH premise crosses.

## 1. Fourier-to-chord transport

Let u(theta)=Re G(r exp(i theta)), r>0, G(0)=0, and h_0,...,h_(s-1) any real shifts, s>=2. Define A=mean_theta max_j u(theta+h_j). This equals mean(max_j[u(theta+h_j)-u(theta+h_0)]), so A>=0 and is #69's A(h) for geometric shifts h_j=jh.

For any pair i,j, mean max(u_i,u_j)=mean |u_i-u_j|/2 <= A, since both means vanish. The positive m-th Fourier coefficient of u_i-u_j equals g_m r^m (exp(i m h_i)-exp(i m h_j))/2, by entire Taylor convergence. Its absolute value is at most mean |u_i-u_j|. Thus, whenever g_m!=0,

  |1-exp(i m(h_i-h_j))| <= 4 A/(|g_m| r^m).          (1)

For unit complex z,w, |1-zw| <= |1-z|+|1-w| by triangle; |1-z^(-1)|=|1-z|. For any finite integer relation d=sum_m c_m m,

  |1-exp(i d(h_i-h_j))| <= 4 A sum_m |c_m|/(|g_m| r^m).    (2)

In particular two large log modes with frequencies J and J+d, amplitudes >=lambda, transport coherence to the *low* difference d even when both lie beyond any prescribed cutoff M. The cost bound is 8 A/lambda, independent of J. This is not a claim about low-frequency energy or about independent exceptional events.

## 2. Arbitrary shift determinant bound

Take supported prefix degrees 0=n_0<n_1<...<n_(s-1), d=gcd(n_1,...,n_(s-1))>=1, e_j=n_j/d. Put x_i=exp(i d h_i), Delta=det[x_i^e_j]_(i,j). Let D=s(s-1)/2 and define the explicit positive integer

  B= sum_(permutations pi of 0,...,s-1) prod_(j=0)^(s-1) binom(e_(pi(j)), j),

where binom(e,j)=0 for j>e. B>=1 since e_j>=j.

For distinct x_i, subtract earlier Newton interpolation rows to turn row j into the j-th divided difference at x_0,...,x_j. The transformation is lower triangular with diagonal 1/prod_(i<j)(x_j-x_i): this follows inductively from the divided difference recurrence, starting with evaluation at x_j. Hence the determinant of the new matrix is Delta/prod_(i<j)(x_j-x_i). For the monomial x^e the j-th divided difference is zero if e<j and otherwise the sum of all monomials of total degree e-j in x_0,...,x_j. Indeed, taking divided differences in the formal series (1-xt)^(-1), the recurrence gives t^j/prod_(i=0)^j(1-x_i t); compare coefficients. There are binom(e,j) summands, each of modulus one. Expand the new determinant by permutations to obtain

  |Delta| <= B prod_(i<j)|x_j-x_i|.                  (3)

Coincident x_i give two equal rows, so (3) holds there too. No nonsingularity assumption needed for (3).

If the two log modes J and J+d both have amplitude >=lambda, combine (2)-(3):

  |Delta| <= B (8 A/lambda)^D.                       (4)

For nonsingular Delta we have A>0. Define angular cost C_ang=s A-log|Delta|, precisely the angular contribution of #68-69 for a geometric shift tuple. From (4) and minimizing s a-D log a over a>0 (derivative s-D/a, minimum a=D/s),

  C_ang >= D log lambda + D(1+log(s/(8D))) - log B.   (5)

Singular Delta has infinite loss and is excluded from the original determinant inequality. The bound holds pointwise for *all* shift tuples, hence for every probability law supported on admissible tuples, regardless of how it depends on F or the radius. It also applies to the geometric tuple h_j=jh without changing any other term of #69. For arbitrary tuples this is an angular determinant estimate, not a claim that all other terms of #69 have been generalized.

The proof transfers exact symmetry defect into an explicit determinant obstruction. It controls even adaptive grid/jitter choices; the high modes need not be jointly invariant on any candidate grid.

## 3. Entire adversary and matching upper bound

Fix any polynomial T(z)=1+sum_(j=1)^(s-1) a_(n_j) z^n_j with nonzero displayed coefficients, r>0, and arbitrarily large finite M>=n_(s-1). In the formal series ring define G0=[log T]_(<=M), a polynomial (use sum_(k=1)^M (-1)^(k+1)(T-1)^k/k truncated). By the analytic logarithm near zero, exp G0 agrees with T through M. Fix J>M and set

  F_lambda(z)=exp(G0(z)+lambda(z/r)^J+lambda(z/r)^(J+d)), lambda>0.

This is genuine zero-free entire, has exactly the prescribed prefix and blank window through M, and its two high log amplitudes equal lambda. Thus (5) holds for every angular law, uniformly in J in the lower bound. It disproves the shortcut that adaptive cyclic/jitter averaging can always keep angular cost bounded while the logarithmic mass of high modes grows, even for locked sparse Taylor sections. A single invariant monomial from #69 did not rule out changing the grid; two high modes now force low-gap coherence for *every* grid.

The lower logarithmic order is sharp for this family with fixed J. Take h_j=j h, h=1/(lambda(J+d)). With M0=sup|d/dtheta Re G0(r exp(i theta))| finite, the mean max difference A is at most (s-1)h[M0+lambda(2J+d)] <=2(s-1)+(s-1)M0/[lambda(J+d)]. For all sufficiently large lambda, h(n_j-n_i) lies in (0,pi] for all i<j; the geometric determinant is the Vandermonde in exp(i n_j h). Concavity of sin on [0,pi/2] gives each chord >=(2/pi)h(n_j-n_i). Therefore C_ang <= D log lambda + O_(T,r,M,J,s)(1). Together with (5),

  inf_(admissible shift tuples) C_ang = D log lambda + O_(T,r,M,J,s)(1).

The same asymptotic holds if the infimum is restricted to geometric tuples. This conclusion concerns angular cost only, not total pressure or T(r); indeed the latter and true Taylor energy may grow much faster. Each F_lambda is an exponential of a polynomial, not a Fabry counterexample. This family varies F and cannot be used to assert failure of a lemma about one fixed globally sparse F at all sufficiently large radii.

## 4. Certification boundary and residual

Exact finite tests in check.js replay two-mode chord transport and the generalized determinant envelope with rational points of the unit circle, including collisions. The Lean candidate only checks the elementary complex chord transport (and a squared scalar envelope); no formal Fourier analysis, divided differences, or entire-function theorem is claimed. Local Lean/Lake unavailable; dedicated CI must build with warnings as errors and audit named declarations at the new immutable head. Prior green CI does not transfer. No new mathematical dependency, external submission, or solved-status edit.

Residual: either exploit global zero upper support density to exclude simultaneous high log modes with low-gap relations at the actual good radii (including true coefficient energy/product), or devise a different rigidity mechanism. In particular, changing the law alone cannot remove (5) on all finite-jet adversaries. The exact full problem remains open.