# Arithmetic rigidity of Taylor support under finite valence

2026-12-08. Written research attack on unrestricted Erdős #517. This is a new lane relative to repository PRs #4–#9, not a claim of historical novelty or a resolution of #517. No Lean proof or build is asserted.

## 1. Analytic input

If a transcendental entire function F has finitely many zeros, factoring the zeros with their finite multiplicities and taking an entire logarithm of the zero-free quotient gives F=P exp(G), P a nonzero polynomial and G nonconstant entire.

We use the classical Borel independence theorem in its rational-coefficient form: if H_i are entire and H_i-H_j is nonconstant for each distinct pair, the functions exp(H_i) are independent over C(z). A reference with the required generality is [Lemma 2.2 of A note on entire functions and their differences (2013)](https://doi.org/10.1186/1029-242X-2013-587). Its small-coefficient hypothesis holds for polynomials or rational functions: their Nevanlinna characteristics are O(log r), whereas T(r,exp H)/log r tends to infinity for every nonconstant entire H. For the latter, choose a nonzero coefficient h_m of positive degree; the Fourier coefficient of Re H on the circle at frequency m has modulus |h_m| r^m/2. Thus the mean of |Re H| is at least this large, and the mean of (Re H)^+ is half the sum of the mean of |Re H| and Re H(0). The lemma has no finite-order hypothesis.

## 2. Residue-class obstruction, with polynomial targets

Let f be transcendental entire with Taylor coefficients a_n. If for some modulus q>=2 and residue b, the set of positive n congruent to b mod q with a_n!=0 is finite and nonempty, then f takes every complex value infinitely often.

Proof. If F=f-w has finitely many zeros, write F=P exp G. For omega=exp(2 pi i/q), the residue projection is
    R_b F(z) = (1/q) sum_{j=0}^{q-1} omega^(-bj) F(omega^j z).
The finite geometric sum selects exactly the exponents n=b mod q; termwise summation is valid by absolute convergence on compact disks. The hypothesis makes this a nonzero polynomial B, since subtracting w cannot eliminate a positive-degree term. Hence
    sum_j omega^(-bj) P(omega^j z) exp(G(omega^j z)) - q B(z) exp(0)=0.
Group exponentials with constant exponent differences, absorbing the constant exponential into the polynomial multiplier. Every rotated G is nonconstant, so the constant exponent group consists only of the term -q B. Borel independence forces B=0, contradiction.

More generally, for any polynomial h, f-h has infinitely many distinct zeros if a residue projection of f-h is a nonzero polynomial. The same proof applies. This gives a polynomial-target extension whenever the chosen class has a supported degree above deg h.

For an infinite prime-supported entire series choose any supported prime p and the class 0 mod p: its only supported positive degree is p. In fact every polynomial target h has infinitely many preimages in the sense f(z)=h(z), by choosing p>deg h. The result allows arbitrary nonzero coefficients and infinite lower order. Taking all primes gives Fabry gaps and divergent reciprocal sum by the prime number theorem and Euler's theorem.

## 3. Exact classification of residue occupancy for a finite-zero function

For F=P exp G as above, let d be the gcd of the positive degrees with nonzero coefficient in G. It is a finite positive integer because G is nonconstant. Put S_P={l>=0 : [z^l]P!=0}. For every q>=1 let h=gcd(q,d). Then
    R_b F is zero identically iff no l in S_P satisfies l=b mod h.
    Otherwise R_b F is transcendental entire.
In particular the occupied residues of the positive Taylor support of F modulo q are precisely the inverse image of S_P mod h under reduction Z/q -> Z/h. Each occupied class contains infinitely many positive Taylor coefficients.

Proof. Rotations G(omega^j z) and G(omega^k z) have the same constant coefficient, so they differ by a constant iff they are identical. Equality holds exactly when q divides (j-k)n for every positive supported n of G, equivalently q divides (j-k)d, equivalently q/h divides j-k. Group j=t+kq/h with 0<=t<q/h and 0<=k<h. Writing P=sum_l p_l z^l, the coefficient of exp(G(omega^t z)) in q R_b F is
    sum_k omega^(-b(t+kq/h)) P(omega^(t+kq/h) z)
    = h sum_{l=b mod h} p_l omega^((l-b)t) z^l.
Distinct monomials cannot cancel, so this polynomial is nonzero exactly when S_P meets the indicated class. In that case Borel independence of the distinct grouped exponentials, also including exp(0), rules out a polynomial R_b F (zero included). Otherwise every multiplier vanishes. This proves the classification.

Consequences for a hypothetical counterexample f to #517 (subtracting w does not change positive support):

* Every occupied class modulo every q is occupied infinitely often.
* Every residue class modulo q is occupied infinitely often if gcd(q,d)=1. In particular, only finitely many prime moduli can have any missing residue.
* In the profinite completion of Z, the closure of the positive support must be exactly the finite union of cylinders l+d Zhat for l in S_P. To verify this, use the preceding formula for every finite modulus q and the basic congruence neighborhoods. The closure is open as well as closed. Every point of it has infinitely many support points in each neighborhood.
* When P is constant the occupied residues are exactly the multiples of gcd(d,q). If d=1 (no rotational symmetry), every progression is occupied infinitely often. The support of exp(exp z-1) is all nonnegative integers and satisfies the latter condition; it is not Fabry.

This eliminates any Fabry support missing a residue modulo infinitely many primes, even if all of its occupied residue classes are infinite. It also eliminates supports having a single isolated positive point in a congruence neighborhood.

## 4. Strict separation from the prior growth-based attacks

Consider f(z)=sum_{p prime} z^p / (log log(p+e^e))^p. The root test gives an entire function, positive coefficients give M_f(r)=f(r) for r>0, and it is in the prime-support class. Put L(r)=log M_f(r). Then
    lim_{r->infty} log log L(r) / r = 1.

For any fixed 0<epsilon<1 take x=exp(exp((1-epsilon)r)). Bertrand's postulate gives a prime p between floor(x) and 2 floor(x) for sufficiently large r. Its denominator log log(p+e^e) is at most (1-epsilon)r+o(1); the individual term is at least c_epsilon^p with c_epsilon>1. Hence L(r)>=c'_epsilon x for large r. For the upper bound set X=ceil(exp(exp((1+epsilon)r))). For n>=X, the term is at most (1+epsilon)^(-n) because log log(n+e^e)>=(1+epsilon)r. The remaining terms are at most r^X (denominators exceed 1), and there are at most X of them. Thus L(r)<=X log r+log(X+O_epsilon(1))+O_epsilon(1). Taking two logarithms and letting epsilon decrease to zero proves the limit.

Consequently L(r)/L(lambda r)->0 for each lambda>1: compare the preceding upper and lower bounds with epsilon so small that 1+epsilon < lambda(1-epsilon). Its lower order and lower hyperorder are infinite. For any C>0 and lambda>1, the prime harmonic sum up to ceil(C L(lambda r)) is asymptotic to log log(C L(lambda r)) ~ lambda r (Mertens' theorem for primes); divided by log r it tends to infinity. The count of primes up to that cutoff exceeds every fixed power of r, already by Bertrand's postulate on disjoint dyadic intervals. Thus neither the polynomial rank count of PR #4 nor the reciprocal growth obstruction or rapid-variation test of PR #5 excludes it. The arithmetic proof does. This comparison is to those particular criteria, not an exhaustive review of other sufficient conditions.

## 5. Precise barrier and a next unrestricted target

Fabry support alone does not imply the arithmetic obstruction. For example, take the union of the primes and intervals [2^(k^2), 2^(k^2)+k] for k>=2. The extra intervals have zero density (their total length up to X is O(log X)); the union has zero density, divergent reciprocal sum, and every residue class modulo every fixed q occurs infinitely often. It is compatible with the classification for d=1 and P constant, but is not shown to be the support of an entire exponential. Giving every supported degree n the coefficient (log log(n+e^e))^(-n) produces an entire test input, not a finite-fiber counterexample.

Quantitative rotation target. Fix a positive supported exponent m. For integers L>=1 and Q>m let
    B_L(Q)={q in [Q,2Q] : a_(m+kq)!=0 for at least one 1<=k<=L}.
For any Fabry support, |B_L(Q)|=o(Q) for each fixed L: for each k the map q->m+kq is injective, so |B_L(Q)|<= L K(m+2LQ), with K(X)=#support up to X. Conversely, if |B_L(Q)|=o(Q) for each fixed L, in particular L=1, then the support has density zero: dyadically decompose [m+1,N] and sum the o(Q) bounds, absorbing finitely many small intervals. Thus proving that a transcendental P exp G has, for some fixed m,L and positive c, |B_L(Q)|>=cQ along arbitrarily large Q would settle #517. This is an equivalent target, not a proof of the crucial assertion.

The residue theorem only guarantees a finite first return for each q; it has no uniform bound on that return. It is not legitimate to infer bounded returns by a compactness argument as q grows. For example exp(T_N log(1+z^m)) is zero-free entire and matches 1+z^m through degree N, giving arbitrary finite blank runs for every chosen modulus. See also [Cinna Davis's global oscillating-density construction](https://itsdavis.com/solved-conjectures/docs/fejer-polya-density-obstruction/): no theorem requiring positive lower support density can be true.

A route worth investigating is quantitative Borel independence for the q rotated exponentials, with constants controlled by low coefficients of a fixed G, rather than arbitrary finite-jet information. No such estimate is proved here. A uniform finite-jet result across all G is false by the preceding example. The needed conclusion only concerns a fixed G on a cofinal sequence of scales, not every Q.

## 6. Verification boundary

Classical dependency: rational-coefficient Borel independence, cited above; finite-zero factorization, roots-of-unity filtering and elementary gcd calculations. The deduction, prime-support application, exact occupancy classification and growth comparison are written mathematics. A targeted search found the classical input but did not establish priority of these corollaries. No Lean proof was attempted in this change; in particular the Borel theorem and its growth hypotheses must not be imported as new axioms to claim a formal solution. Jordan's reported Lean acceptance on 2026-12-07 is still a separate uninspected claim ([tracking record](https://isitsolved.com/claims/3843)). The unrestricted conjecture is not established by this note.
