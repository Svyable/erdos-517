# First-principles exponential independence and quantitative residue Wronskian pressure

2026-12-12. WRITTEN analytic supporting result, not a resolution of unrestricted Erdős #517. No external literature or claim consulted.

## Spec and scope

Read own canonical formal-conjectures main AGENTS.md blob 0e9ed03d43828254182649b4f99e02c3832305dd, 517.lean blob 41f277cb76d31a525d257cbb79e27149207ec11a and HasGaps.lean blob 9e417ea87f7cc04b88e7e509d35db0f19eba90fb. Research main 5cf834053745f20239324e5d5ca9f10b33d66ce3, Lean v4.35.0-rc2. Source-faithful apex: for strictly increasing exponents n_k with n_k/k tending to infinity, nonzero a_k and HasSum at every complex point, every complex fiber is infinite. As before, finite fiber gives a nonpolynomial normalized F=P exp G (P(0)=1,G(0)=0), via subtracting the value, removing the initial monomial/scalar, factoring finite zeros and integrating the entire logarithmic derivative of the zero-free quotient. Shifts and degree-zero changes preserve zero upper Taylor-support density; counting between consecutive support indices gives equivalence to Fabry. Conversely such a nonpolynomial finite-zero entire function with zero upper density would refute the apex at zero.

Scanned own open PRs through #63 and the existing research/BOREL-RESIDUE-RIGIDITY.md (read only own work, not its external references). Prior #63 exact-head dedicated CI 49062922435 and baseline CI 49062922450 at 307878d9c70d5953a4e92f2b29a330a23ef25a7c succeeded. The existing residue classification explicitly imported exponential independence. The selected gap is to eliminate that imported mathematical dependency in writing and quantify its noncancellation step, so the residue upper budget of #63 can receive genuine lower pressures. The backwards ledger: (A) rule out finite-zero globally sparse F; (B) find a band of moduli with blank returns and a strict joint energy contradiction; (C) produce lower residue pressure from finite-fiber structure; (D) bound the size/order of the Wronskian certificate at moving moduli and compare the actual energy. Here prove (C) with explicit determinant costs, including a first-principles proof of the qualitative residue input, and isolate a sharp quantifier obstruction to a shortcut in (D). (B) and (A) remain open. No GRH transfer or unproved Borel theorem used. This is not a historical priority claim.

## 1. Quantitative noncancellation lemma

Let m>=1, let P_i be nonzero complex polynomials and G_i entire with G_i(0)=0, 1<=i<=m. Set f_i=P_i exp G_i, H=sum_i f_i, and assume the f_i are independent over the complex constants. (This hypothesis will be discharged in the residue application.) For s>0 put

    T(s)=max_i mean_theta (Re G_i(s exp(i theta)))_+.

This is continuous and nondecreasing: the Poisson average of the real part on a larger circle equals its interior value, positive part is convex, and averaging the Poisson kernel in the interior angle gives one. Since G_i(0)=0, the mean of |Re G_i| is twice its positive-part mean. Fourier orthogonality applied to the Taylor series gives

    |g_(i,n)| s^n <= 4 T(s)   (n>=1).                         (1)

Let 1<=r<R, Delta=R-r, and set

    B=max(1,max_i M_(P_i)(R)),
    delta=min(Delta/2, 1/(1+16 T(R) R/Delta^2)),
    K=prod_(k=0)^(m-1) k! delta^(-k),
    C=m! (e B)^m K.

Here M denotes maximum modulus. Define the entire matrix A_(k,i)=exp(-G_i) f_i^(k), 0<=k<m, and D=det A. We will prove that D is not identically zero, and write D(z)=d_v z^v+O(z^(v+1)), d_v!=0. Then

    T(r) <= log^+ M_H(R) + 2 log C - log|d_v| - v log r.    (2)

All constants explicit; the term -v log r must not be confused with a bound independent of the first nonzero determinant coefficient.

Proof of analytic estimates. By (1), for |z|<=r+Delta/2,

    |G_i'(z)| <= 4 T(R) R/(R-(r+Delta/2))^2
               =16 T(R) R/Delta^2.

Hence for |z|=r, |w|<=delta, the segment from z to z+w stays in the above disk and |G_i(z+w)-G_i(z)|<=1. Apply Cauchy's coefficient integral to the analytic function P_i(z+w) exp(G_i(z+w)-G_i(z)) in w. Its modulus is <=e B, giving |A_(k,i)(z)|<= k! delta^(-k) e B. Likewise |H^(k)(z)|<= k! delta^(-k) max(1,M_H(R)). Expanding a determinant by its permutations gives |D(z)|<=C and every determinant with a column replaced by the derivatives H^(k) has modulus <=C max(1,M_H(R)). The equation A(z)(exp G_i(z))_i=(H^(k)(z))_k follows by differentiation of H. Cramer's identity (multiply by the cofactor matrix) gives, away from zeros of D,

    (Re G_i(z))_+ <= log^+ M_H(R)+log C+log^+ (1/|D(z)|).

To bound its last term on average, factor D on a closed disk not meeting a zero on its boundary into z^v times factors (1-z/alpha) at the nonzero interior zeros, times a nonvanishing analytic factor with value d_v at zero. The latter has harmonic log modulus, so its mean is log|d_v|. For an interior alpha, factor r/|alpha| from |1-r exp(i theta)/alpha| and use the convergent logarithm series of a factor with modulus <1 to obtain its mean logarithm log(r/|alpha|)>=0. Consequently the mean log|D| is >=log|d_v|+v log r. Since log^+(1/x)=log^+x-log x, the averaged reciprocal penalty is at most log C-log|d_v|-v log r. This proves (2). At a boundary zero use circles r' increasing to r which avoid zeros, with the same outer radius R; the constants converge, and T is continuous. No minimum-modulus estimate or external logarithmic derivative theorem is used.

Proof D not identically zero. The Wronskian W=det(f_i^(k)) equals exp(sum G_i) D. For independent analytic functions, constant Gaussian elimination on Taylor coefficients produces a basis with strictly increasing initial nonzero degrees n_1<...<n_m: take the least vanishing order in the span and pass to the kernel of the corresponding coefficient functional, reducing the dimension by one at each step. If the initial coefficients are a_i, the Wronskian of this basis has coefficient at degree v=sum n_i-m(m-1)/2 equal to

    (prod_i a_i) det((n_i)_k)_(0<=k<m,1<=i<=m)
      = (prod_i a_i) prod_(i<j)(n_j-n_i) != 0.             (3)

Here (n)_k=n(n-1)...(n-k+1), interpreted as zero for k>n. To check the coefficient, factor z^(n_i) from each column and z^(-k) from row k in formal Laurent series; the remaining constant matrix has the displayed entries. The exponent v is nonnegative since n_i>=i-1. Falling factorial polynomials are monic with degree k, so row subtraction changes their determinant to that of powers. The latter vanishes when two n_i coincide, is divisible by all differences and has exactly their total degree and leading coefficient one, giving the product. The basis change is an invertible constant matrix; thus W and D are not identically zero. Since G_i(0)=0, W and D have the same leading coefficient and order.

## 2. Close the qualitative independence input from first principles

If at least one G_i is nonconstant, (1) gives T(r)>=c r^d for some c>0 and positive integer d. Let U=1+T. There exist arbitrarily large r such that, for R=r+1/U(r),

    U(R)<=2 U(r).                                          (4)

Otherwise starting at a sufficiently large r_0 and iterating r_(j+1)=r_j+1/U(r_j) would give U(r_j)>2^j U(r_0) while r_j<=r_0+2/U(r_0). Continuity on this compact interval contradicts divergence. This argument needs neither a growth order hypothesis nor an exceptional-set theorem.

At such good radii Delta=1/U(r), R<=r+1, T(R)<=2U(r). Thus delta^(-1)=max(2U(r),1+16 T(R) R U(r)^2) <= 1+32 (r+1) U(r)^3 + 2U(r). For fixed m and fixed P_i, log C is bounded by a constant times 1+log r+log U(r), from the exact formula and polynomial growth of B. If H is polynomial, log^+ M_H(R)=O(1+log r). Dropping the nonpositive term -v log r in (2), the right side is O(1+log r+log U(r)); the left side T(r) grows at least like c r^d. Along arbitrarily large good radii this is impossible, since log r=O(log U(r)) and log U(r)/T(r) tends to zero.

Now suppose distinct entire H_i have pairwise nonconstant differences, and a nontrivial rational-coefficient relation sum Q_i exp H_i=0 exists. Clear denominators and choose such a relation with the minimum number of nonzero polynomial coefficients among the given exponentials. There must be at least two terms. Isolate one term and divide by its exponential; absorb exponent constants into the coefficients. The result is H=sum_(i=1)^m P_i exp G_i=-P_0, a nonzero polynomial, with every G_i nonconstant and G_i(0)=0. The f_i=P_i exp G_i are independent over constants: a nontrivial constant relation among them would lift to a relation on fewer original exponentials. This contradicts the preceding estimate. Thus exponentials of entire functions with pairwise nonconstant differences are independent over C(z). The proof above derives the needed special theorem rather than importing it.

## 3. Exact residue classification and positive pressure for fixed moduli

For normalized transcendental F=P exp G, define d as the gcd of the positive degrees of G having nonzero coefficient. This is a positive finite integer since G nonconstant. For q>=1, omega=exp(2 pi i/q), h=gcd(q,d), and any 0<=b<q, write the projection

    R_(b,q)F(z)=(1/q) sum_(j=0)^(q-1) omega^(-bj) F(omega^j z).

Fourier orthogonality selects exactly the exponents congruent to b. Rotations G(omega^j z) and G(omega^k z) agree iff q divides (j-k)d: compare each Taylor coefficient, and note that the gcd of an infinite set of positive integers is already the gcd of some finite subset (successive positive gcds stabilize); use the elementary integer gcd combination. Their constants are equal, so different rotation classes have nonconstant differences. Grouping j=t+u(q/h) yields m=q/h terms P_t(z) exp G(omega^t z), where

    P_t=(h/q) sum_(l congruent b mod h) p_l omega^((l-b)t) z^l.

The grouped polynomials either all vanish or are all nonzero. They vanish precisely when P has no supported l congruent to b modulo h, giving an identically zero projection. Otherwise the preceding independence theorem, including the extra constant exponent zero, shows the projection is not a polynomial and in particular is transcendental entire. This recovers the exact occupied-residue classification in our previous ledger without the imported Borel premise. No bound on first return is inferred.

For each occupied projection the functions f_t in its grouped sum are independent (by the just-proved result). Their T(s) is the same T(s)=mean (Re G(s exp(i theta)))_+ for ALL q and b, by rotation invariance. Define C_(b,q)(r,R), v_(b,q), d_(b,q) by Section 1 for this group, and

    J_(b,q)(r,R)=T(r)-2 log C_(b,q)+log|d_(b,q)|+v_(b,q) log r.

Then whenever J>0, M_(R_(b,q)F)(R)>=exp J. For the anchored residue defect H_(b,q)=R_(b,q)F-a_b z^b, define

    p_q(r,R)= max(0,exp J-|a_b|R^b) if J>0, and 0 otherwise.

The triangle inequality gives M_(H_(b,q))(R)>=p_q. In particular for any FIXED finite family of occupied projections and fixed anchors, (4) supplies common arbitrarily large good radii where all J=T(r)-O(log r+log U(r)) (a lower estimate suffices), so all p_q are strictly positive. The constants are allowed to depend on the finite family and its actual function. This is stronger than mere nonzero residue occupancy, but not uniform for q tending to infinity.

Combine with #63, or derive directly: for q in Q subset [N,2N], fixed b<N, suppose a_(b+kq)=0 for 1<=k<=L. For S>R let t=R/S, rho=t^N, B_q=b+(L+1)q, E=sum_(n>=b+(L+1)N)|a_n|^2 S^(2n). At each modulus independently choose z_q on |z|=R attaining M_(H_(b,q))(R). For each j>=0 the map q -> b+(L+1+j)q is injective, so the vector of normalized defects' j-th terms has Euclidean norm <=rho^j sqrt(E). Sum by the triangle inequality and the convergent geometric series. Consequently

    (1-rho)^2 sum_(q in Q) t^(-2B_q) p_q(r,R)^2 <= E.       (5)

Use p_q=0 for any identically zero projection; if a_b!=0 all these projections are occupied. This is a quantitative lower-pressure/upper-energy interface from first principles. It is a necessary inequality, not an actual contradiction. No hypothesis of independent moduli is used. A genuine upper bound on E still requires entire-function information.

## 4. Exact determinant bottleneck, including a fixed-function adversary

In the special normalized zero-free case P=1 and G'(0)!=0 (hence d=1), the q ungrouped rotations F(omega^j z) have the residue projections as a constant Fourier-transformed basis. Let n_b be the FIRST supported exponent in residue b (including degree zero), for b=0,...,q-1. They all exist by Section 3. The Wronskian leading coefficient of the projections, by (3) without reordering columns, is prod a_(n_b) times the Vandermonde of the distinct n_b. The Fourier change from projections to rotations has determinant of magnitude q^(q/2): its conjugate transpose times itself is q I by geometric orthogonality, and take determinants. For a projection using phase multipliers omega^(-bj)/q on the rotation columns, there is also a factor of magnitude q^(-q). Thus for the unweighted rotation determinant

    v_q=sum_b n_b - q(q-1)/2,
    |d_q|= q^(q/2) prod_b |a_(n_b)| prod_(b<c)|n_c-n_b|.   (6)

For the A-matrix of the actual normalized residue sum, multiply |d_q| by q^(-q); the order is unchanged. This is an exact formula, not a rough estimate. It identifies a circularity: an uncontrolled determinant penalty contains the first-return data the attack is trying to bound.

**Fixed-function obstruction.** Given arbitrary prescribed positive numbers epsilon_q, prescribed finite radii R_q>=1 and integer targets V_q>=0 (one for each q>=3), there exists one transcendental zero-free F=exp G with F(0)=F'(0)=1 and unbounded q_j, for which the unweighted rotation determinant satisfies

    v_(q_j)>=V_(q_j),   |d_(q_j)| R_(q_j)^(v_(q_j)) < epsilon_(q_j).

It can also have support fraction <=1/j throughout arbitrarily long intervals containing [q_j, max_b n_b] and arbitrary following blank windows. Its upper support density is one, not Fabry.

Proof. Start with polynomial log G_1=z and lock degree 1. At stage j>=2 let N_prev be the previous locked cutoff. On |z|<=2j approximate exp G_prev by a Taylor polynomial A of degree M>N_prev, preserving all earlier coefficients exactly, with relative error <delta_j, delta_j=2^(-j-8). The nonvanishing continuous denominator has positive minimum modulus. Take M large enough that (M-N_prev)/(M+1)>=1-1/j, and perturb any zero coefficients in the finite range N_prev<k<=M by sufficiently tiny nonzero amounts so the same error bound holds (first approximate with half the error). Choose q=q_j>M and so large that (M+1)/q<=1/(2j), q>=3, increasing beyond earlier moduli. For each residue not represented in A (in particular every b>M), add one nonzero term c_b z^(H_b) with H_b congruent b mod q, all H_b>=H, where H can be made arbitrarily large. They are distinct by residue. Choose H>=2j(M+1+q), beyond all earlier degrees and large enough to force the sum of first degrees minus q(q-1)/2 >=V_q. There are q or fewer additions. Then n_b are exactly the original first representatives in A or the specified H_b. Choose each c_b small enough that the total new modulus on |z|<=2j is <delta_j min|exp G_prev|. Since q>M+1 there is a new representative; after fixing the other coefficients, take one such coefficient arbitrarily smaller but nonzero. Formula (6) makes the claimed determinant bound hold even after multiplication by the prescribed R_q^v, because v and all other factors are fixed at this choice.

Call the resulting polynomial T. On the disk, |T/exp G_prev-1|<2delta_j. The convergent logarithm series gives L=G_prev+log(T/exp G_prev) with constant zero and |L-G_prev|<=4delta_j. Truncate L through any J_j>=max H_b, including an arbitrarily long blank window of T. Put G_j equal to this polynomial truncation. Its jet through N_prev agrees with G_prev, and exp G_j agrees with T through J_j by formal power series composition. Cauchy's coefficient estimates on radius 2j give sup_(|z|<=j)|G_j-G_prev|<=8delta_j, since the old polynomial has degree <=N_prev. Hence the logs converge locally uniformly to entire G, and all locked jets survive. F=exp G is zero-free, F(0)=F'(0)=1 and infinitely many inserted terms make it transcendental. At every cutoff from q to H-1 support fraction is <=(M+1)/q; from H to J_j it is <=(M+1+q)/H. Both <=1/j. The dense recovery at M ensures upper support density one. Formula (6) is unchanged by later terms because each first representative was locked. This proves the obstruction for one fixed function, not just a different polynomial jet at each modulus.

The adversary disproves uniform control of the determinant size/order from the normalized low jet, an arbitrarily sparse local mask, or prescribed radius scales alone. It does not disprove a bound under GLOBAL zero upper density, does not assert failure of the combined inequality (5) and does not fix the growth T(R_q) of the constructed function. In particular no inference about the true cost relative to T at adaptively chosen good radii is justified by this example.

## 5. Evidence and residual

Exact BigInt checker executed in tool runtime: {"vandermonde":180,"wronskian":108,"cofactor":1200,"fourier":147,"finiteDoubling":600,"blankJet":169}. It tests falling-factorial/Vandermonde identity, actual polynomial Wronskians with higher terms, Cramer's identity, modular Fourier determinant and rotated leading coefficient, finite doubling radius budgets and first-return order. These finite checks are separate from written analytic proof. Local lean/lake not available (node present). Dedicated warning-as-error CI uses pinned repo toolchain, Node replay and named axiom audit of two scalar candidates for doubling and reciprocal comparison. No new analytic theorem is kernel-certified. Exact source statement unchanged.

Next high-leverage target: use ALL-scale zero upper support density and the exact logarithmic coefficient recurrence to control the aggregate corrected determinant penalty 2 log C - log|d_v| - v log r relative to T(r) on a growing band, together with the genuine tail E in (5), or derive another contradiction. Fixed-modulus noncancellation is now established in writing without the external theorem; it supplies no uniform first-return or global density conclusion. The unrestricted problem remains open. No external submission, literature search, priority claim, or solved-status change.
