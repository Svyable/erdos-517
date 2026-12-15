# Cyclotomic moment masks: a nested obstruction to moment-density rigidity

2026-12-12. WRITTEN construction, not a solution of unrestricted Erdős 517. No external search, claims or GRH assumptions.

## Spec and backwards ledger

Canonical formal-conjectures main AGENTS.md read, blob 0e9ed03d43828254182649b4f99e02c3832305dd. Research repo local AGENTS.md returned 404. Base main 5cf834053745f20239324e5d5ca9f10b33d66ce3; Challenge.lean blob a8f5f31c4ca8ac8cf3e0569374ecec127e31af83. Exact source statement from our formal-conjectures fork main, FormalConjectures/ErdosProblems/517.lean blob 41f277cb76d31a525d257cbb79e27149207ec11a:

    theorem erdos_517 : ∀ {f : ℂ → ℂ} {n : ℕ → ℕ} (hn : HasFabryGaps n)
        {a : ℕ → ℂ} (ha : ∀ k, a k ≠ 0)
        (hf : ∀ z, HasSum (fun k => a k * z ^ n k) (f z)) (z : ℂ),
        {x : ℂ | f x = z}.Infinite

The backwards target is unchanged: finite fiber => after subtracting the value, removing initial monomial and normalizing, transcendental F=P exp G with density-zero Taylor support => contradiction, or construct such an F. Normalization changes only finitely many coefficients and shifts support. Here we attack a necessary ingredient of the moment-density lane in the zero-free subclass P=1. Read main NOTES and prior PR inventory including #6, #13, #16, #18, #37, #41–#47. #16 controls cofinal Taylor sparsity and thin annuli; #47 controls one section's weighted repair energy. Neither supplies the following simultaneous direct/inverse moment mask. This is a new obstruction to a proposed surrogate, not a falsification of those inequalities.

Ranked gaps: (1) quantitative link from actual Taylor support across every intermediate cutoff to weighted log-repair cost; (2) eliminate purely qualitative power-sum sparsity or reflected occupancy as a substitute; (3) exact finite algebra and analytic convergence. Selected (2), since otherwise stronger phase filters can still count the wrong object.

## 1. Exact masks with integer positive multiplicities

Let q>1 be squarefree, phi=number of units mod q, zeta=exp(2 pi i/q). Define

    c(t)=sum_{u mod q, gcd(u,q)=1} zeta^(ut),  w(t)=phi+c(t).

By the Chinese remainder decomposition the first sum is a product over primes p|q of p-1 when p divides t and -1 otherwise: the additive character on each factor is multiplied by a unit, which permutes the nonzero residues. Thus c(t) is a real integer with |c(t)|<=phi. All w(t) are nonnegative integers. The finite geometric sum gives, for every integer m,

    sum_t w(t) zeta^(mt)
       = q phi            if q divides m,
         q                if gcd(m,q)=1,
         0                otherwise.                       (1)

In particular the total multiplicity is q phi, and the trace is invariant under m -> -m. This is a deterministic Fourier identity, not a probabilistic or independence argument.

For an integer j>=1, radius R>0 and unit complex phase u, form a packet of reciprocal roots b by taking all j roots of b^j=R^j u zeta^t with multiplicity w(t) per root. Its signed power sum p_m=sum_b b^m is zero if j does not divide m (the inner j-root character sum). If m=j k, it equals j R^m u^k times the right side of (1) at k. The packet support, for positive and negative m alike, is contained in the periodic mask

    E_j = { m in Z : j|m and (q | m/j or gcd(m/j,q)=1) }.

This mask has exactly phi+1 residues mod j q. Multiplicity scaling and rotation do not enlarge it. In any interval of L consecutive integers the union E_1,...,E_J has at most

    L H_J (phi+1)/q + J(phi+1)                             (2)

members, by partitioning each interval into full periods and one residual segment (even when crossing a period boundary), and summing; H_J=sum_{j=1}^J 1/j. This includes both moment signs with the SAME mask, without independence.

The ratio (phi+1)/q can be made arbitrarily small even if all prime factors of q exceed J. Indeed the product of (1-1/p)^(-1) over p<=M dominates the harmonic sum through M, by expansion of the positive geometric products and unique factorization. The harmonic sum diverges by grouping dyadic blocks. Removing finitely many primes leaves a product tending to infinity. Taking the product q of the remaining primes up to M proves phi/q->0, and q->infinity.

## 2. Arbitrary direct AND inverse finite moment targets, with escape

Fix J, q, 0<lambda<1, arbitrary complex targets A_j,B_j (1<=j<=J). For each 0<r<1 construct finitely many reciprocal roots, all at modulus r or lambda*r, using the masks above. Require p_j=A_j and p_(-j)=B_j for 1<=j<=J.

Induct upward in j. All packets of order j leave signed moments of indices 1,...,j-1 unchanged. Subtract the earlier packets' contributions from the two targets at j, calling the residuals A,B. Take two rotations at radius r, each repeated M times, and two rotations at radius lambda*r, each repeated M times. Let X=M times the sum of the first pair of unit phases, and Y=M times the sum of the other pair. At j the direct and conjugated inverse constraints are exactly

    X + lambda^j Y   = r^(-j) A/(q j),
    X + lambda^(-j) Y = r^j conjugate(B)/(q j).              (3)

Since lambda^(-j)-lambda^j>0, solve uniquely for X,Y by subtraction. Every complex X with |X|<=2M is a sum of two unit phases times M: for X!=0 write v=X/|X|, t=|X|/(2M) and use v(t+i sqrt(1-t^2)), v(t-i sqrt(1-t^2)); for X=0 use 1,-1. Choose M=max(1,ceil(max(|X|,|Y|)/2)). All root multiplicities are positive integers where present. Apply the same representation to Y. Equations (3) hold exactly, including zero targets. Later packets preserve the pair.

The total degree d has an explicit scale bound d<=C r^(-J) with a finite C depending only on q,J,lambda, and the fixed targets (not on r). For clarity, if M_i<=C_i r^(-i) at earlier orders, each earlier packet family contains 4 i q phi M_i roots. Its contributions to p_j and p_(-j) are bounded by that count times r^j and (lambda*r)^(-j), respectively. After scaling the residuals as in (3), both right sides are bounded by a constant times r^(-j), since i<j and r<1. The fixed inverse of the 2x2 matrix in (3), and ceiling plus 1, give M_j<=C_j r^(-j). Starting at j=1 proves the claim by induction; sum 4 j q phi M_j. If A_1=-1 then d r>=1, so d->infinity as r->0. The two bounds are compatible and both are needed below.

Define T(z)=prod_b(1-bz), constant 1. On |z|<1/r, the germ logarithm L_T is

    L_T(z)=-sum_{m>=1} p_m z^m/m.

The proof is the absolutely convergent geometric integral for each factor; multiplicities are included. The reversed polynomial z^d T(1/z)/[z^d]T(z) is prod_b(1-z/b); thus imposing B_1=...=B_J=0 forces EXACT top gap: [z^(d-m)]T=0 for 1<=m<=J (when d>J). This follows by exponentiating its germ logarithm. The low Taylor jet of T is controlled exactly by A_j, not approximately.

Let H be any fixed polynomial with H(0)=0, degree <=J, H'(0)=1, and set A_m=-m[z^m]H, B_m=0. On |z|<=R, rR<1,

    sup |L_T-H| <= d (r R)^(J+1)/(1-rR)
                 <= C r R^(J+1)/(1-rR) -> 0.              (4)

The first inequality follows from the triangle inequality on each root power sum, matching the first J coefficients and dropping the denominator m>=1. Thus the mask construction is compatible with genuine local analytic convergence, not merely finite-jet interpolation. Crucially choose q and lambda BEFORE shrinking r; C can be enormous and is not claimed uniform in either.

## 3. One actual entire function, exact nested sections, thin escape, and moment sparsity

**Theorem (written obstruction).** Given epsilon_l>0 tending to zero and 0<lambda_l<1 tending to one, there exists a single zero-free entire transcendental F=exp G, F(0)=F'(0)=1, with exact Taylor sections T_l of increasing degrees d_l, such that:

* Every root of T_l has modulus either 1/r_l or 1/(lambda_l*r_l), both tending to infinity. The logarithmic annulus width tends to zero.
* The immediately preceding gap at d_l tends to infinity. The low signed direct moments stabilize exactly once the corresponding Taylor coefficient has been fixed; the inverse moments vanish through an increasing J_l.
* For every interval of at least d_l/2 consecutive positive integers, at most epsilon_l times its length can have a nonzero direct OR inverse power sum of T_l. This is uniform over interval location, including adaptive degree-scale intervals.
* The Taylor support of F has **upper density one**. This last requirement deliberately separates moment support from Taylor support; the function is NOT a counterexample to Erdős 517.

Proof. Start G_0=z and d_0=1. At stage l choose J_l>= (l+1)(d_(l-1)+1), and extend G_(l-1) to a polynomial H of degree <=J_l by adding arbitrarily small coefficients at degrees d_(l-1)+1,...,J_l. Choose them recursively so every one of those coefficients of exp H is nonzero: the coefficient at degree m equals the newly chosen coefficient of H plus a fixed polynomial in earlier coefficients, since H(0)=0. Avoid the unique forbidden value while making the sup norm of H-G_(l-1) on |z|<=2l less than 2^(-l-4). In particular H'(0)=1. Previously fixed jets are untouched.

Choose q_l squarefree so H_(J_l) (phi(q_l)+1)/q_l <= epsilon_l/2 (here H_(J_l) denotes the harmonic sum, not the polynomial H). Fix lambda=lambda_l. Apply Section 2 to this H and J_l. By d>=1/r, choose r=r_l small enough that d>2J_l, 1/r>2l, J_l(phi+1)<=epsilon_l*d/4, and the bound (4) on |z|<=2l is <=2^(-l-4). These choices are simultaneous because (4) tends to zero. Then (2) gives the asserted uniform interval fraction for L>=d/2. The two-radius root claim and exact gap follow directly.

Set G_l to the Taylor truncation of L_T through d. Since H has degree <=J_l<d, Cauchy's coefficient bound for L_T-H on radius 2l yields sup |G_l-H| on radius l <= 2*2^(-l-4). Thus sup |G_l-G_(l-1)| on radius l <=3*2^(-l-4). These differences are summable on each fixed disk, giving an entire G as uniform compact limit. G_l agrees with G_(l-1) through d_(l-1) and therefore every earlier coefficient is exactly preserved in the limit (Cauchy's integral formula). Exponentiation of the exact germ jets proves [z^m]F=[z^m]T_l for every m<=d_l. In particular each d_l is supported and the preceding J_l coefficients are zero. The nonzero dense block d_(l-1)+1,...,J_l persists, so at J_l the support fraction is >=1-d_(l-1)/J_l ->1. The upper density is one. No lower-density assertion is needed.

## 4. Exact implication and frontier

This refutes any universal implication from exact nestedness, escape, thin annuli, stabilized arbitrary low direct power sums, vanishing top-gap inverse moments, AND vanishing degree-scale nonzero-moment fraction to exclusion of zero-free entire functions. The masks transport simultaneously across positive/negative moment indices and every interval; even a maximal exceptional-set COUNT cannot separate this construction from a hypothetical finite-fiber model. It does not refute a weighted estimate, and we make no assertion that every relevant root moment of a Fabry function has sparse support. The existing #47 budget involves actual repair coefficients of F, not just its section's log moments; our dense intermediate block is exactly where the construction spends Taylor support. The construction does not transfer a GRH theorem or Borel premise.

Remaining exact wall: rule out all normalized transcendental P exp G with zero-density **Taylor** support (or build one). A useful next flip is to show, using actual all-cutoff Taylor sparsity, a lower bound on repair support or a coupled weighted defect that cannot be satisfied by the integer-mask spectra and their possibly huge radial-layer amplitudes. Do not substitute log-moment occupancy for Taylor occupancy; do not promote cofinal sparsity or the above written obstruction to a solution.

Verification boundary: both ordinary Python and python -O exact checker runs passed 2988 cyclotomic packet moments, 720 interval bounds, 432 two-radius/phase systems, 240 actual polynomial moment pairs. Checker blob cfeabdcd2e640530a2cacfed041eac9ce381f5a0. The finite real/complex algebra Lean file is a candidate, with warning-as-error and named axiom audits in CI; local Lean/Lake unavailable. Neither the finite core nor analytic construction is asserted kernel-certified until corresponding receipts exist. No external submission, merge, novelty priority, or full resolution.
