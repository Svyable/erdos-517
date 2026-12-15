# Linear-jet-normalized elimination and transport of Jensen depth

2026-12-12. WRITTEN supporting theorem and adversarial obstruction, not an unrestricted #517 resolution. Exact finite rational tests and Lean scalar candidates are separate from the analytic proof.

## Spec and gap ledger

Canonical formal-conjectures main AGENTS.md blob 0e9ed03d43828254182649b4f99e02c3832305dd; exact unrestricted FormalConjectures/ErdosProblems/517.lean blob 41f277cb76d31a525d257cbb79e27149207ec11a. Research base 5cf834053745f20239324e5d5ca9f10b33d66ce3. Full target: strictly increasing n_k with n_k/k→∞, nonzero a_k and a series sum at every complex z, every complex fiber infinite. Backwards: finite fiber -> F=P exp G after factoring finite zeros; remove initial monomial and scale to a_0=1 -> exclude zero upper Taylor support density for nonpolynomial F. Last implication open. The normalization shifts degrees by a fixed integer and changes at most finitely many terms, preserving density zero.

Screened recent own PRs through #51 and read own Challenge, NOTES, BOREL-RESIDUE-RIGIDITY, RANK-TRUNCATION, ADJACENT-GAP-DENSITY, RECIPROCAL-REFLECTION-DEFECT, DYADIC-ANNULUS-WALL, barrier and Mahler notes, exact #51 proof and main MahlerDerivativeSharp and Biernacki declarations. #51 exact-head two workflows successful. The moving-tag Jensen bound in #51 eliminates all higher terms and keeps one coefficient. Here retain the entire lower section, exactly preserve the linear jet, and use a second moment of the reciprocal support to bound the transport distortion uniformly over the future cutoff. This is a deterministic filter, not a GRH or independence assumption. No external search, Borel independence or external result used. No priority claim.

## 1. Exact transport (written)

Let a_0=1, T_M(z)=sum_{i<=M} a_i z^i, S={i>=1:a_i≠0}, and m>=1 supported, M>=m. Put E=S∩(m,M], H=sum_{j in E}1/j, B=sum_{j in E}1/j², and

    Lambda=prod_{j in E} j/(j-1),
    w_i=prod_{j in E} (1-i/j)/(1-1/j)^i  (0<=i<=m),
    Q_{m,M}(z)=sum_{i<=m} w_i a_i z^i.

All products are 1 when E is empty. Lambda and the multipliers compose multiplicatively on disjoint repair blocks when i is in the retained range. Exactly w_0=w_1=1, and 0<w_i<=1 for all i<=m. Moreover

    H <= log Lambda <= H+B.                              (1)

For each j, this follows by integrating 1/(1-x) from 0 to 1/j: the excess over 1/j is at most (1/j)^2/(2(1-1/j))<=1/j².

Use the existing checked Erdos517Sharp.mahlerMeasure_derivative_le_sharp (main blob 25f220e7e3ce00dabbc07c5cfffbc4fc98d8b0d3) and Biernacki elimination_contraction (blob 77b20e0403fd136bd09f1c940e52aff3302bd6db). At the actual top degree j, Q -> Q-zQ'/j is Mahler-nonincreasing by reversing, differentiating, dividing by j and reversing again. Reversal preserves measure by the root formula. On T_M(Lambda r z), eliminating all j in E in descending order multiplies its coefficient at degree i<=m by prod(1-i/j), giving precisely Q_{m,M}(rz). With J_V(r)=sum_alpha log^+(r/|alpha|) for constant-normalized polynomial V, the root formula yields

    J_{T_M}(Lambda r) >= J_{Q_{m,M}}(r).                  (2)

The normalization, unlike exp H, preserves the first Taylor coefficient exactly. (2) transports the full root-depth functional, not just a single tagged coefficient.

## 2. Uniform distortion from reciprocal second moments

For x=1/j let u_i=(1-i x)/(1-x)^i. Since i<j, u_i>0, u_0=u_1=1, and direct subtraction gives

    u_i-u_{i+1}=i x²/(1-x)^(i+1)       (i+1<j).

For each i<=j-1, (1-x)^(-i) <= (1+1/(j-1))^(j-1) <= sum_{k>=0}1/k! <3, by the binomial expansion and the elementary factorial bound on the tail. Telescoping gives 1-u_i <= 3 i(i-1)/(2j²). For factors in [0,1], 1-ab <= (1-a)+(1-b), by (1-a)(1-b)>=0. Induction proves

    0 <= 1-w_i <= min(1, (3/2) i(i-1) B).                (3)

No near-tag denominator singularity or independence assumption. Let delta=sup_{integer t>=m} # (S∩[1,t])/t (or max over m<=t<=M). For A(t)=#(E∩(m,t]), exact summation of 1/j²=1/M²+2 integral_j^M t^(-3)dt gives

    B=A(M)/M² + 2 integral_m^M A(t)/t³ dt <= 2 delta/m.

Use A(t)<=delta t, including real t by floor; when M=m both sides of the identity vanish. Thus on |z|=r the distortion is at most

    Delta_m(r)=sum_{i<=m} |a_i| r^i min(1, 3 delta i(i-1)/m).  (4)

The supremum tail envelope makes (4) independent of M, even at exponentially large lag. In particular all fixed low coefficients are transported almost unchanged for a Fabry support. For a fixed entire F, Delta_m(r) <= (3 delta/m) sum_{i>=2} i(i-1)|a_i|r^i, uniformly on any fixed disk. This series converges by the root test, or Cauchy bounds at 2r. For moving radii this estimate need not be small.

If v_m(r)=min_{|z|=r}|T_m(z)|>0 and epsilon=Delta_m(r)/v_m(r)<1, triangle inequality gives |Q_{m,M}| >= (1-epsilon)|T_m| on the circle. Integrate logarithms in (2):

    J_{T_M}(Lambda r) >= J_{T_m}(r)+log(1-epsilon).       (5)

The inequality holds for all M>=m using the same epsilon with the tail envelope. There is also a weaker unconditional version including boundary roots and arbitrarily large Delta. Write Q_{m,M}(rz)=prod_{l=1}^m (1-c_l z) with complex c_l. For all rho>=0, |1-rho exp(i theta)|² >= sin² theta by completing a square. The normalized integral of |sin theta|^(-1/2) is <=2, using sin theta>=2theta/pi on [0,pi/2] by concavity and symmetry. Holder with m factors gives the mean of |Q_{m,M}(r exp(i theta))|^(-1/(2m)) <=2. For s=1/(2m), log(1+x)<=x^s/s by integration of (1+t)^(-1)<=t^(s-1). From |T_m|<=|Q_{m,M}|+Delta, integrate (outside the finite zero set) to obtain

    J_{T_M}(Lambda r) >= J_{T_m}(r)-4m Delta_m(r)^(1/(2m)).  (6)

This loss is generally weak; it requires no minimum modulus hypothesis. All log singularities are integrable by the factor formula.

## 3. Finite-zero correction and limiting transport

For a fixed normalized entire F choose d in (0,1) with sum_{i>=1}|a_i|d^i<1, so no Taylor section has roots at modulus <=d. If T_M has at most D roots strictly inside Lambda r (Lambda r>=d), then J_{T_M}(Lambda r)<=D log(Lambda r/d). Combining (1) and (5), the following necessary repair cost uses the actual earlier full section:

    J_{T_m}(r)-D log(r/d) <= D(H+B)-log(1-epsilon).       (7)

For zero-free disk transport one can additionally compare the smallest root moduli directly. If all roots of a polynomial lie outside the closed disk of radius R, reversing at its actual degree puts all roots inside the reciprocal disk. The derivative has roots inside that disk: for z outside the disk the sum z Q'(z)/Q(z)=sum z/(z-alpha) has positive real part, so it cannot vanish. Reversing again (allowing trailing degree drop) preserves the zero-free disk. Apply this to each elimination at radius Lambda r; Q_{m,M} then has no zeros on or inside r whenever T_M has none on or inside Lambda r. Equivalently for smallest root modulus rho,

    rho(T_M)/Lambda <= rho(Q_{m,M}).

For each fixed supported m, Q_{m,M} converges coefficientwise to a degree-m Q_{m,infty}: each factor is positive, and the sum of their deficits is finite by (3) and sum_{j>m}j^-2<infty; the infinite product is positive (eventually deficits<=1/2 and -log(1-u)<=2u). Root minima converge by the triangle inequality away from roots and Rouche on small disks about roots of the limiting polynomial. Write Lambda_m=prod_{j in S,2<=j<=m}j/(j-1). It follows that

    limsup_{M->infty} rho(T_M)/Lambda_M
      <= inf_{supported m>=1} rho(Q_{m,infty})/Lambda_m.  (8)

The RHS retains every normalized low jet. No assertion that it is zero, or that such an assertion would by itself settle #517. (7) is the version applicable to general finite fibers; (8) only controls the minimum root radius, not an arbitrary root quantile. The exact gap is to force transport at moving radii with sufficient Jensen excess and bounded distortion, or construct an all-cutoff sparse F.

## 4. Adversary: vanishing dilation, divergent Jensen loss

A single fixed zero-free transcendental entire F with F(0)=F'(0)=1 can realize pairs of sections m and M=m+L, L=floor sqrt(m), at radii r=2R with R->infinity, such that:
* all intermediate support fractions on [m,M] tend to zero;
* Lambda=M/m->1, and B->0;
* J_{T_m}(2R)-J_{Q_{m,M}}(2R)->infinity.

Thus one cannot replace the error in transporting the full Jensen depth by an additive o(1), or even a bounded error, based solely on sparsity, reciprocal second moment and a near-unit dilation. This is a statement about the normalized intermediate polynomial, not a claim that J_{T_M}(Lambda r) is small. The finite sections also admit arbitrarily long following blanks. Upper density is one, deliberately not a Fabry counterexample.

For a full repair block E={m+1,...,m+L}, exact telescoping and the factorial product give

    Lambda=(m+L)/m,
    w_m=Lambda^m / binom(m+L,L).
    
Now -log w_m>=L log(m/L)-L ->infinity: each numerator factor in the binomial is >=m, L!<=L^L, and m log(1+L/m)<=L. Conversely -log w_m<=L log(m+L)=o(m). In particular w_m 2^m tends to infinity.

Construct the fixed F inductively as follows. Start G_0=z, locked cutoff B_0=1. At stage k choose R>max(4k,2 R_previous,2), eta=2^(-k-8), H_0=exp G_{k-1}. Choose a Taylor section A of H_0 of degree b>B_{k-1} approximating H_0 on |z|<=R/2 with relative error <eta/2. Perturb any zero coefficients in the new block B_{k-1}+1..b so all are nonzero and relative error <eta. This is possible by the positive minimum and uniform Taylor convergence, with b chosen arbitrarily large so (b-B_{k-1})/(b+1)>1-2^-k. All old coefficients remain locked and a_0=a_1=1. Fix C=sum_{i<=b}|a_i|(2R)^i and mu=min_{|z|<=R/2}|H_0(z)|>0.

Choose m>b so large that (b+1+L+1)/m<1/k, 2^(1-m)<eta mu, and w_m 2^m>C, which is possible by the preceding estimates. Put

    T_m=A+(z/R)^m,
    T_M=A+sum_{i=m}^{m+L}(z/R)^i.

The support count through any t in [m,M] is <=b+1+L+1, so density tends to zero throughout each interval. B<=L/m²->0. On |z|<=R/2, |T_M/H_0-1|<2eta by the geometric tail. On |z|=2R the leading term of T_m dominates A, and the leading term of Q_{m,M} dominates its lower terms since 0<w_i<=1 and w_m 2^m>C. By Rouche both have all m roots strictly inside 2R. The exact root formula then gives the Jensen loss -log w_m above. No numerical root approximation is used.

To lock the stage, optionally choose an arbitrary larger cutoff B_k>=M and set all degrees M+1..B_k to zero. Take G_k as the Taylor truncation through B_k of G_{k-1}+log(T_M/H_0), using the power series logarithm on |z|<=R/2. The correction vanishes through B_{k-1} and is bounded by 4eta there. Since R/2>2k, Cauchy estimates bound sup_{|z|<=k}|G_k-G_{k-1}|<=8eta. The sum converges locally uniformly to an entire G (by the Cauchy integral formula), and preserves every locked logarithmic jet and hence every exponential jet. F=exp G is zero-free, has the stated exact sections and arbitrary following blanks, and has infinitely many nonzero inserted monomials. At each dense repair endpoint b, support fraction >=(b-B_{k-1})/(b+1)->1. Therefore upper support density is one. This is an explicit single-function obstruction, not a sequence of unrelated finite jets.

## 5. Verification and next flip

Both local Python modes passed 2774 one-step, 11520 mask/weight, 10 packet certificates and boundary/perturbation controls. All exact rational/integer arithmetic; explicit require works under -O. Expected checker blob f4fdac7c40fccc7faf2dec4ee776e15285a08104. The analytic inequalities and infinite extension are written proofs, not verified by those finite tests. Lean scalar candidates only; local Lean/Lake absent; dedicated warning-as-error and standard-axiom audits must run on exact head. No merge or source-theorem change.

Hypothesis ledger: reflection/Mahler contraction reused from own checked infrastructure, exact normalized product and reciprocal second-moment estimate derived here, compact passage and zero-free root transport written explicitly. No GRH, independence, quantitative Borel theorem, finite-jet-to-entire shortcut or lower-density claim. Residual priority: exploit the *weighted* distortion (4) at a moving radius where J_{T_m}(r)-D log(r/d) is larger than D log Lambda plus the actual transfer loss, for a single hypothetical Fabry finite-fiber function. Adversary shows a density-only additive bound cannot substitute for that joint inequality. Full #517 remains open.
