# Weighted rectangle incidence and the diffuse-shift budget obstruction

Status: **written supporting theorem and obstruction; unrestricted #517 open**.
Spec revision: main 7fc62508983f3710b4a150b4ac5e51ad5965a3ca, Erdos517/Defs.lean and Main.lean; parent #138 head 24c99c896945be1efaab0b8ecdfd1266038d281c, Erdos517.Significant.rectangle_commutator. Canonical AGENTS.md main blob 19f84f57875843da5acdab4b03d264e073ba605c read before research. Recent own PRs #129–138 inspected through the permitted repository connection; no outside search or claims of priority.

## Specification and backward ledger

Exact target: for n : Nat -> Nat with HasFabryGaps n (strictly increasing and n(k)/k -> infinity), all a(k) nonzero, and HasSum (fun k => a(k)*z^n(k)) (f z) for every complex z, each fiber {z : C | f z = w} is infinite. Suppose a finite fiber, so F=f-w=P exp G with P nonzero polynomial, G entire. The original support differs only at zero. The known finite-order/Fejer cases do not finish the target. #138 isolates a shared-symbol rectangle residual. Its next two gaps are weighted global incidence and a competing residual-energy upper bound at cofinal actual circles. This run removes the multiplicity cost for an entire rectangular family and identifies an obstruction to the raw upper-bound approach. The remaining target is a *localized or renormalized* budget with analytic pressure, followed by cofinal extraction for the same F with globally zero upper support density. No full implication to #517 is claimed.

## 1. Weighted incidence without independence or multiplicity loss

At any positive radius normalize the degree-indexed coefficients a_i of F on that circle so sum_{i>=0} |a_i|^2=1. Put p_i=|a_i|^2, and extend p by zero to negative indices. Fix any finite set D of positive shifts and nonnegative weights w_d with sum w_d=1. Choose any shared symbols h_d (in the application these are coefficients of the actual scaled logarithmic derivative). Define

    R_d(i)=(i+d)a_(i+d)-h_d a_i, i>=0.
    E_i=sum_d w_d |R_d(i)|^2, E=sum_i E_i.
    M_i=sum_d w_d p_(i+d), C_i=sum_d w_d p_(i-d).
    B=sum_i M_i E_i, U=sum_i C_i E_i,
    kappa=min(max_d w_d, sup_i p_i).
    L=sum_{s>=0} sum_{u<v in D} w_u w_v (v-u)^2 p_(s+u) p_(s+v).

The claimed bound is

    sqrt(L) <= sqrt(2U)+sqrt(B),
    L <= (3+2sqrt(2))*kappa*E < 6*kappa*E if kappa*E>0.

When kappa*E=0 the non-strict inequality gives L=0. This bound also holds for zero top corner or zero base; it imposes no rectangle occupancy assumption. All rows and both endpoint marginals are on the same actual circle.

Proof: with b=a_(s+u), c=a_(s+v), the exact #138 identity is

    (u-v)bc = a_s (R_v(s+u)-R_u(s+v)) + c R_u(s)-b R_v(s).

Take the weighted l2 norm over all s,u<v, using the triangle inequality. For the top term use |x-y|^2<=2(|x|^2+|y|^2). Reindex each oriented summand by i=s+u,d=v or i=s+v,d=u. Its entire base weight is at most sum_{u in D} w_u p_(i-u)=C_i; the opposite ordering is already included by using unordered pairs. Thus the squared top norm is <=2U, with no row reused at full unit charge.

For the bottom term expand the exact complex wedge identity at each s:

    sum_{u<v} w_u w_v |a_(s+v)R_u(s)-a_(s+u)R_v(s)|^2
      = M_s E_s - |sum_d w_d conj(a_(s+d)) R_d(s)|^2 <= M_s E_s.

Expansion cancels the diagonal terms and pairs each cross term with its conjugate. Consequently its total squared norm is <=B. Finally M_i,C_i<=kappa: use sum p<=1 for the max-weight bound and sum w=1 for the max-p bound. This proves the assertion.

The infinite sums are genuine: for entire F the sequence a and the degree-weighted sequence i*a_i are square summable on each fixed circle by Cauchy bounds on a larger circle. Each finite D row is square summable, so E,B,U are finite. Apply the finite triangle inequality to s<=N, then increase N; the reindexed top bound uses the actual infinite E and monotone nonnegative terms. No replacement of entire coefficients by a finite polynomial. In F=P exp G the same algebra applies on circles outside the zeros of P: zF'/F=zG'+zP'/P has an absolutely convergent Laurent expansion there, including the constant and negative terms from P. R_d is the actual row after removing the chosen positive-shift contribution. The identity itself does not require the Laurent representation, so no P=1 restriction is needed for the bound.

For consecutive shifts D={1,...,m}, w=1/m, kappa<=1/m. The exact L is a weighted close-pair correlation: the coefficient on p_i p_j (i<j, t=j-i<m) is t^2/m^2 times the number of integers 1<=u<=m-t with i-u>=0. This count is <=m-t and equals m-t for i>=m. This explicitly exhibits which pressure is lost for separated clusters. There is no dependence on the total number of supported indices in the row-charge constant.

## 2. The raw diffuse-shift upper bound is the wrong target

Normalize as above, set y_i=i a_i, T=sum_i |y_i|^2,
T_d=sum_{i>=0}|y_(i+d)|^2, K_d=sum_{i>=0} conj(a_i)y_(i+d).
Exact least squares, for each actual symbol h_d, gives

    sum_i |R_d(i)|^2 = T_d - |K_d|^2 + |h_d-K_d|^2.

Let k(B0) count actual nonzero coefficients at i<=B0 and eta=sum_{i>B0}p_i. Let omega=max_d w_d. Then

    sum_d w_d |K_d|^2
      <= (sqrt(omega*k(B0)*(1-eta)) + sqrt(eta))^2 T.

Proof: split K into the prefix and tail in its lower index. For the prefix, regard K as a vector in l2(D,w). For each lower index i, the translated y vector has squared norm sum_d w_d |y_(i+d)|^2<=omega*T. The triangle inequality and sum_prefix |a_i|<=sqrt(k(B0)*(1-eta)) give the first term. For the tail, Cauchy-Schwarz gives |K_d^tail|<=sqrt(eta*T) for every d, hence also in the probability-weighted norm. Apply the triangle inequality once more. This needs no independence and retains the actual entire tail.

If C is an exact half-energy cut, sum_{i<=C}p_i=sum_{i>C}p_i=1/2, D subset {1,...,C}, then T_d>=sum_{i>C}i^2p_i>=T/2. Indeed the lower derivative energy is at most C^2/2 and the upper at least (C+1)^2/2. Consequently

    E/T >= 1/2 - (sqrt(omega*k(B0)*(1-eta)) + sqrt(eta))^2.

This is independent of h, so also holds for the genuine shared symbol, including finite P. It is a competing *lower* bound on the raw global residual. In particular, on any cofinal actual half-energy cuts where B0=O(C), eta=o(1), omega=O(1/C), globally zero upper density forces E >= (1/2-o(1))T. Existence of such cuts is NOT asserted. Even if the desired outer-tail control becomes available, a proof trying to make this unlocalized diffuse average E=o(T) cannot work. Must change the observable (e.g. subtract unavoidable translation-mismatch energy, or restrict rows/shifts to actual matched significant pairs and then reestablish incidence). The exact nonnegative excess |h_d-K_d|^2 isolates the part that truly measures symbol fitting; replacing R by its excess is not justified by the rectangle commutator without a new identity.

## 3. Genuine entire adversarial controls

For F=exp(t z^d), choose t>0 so sum_{k>=0} t^(2k)/(k!)^2=2. Existence follows from uniform convergence on compact t intervals, value 1 at t=0, and the k=1 term tending to infinity. At radius 1 every cutoff 0<=C<d has exact half energy. With D={1,...,m}, m<d and m<=C, the pressure L is exactly zero (all supported degrees are multiples of d). All actual h_d' for 1<=d'<=m vanish and all T_d'=T, so E=T. This is a true infinite-series obstruction to a uniformly small raw residual on a locally sparse median window, not a Fabry counterexample: its support density is 1/d.

A fixed first-jet version also defeats uniform positive normalized rectangle pressure. For d>=6 let
    Q_d(z)=sum_{j=1}^{d-1} (-1)^(j+1) (z/2)^j/j,
    F_d(z)=exp(Q_d(z)+t_d z^d).
For every t, Taylor coefficients through d-1 are exactly (1,1/2,0,...,0), by the log power series. Choose t_d in [0,2] to make the unnormalized circle energy exactly 5/2. At t=0 the function converges uniformly on the unit circle to 1+z/2 as d grows, so the energy is <5/2 for all sufficiently large d. At t=2 the coefficient at degree d is 2-(-1)^(d+1)/(d*2^d), whose square alone exceeds 5/2; continuity gives the desired t_d. Thus C=floor(d/2) is an exact half-energy cut with the same nonzero first jet and arbitrarily long blank window.

The comparison function H_d=(1+z/2) exp(t_d z^d) is supported at kd,kd+1. Uniformly on |z|=1, |Q_d-log(1+z/2)| <= 2^(1-d)/d, so |F_d-H_d| <= (3/2)e^2 (exp(2^(1-d)/d)-1). Hence the l2 difference of coefficient sequences is O(2^-d/d), by integrating their squared modulus (orthogonality). Both sequences have norm>=1. Normalizing to l2 norm 1 changes the l2 difference by at most a factor 2 (triangle inequality and reverse triangle inequality); the squared-magnitude probability vectors differ in l1 by at most twice that, by Cauchy-Schwarz. For m=C, H_d has only gap-1 contributing pairs, so its L<=1/m. The kernel coefficient on any ordered close pair is <=m (since t<m and count<=m), hence replacing its probability product by the F_d product changes L by O(m*2^-d/d) via the telescoping product difference. Thus L<=1/m+O(m*2^-d/d) for the actual F_d. Since p_0=2/5, kappa=1/m for m>=3; L/kappa=O(1) on arbitrarily large exact median cuts, with derivative energy T>= (C+1)^2/2. No uniform positive lower bound of L/(kappa*T) follows from half energy plus a fixed first jet and long blank windows. This is a family, not one globally Fabry-sparse counterexample. The fixed-jet proof is analytic, not a finite jet extrapolation.

## 4. Verification and next flip

Exact arithmetic: node research/tail-absorption-517/weighted_rectangle_control.js. Executed the same deterministic BigInt function in the tool runtime: 202 fixtures, 210937 assertions passed (complex Gaussian-integer sparse arrays, arbitrary shared symbols and nonnegative weights, exact commutator/wedge/reindex/least-squares/split correlation inequalities, plus scaled true lattice exponential jets). These finite tests check algebra, not the analytic infinite proof. A dedicated exact-head workflow replays them. The local environment has no Lean or Lake, so the new weighted and analytic theorems have NOT been kernel certified or subjected to a transitive axiom audit. Parent #138 supplies the previously certified finite commutator only. No external publication or merge.

Ranked residual: (1) find a rectangle observable charging genuine *excess* symbol mismatch rather than raw shift-translation mismatch, with controlled row incidence; (2) extract positive pressure at cofinal actual circles in the same globally upper-sparse function, retaining finite P; (3) compose the analytic reduction and kernel audit. The first is now sharply distinguished from a raw E=o(T) assertion, which the theorem above obstructs in the diffuse, well-controlled-tail regime. Do not interpret local density as upper density or the controls as counterexamples to #517.
