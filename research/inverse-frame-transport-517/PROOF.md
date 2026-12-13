# Inverse Poisson frame and matched-root repair transport

2026-12-12. WRITTEN supporting theorem with exact rational regression and two finite Lean candidates. Not an unrestricted resolution of Erdős 517.

## Specification and gap ledger

Read canonical Svyable/formal-conjectures main AGENTS.md blob 0e9ed03d43828254182649b4f99e02c3832305dd, exact 517.lean blob 41f277cb76d31a525d257cbb79e27149207ec11a and HasGaps.lean blob 9e417ea87f7cc04b88e7e509d35db0f19eba90fb. Own main 5cf834053745f20239324e5d5ca9f10b33d66ce3; Lean v4.35.0-rc2. Exact apex Erdos517.erdos_517: for strictly increasing natural exponents n_k with n_k/k -> infinity, nonzero a_k and HasSum of a_k z^n_k at every complex z to f(z), every complex fiber is infinite. A finite fiber, after subtracting the value and removing an initial monomial/scalar, gives a transcendental F=P exp G with P(0)=1,G(0)=0: factor the finitely many zeros and integrate the entire logarithmic derivative of the zero-free quotient. These operations preserve zero upper Taylor-support density, equivalent to Fabry by counting between consecutive supported exponents. Conversely such an F disproves the apex at zero. This analytic reduction is written, not re-certified here.

Scanned own main tree and open PRs through #57, including #49's one-sided top-gap Poisson contraction, #54-56's repair-energy transport and #57's fixed-function near-root covariance obstruction. Exact-head dedicated CI for #57 (4eb442a188419cc878c6faa87ccb0fb3002ea18d, run 49031456785) succeeded; only its finite cores are certified. Ranked gaps: (1) quantitative coupling of near-root persistence to actual intermediate repair coefficients; (2) transport high normalized covariance to a useful matching or otherwise control it jointly with positive pressure; (3) extract sufficient all-scale repairs for one hypothetical Fabry F. This note addresses (1) with an inverse sample frame and an estimate that cancels the potentially enormous starting exponent from the matching tolerance. It does not discharge (2) or (3). No Borel independence, GRH assumption, external search or external claim used. The methodological bridge is finite Fourier orthogonality plus a positive variance defect, not a theorem transferred from GRH.

## 1. Lower sample frame on actual repair support

Let x_1,...,x_n be complex nodes in the closed unit disk, counted with multiplicity, n>0, with

    mean_i x_i^k = 0    (1<=k<=h).

Let E be a nonempty subset of the indices, d=|E|, tau=d/n, and assume |x_i|>=rho on E, 0<=rho<=1. Let J be a nonempty subset of {0,...,h}, w=max J, k=|J|. For p(z)=sum_(j in J)c_j z^j let ||c||²=sum |c_j|². Define

    L_trace = 1 - sum_(j in J) (1 - (1/n)sum_(i in E)|x_i|^(2j)),
    L_radial = 1 - k(1-tau) - w(1-rho²),
    lambda = max(0,L_trace,L_radial).

Then

    lambda ||c||² <= (1/n)sum_(i in E)|p(x_i)|² <= ||c||².       (1)

The radial lower bound loses only w(1-rho²), not w²(1-rho²), and does not require the unselected nodes to lie in the shallow annulus. The trace bound exploits the actual support and radial profile. Normalization is by n, not d.

Proof. For each node x use the probability measure mu_x on the unit circle with Poisson density (1-|x|²)/|z-x|² relative to normalized angular measure, or point mass at x if |x|=1. Expanding the two geometric series and integrating monomials gives integral z^j = x^j for j>=0; negative moments are conjugates. Thus p(x)=integral p dmu_x. Since all cross-term differences of |p|² are at most h, the moment assumptions give

    (1/n)sum_i integral |p|² dmu_(x_i) = ||c||².

Cauchy-Schwarz and positivity prove the upper bound for E and full nodes. The Hermitian matrix A with quadratic form ||c||²-(1/n)sum_E |p(x_i)|² is positive semidefinite. Its diagonal entries are 1-(1/n)sum_E |x_i|^(2j). A positive semidefinite matrix is bounded above in quadratic form by its trace times ||c||²: indeed its eigenvalues are nonnegative and each is at most their sum. This proves L_trace.

For the radial bound use the exact identity for |x|<1

    integral |p|² dmu_x - |p(x)|²
       = integral |p(z)-p(x)|² dmu_x
       = (1-|x|²) sum_(l=0)^(w-1) |q_l(x)|²,

where q_l(x)=sum_(j>l)c_j x^(j-1-l), taking c_j=0 off J. The last equality follows by dividing p(z)-p(x) by z-x, expanding as sum_l z^l q_l(x), and using ordinary circle orthogonality. The same identity holds at |x|=1, both sides zero. For nodes in E, average the deficits, bound 1-|x|²<=1-rho², then apply the full-node upper frame to each polynomial q_l, whose degree is at most h. The resulting loss is at most

    (1-rho²) sum_l sum_(j>l)|c_j|²
      = (1-rho²) sum_j j |c_j|²
      <= w(1-rho²)||c||².

The remaining excluded nodes contribute at most (1-tau)k||c||² since |p(z)|²<=k||c||² on the circle. Subtract both losses from the exact full average. This proves (1). All measures, coefficient sums and inequalities involve finite polynomial degrees, no independence.

A sharper coefficientwise version of the radial conclusion is

    (1/n)sum_E |p(x_i)|² >=
        sum_(j in J) (1 - k(1-tau) - j(1-rho²)) |c_j|².

Also L_trace >= 1-k(1-tau) - (1/n)sum_E sum_(j in J) j(1-|x_i|²), since 1-u^j<=j(1-u) for 0<=u<=1 by finite geometric summation (j=0 gives zero). These are sufficient lower certificates, not necessary conditions for the actual Gram to be positive definite.

For h=0 or J={0} the exact lower frame is tau. For a regular full N-packet at radius rho with N>h, its Gram is diagonal rho^(2j); the single-index trace bound is equality, and the loss 1-rho^(2w) has ratio tending to one to w(1-rho²) as rho tends to one for fixed positive w. Thus the radial scale is sharp in this regime.

## 2. Transport repair energy through an actual near-root matching

Let T_n and T_m be exact nested Taylor sections of normalized F=P exp G (the finite argument works for any nested polynomials with nonzero constant), with supported degrees n<m. Assume the h coefficients immediately below the leading coefficient of T_n vanish, 0<=h<n. Writing the reversed polynomial normalized at zero as prod_i(1-alpha_i z), its logarithm has no coefficients through h, hence sum_i alpha_i^j=0 for 1<=j<=h. This follows directly from the local log series. Let b>n be the first supported repair degree, and suppose all actual repair exponents through m belong to b+J, with J the actual set of offsets, 0 in J, w=m-b<=h. No bound on b-n is required. Write Q=T_m-T_n.

Match d of the n roots alpha_i, counted with multiplicity, injectively to d roots beta_i of T_m counted with multiplicity; E is the selected alpha index set. For the estimate itself injectivity is not needed, but retain it as the intended transport interpretation. All beta_i are nonzero. Choose R>=max(all |alpha_i|, selected |beta_i|), R>0, and any 0<R0<=min_E|beta_i|. Put x_i=alpha_i/R, y_i=beta_i/R for E, rho=min_E|x_i|, and lambda as in (1), or any valid lower frame certificate for J and E. Define exact transport capacities

    D_A = (1/n)sum_(i in E) sum_(j in A) |x_i^j-y_i^j|²,

for finite exponent sets A. Let S_n be the actual positive support of T_n, and

    B_n(R) = sum_(l in S_n) |a_l|² R^(2l),
    W = sum_(j in J) |a_(b+j)|² R0^(2b) R^(2j),
    V = sum_(j in J) |a_(b+j)|² R0^(2(b+j)) <= W.

Then, if D_J<lambda,

    (sqrt(lambda)-sqrt(D_J)) sqrt(W)
         <= sqrt(B_n(R) D_(S_n)),                            (2)

and consequently

    V <= W <= B_n(R) D_(S_n)/(sqrt(lambda)-sqrt(D_J))².       (3)

Proof. Factor Q(z)=(z/R0)^b p(z/R), where c_j=a_(b+j) R0^b R^j and ||c||²=W. The root equation at beta gives p(y_i)=-(R0/beta_i)^b T_n(beta_i), so |p(y_i)|<=|T_n(beta_i)|. The large starting exponent b disappears from this inequality; using a derivative bound on Q itself would introduce b. For any polynomial with coefficient vector c on A, Cauchy-Schwarz gives

    (1/n)sum_E |sum_(j in A)c_j (x_i^j-y_i^j)|² <= ||c||² D_A.

Since T_n(alpha_i)=0 and its constant cancels in differences, the normalized RMS of T_n(beta_i) is <=sqrt(B_n(R)D_(S_n)). Likewise the RMS of p(x_i)-p(y_i) is <=sqrt(W D_J). By (1) and the RMS triangle inequality,

    sqrt(lambda W) <= sqrt(B_n(R)D_(S_n))+sqrt(W D_J).

Rearrange under the strict hypothesis to obtain (2), then square and divide. R0<=R implies V<=W. This is a deterministic bound on actual intermediate coefficient energy; the right hand side does not contain the repair coefficients or any future tail. No lower bound on root separation or minimum modulus of a moving section is used.

A weighted variant permits any 0<R0<=R, not necessarily below the minimum matched modulus: retain (R0/|beta_i|)^b in the exact root equation and replace D_(S_n) on the right sides of (2) and (3) by

    D_(S_n)^(b,R0)=(1/n)sum_E (R0/|beta_i|)^(2b)
                             sum_(l in S_n)|x_i^l-y_i^l|².

The same pointwise Cauchy-Schwarz proof yields this bound. In the inner-radius regime the weighted capacity is at most the unweighted one. For a larger R0 it pays precisely the possible exponential radius loss; it is not free transport to the outer radius.

For a geometric version in the inner-radius regime put e²=(1/n)sum_E|x_i-y_i|², M_A=sum_(j in A)j². The telescoping identity x^j-y^j=(x-y)sum_(l=0)^(j-1)x^(j-1-l)y^l gives D_A<=e² M_A because both nodes are in the unit disk. Thus if e sqrt(M_J)<sqrt(lambda),

    sqrt(V) <= sqrt(B_n(R)) e sqrt(M_(S_n))
               /(sqrt(lambda)-e sqrt(M_J)).                 (4)

If V>0 and B_n(R)>0, even without a strict smallness assumption, the pre-rearrangement inequality yields

    e >= sqrt(lambda V)/
           (sqrt(B_n(R) M_(S_n)) + sqrt(V M_J)).             (5)

Indeed sqrt(lambda W)<=e(sqrt(B_n(R) M_(S_n))+sqrt(W M_J)); divide by sqrt(W)>0 and use W>=V. Formula (5) makes explicit the alternative: substantial repair energy at the inner matched radius forces motion, unless the lower frame collapses. Under finite-fiber assumptions all exact sections are those of the same F, and B_n is an actual prefix energy rather than arbitrary polynomial data. The finite inequality does not bound B_n/V uniformly.

There is an exact Gram alternative without the top-gap assumption: take lambda as the least eigenvalue of the actual E-by-J evaluation Gram divided by n. Equations (2)-(5) still hold when lambda>0, but (1) is the quantitative certificate using sparse top-gap structure, and neither frame positivity nor uniformity is asserted outside it. In particular for consecutive supported sections J={0}, the frame is exactly d/n without any top-gap requirement.

## 3. Sharpness and obstruction to moving the inner radius outward

Take T_n=1-z^n, any n>=2, and b a multiple of n with b>n. Fix v in (0,1) and let

    T_b=1-z^n+c z^b,    c=(v^n-1)/v^b.

All n nodes alpha at the nth roots of unity match beta=v alpha, which are roots of T_b exactly; all alpha are simple, and for v sufficiently near one and a fixed b the matched roots can be made arbitrarily close. Even if beta is a multiple root, one copy suffices for the injection. Use R=1,R0=v, J={0}, lambda=1. Then D_J=0, B_n(R)=1, and D_(S_n)=(1-v^n)². The inner repair energy is precisely |c|²v^(2b)=(1-v^n)², so (3) is equality. The outer repair energy |c|²=(1-v^n)²v^(-2b) diverges as b goes through multiples of n, with v and n fixed. Thus no start-degree-independent replacement of R0 by R can hold with the same motion, prefix and offset support data. The weighted variant gives equality here even at R0=R, paying exactly v^(-2b).

Each polynomial fixture is a genuine finite jet of a zero-free entire function with an arbitrarily long following blank window: if M>=b, take exp of the degree-M Taylor truncation of its germ logarithm at zero. The formal log/exp identities give exact Taylor agreement through M. These fixtures are not one fixed Fabry function, and the outer-radius obstruction does not claim the high normalized covariance of #57 or positive repair defects simultaneously.

## 4. Residual gap and next target

The new necessary inequality links persistent matched roots to small actual repair coefficients at an inner radius even when the first repair exponent is arbitrarily high. It does not imply that a high normalized Gram covariance furnishes an injective matching (large multiplicity weights may concentrate the covariance); that inverse geometry is an open bridge. It also does not prevent all repairs in a long near-matched batch from being tiny; the sharp example forbids transferring the resulting energy estimate to an outer radius without paying the degree-dependent factor. In particular (3) alone cannot settle positive defect, because the actual entire repair energy beyond m may be large.

The next decisive gap is a weighted, all-scale alternative for a fixed hypothetical zero-upper-density F: either enough positive-pressure cutoffs have a small covariance packing constant, or high-correlation batches exhaust an inner-radius repair budget and force a later support rebound. A proof must account for the radius/start-degree mismatch and unmatched root mass, rather than assume a uniform return bound. The exact target remains unchanged. No priority or external submission claim.

## 5. Exact checks and certification boundary

Initial checker attempt failed because a Number sign was multiplied by a BigInt multiplicity; changed sign to a BigInt. The corrected serialized exact rational checker executed successfully in the tool runtime and returned {"moments":150,"upperFrames":1740,"traceFrames":1740,"radialFrames":1740,"exactTransport":216,"monomialSharp":99,"outerRadiusWall":99,"negative":1,"powerDefect":255}. It verifies balanced two-family cyclic packet moments and positive semidefiniteness of the upper/trace/radial Gram bounds by exact rational Schur elimination; actual two-repair nested polynomial root equations with two rational radial packets, the square-root triangle inequality via rational squaring, monomial equality and an outer-radius negative control. The paired root tests use algebraic cyclic orthogonality, not numerical root approximations. These finite checks are not the analytic proof. Local lean/lake executables absent; two small Lean scalar candidates (absorption and power deficit) require exact-head CI with warnings as errors and named transitive axiom audit. The analytic Poisson/transport theorem and entire-function conclusion are not kernel-certified. No external search, submission or solved-status change.
