# Radial phase variation by Euler elimination and reflected Jensen transport

**WRITTEN supporting theorem; unrestricted Erdős 517 remains open.** 2026-12-13 (Chicago).

## Scan, specification, ranked gaps

Read canonical Svyable/formal-conjectures main AGENTS.md blob 0e9ed03d43828254182649b4f99e02c3832305dd and exact FormalConjectures/ErdosProblems/517.lean main blob 41f277cb76d31a525d257cbb79e27149207ec11a before research. Reviewed own PR inventory through #93, read #93 full proof at 17900d64f1a4f952fa67c5b48401c367226bc9c7, and reviewed #6/#13/#43/#47-50/#55/#61/#71-74/#83-89 summaries. #6 research branch no longer fetchable at reported branch name; no reliance on its unverified analytic steps. #93 dedicated CI 49193923752 failed (job 151335298528, near-count division rewrite and sequential-tactic linter; ordinary CI was green but not the dedicated gate). Repaired its own branch separately at 5a1f6a410ef30bfde8587a96b955e354e7f6c7cb. Rerun status must be checked, not inferred. Rechecked inventory before creating isolated branch. No external sources or GRH assumptions.

Apex unchanged: strictly increasing natural n_k with n_k/k tending to infinity, all a_k nonzero and HasSum (a_k z^(n_k)) (f z) at every complex z imply every complex fiber infinite. Existing written reduction: subtract a finite-fiber value, remove initial monomial, normalize constant and factor finite zeros into P; integrate the logarithmic derivative of the zero-free quotient to obtain F=P exp G. Exclude nonpolynomial such F with zero upper Taylor-support density. Conversely such F gives a counterexample at zero. Not newly kernel-certified.

Ranked gaps: (1) global positive upper support density for the same F; (2) charge forced logarithmic phase oscillation to actual supported indices and actual nested-section moment constraints without a flatness or fixed-circle modulus hypothesis; (3) transport phase *variation*, rather than an endpoint or selected sign, to a uniform prefix-count and true entire-tail budget. This cycle attacks (3). The angular sector count of #55 uses Rolle on finite polynomials; here Rolle is applied to real projections of the actual entire series, then Jensen controls the eliminated entire tail. Averaging projection directions and reflecting angular arguments gives an exact mean log budget, not a bound on a finite-jet approximation. No phase confinement, disk flatness, independence assumption, or minimum modulus bound. The result is not a claim of a new contradiction from fixed-scale growth alone (see section 5).

## 1. Gap-dependent Euler elimination

Let F(z)=sum_(n>=0) a_n z^n be nonzero entire with actual support S, d in S, and k=#{s in S:s<d}. Define D=z d/dz and the normalized entire function
    H(z)=sum_(j>=0) (a_(d+j)/a_d) W_j z^j,
    W_j=product_(s in S,s<d) (1+j/(d-s)).
Thus W_0=1, H(0)=1. The series is entire: the finite product grows at most polynomially in j, which can be absorbed in a geometric factor at any larger radius. Termwise differentiation on compact disks gives the exact equality
    product_(s<d,s in S)(D-s) F(z)
       = a_d product_(s<d,s in S)(d-s) z^d H(z).            (1)
The distances d-s are distinct positive integers. In increasing order the lth is at least l. Hence
    W_j <= product_(l=1)^k (1+j/l) = binom(j+k,k).           (2)
This includes k=0 with the empty product. For every R>0 define
    L_d(R)=sup_(m>=d) |a_m| R^m/(|a_d| R^d).
It is finite and >=1 by absolute convergence. It equals 1 at a maximum-term index d=nu(log R), including ties (choose the largest). With r=R exp(-a), a>0,
    max_(|z|=r)|H(z)|
       <= L_d(R) sum_(j>=0) W_j exp(-a j)
       <= L_d(R) (1-exp(-a))^(-k-1).                        (3)
The last identity follows by multiplying k+1 geometric series and counting nonnegative integer compositions of j (or differentiating the geometric series k times). A smaller exact majorant retains the actual coefficients a_(d+j), gaps and weights rather than taking their uniform supremum. No radius beyond R enters the bound. The inequality in (2) is sharp for consecutive prefix indices d-k,...,d-1; no assumption of separated support is needed.

## 2. Exact reflected phase-averaged Jensen charge

For fixed real theta and phi let f_(theta,phi)(z) be the entire function whose nth Taylor coefficient is Re(exp(-i phi) a_n exp(i n theta)). At positive real t it equals Re(exp(-i phi) F(t exp(i theta))). Since D-s has real coefficients, (1) gives the eliminated real projection after removing t^d and a nonzero real constant as
    H_(theta,beta)(z)
      = [exp(i beta) H(exp(i theta) z)
           + exp(-i beta) conj(H(exp(i theta) conj(z)))]/2,
    beta=arg a_d+d theta-phi.
It is entire, H_(theta,beta)(0)=cos beta. Discard the measure-zero beta for which cos beta=0. All real positive zeros of the eliminated projection are zeros of this function. Define
    J_(theta,beta)(r)=sum_(alpha: H_(theta,beta)(alpha)=0, |alpha|<r)
                      log(r/|alpha|),
with multiplicities. Jensen here follows directly by factoring the finitely many zeros in the closed disk, taking the mean of the remaining zero-free harmonic logarithm, and using mean log|r exp(i t)-alpha|=log max(r,|alpha|). The latter follows by the geometric log series inside or outside; at equality use integrability of log|1-exp(i t)| and its square-summable cosine series. Boundary zeros contribute zero. Thus
    J_(theta,beta)(r)=mean_t log|H_(theta,beta)(r exp(i t))|-log|cos beta|.

For arbitrary complex A,B not both zero,
    mean_(beta mod pi) log |(exp(i beta) A+exp(-i beta) B)/2|
       = log max(|A|,|B|)-log 2.
Factor the larger term and use the same geometric log identity under the full rotation exp(2i beta). Also mean log|cos beta|=-log 2 (use A=B=1). Applying these formulas gives the exact reflected charge
    J_theta(r):=mean_beta J_(theta,beta)(r)
      =mean_t log max(|H(r exp(i(theta+t)))|,
                      |H(r exp(i(theta-t)))|).             (4)
No loss log 2 survives from small leading real projections. The angular exceptional t where both H values vanish are finite. All integrals are justified by the bounded positive log part on compact circles and Tonelli for the remaining negative part: its beta integral is controlled by a constant minus log|H(r exp(i(theta+t)))|, which is integrable by local factorization. The exceptional beta with identically zero or zero constant projection are null. Equation (4) is nonnegative by its left side.

Average over theta as well. Put h(t)=log|H(r exp(i t))|, J(H,r)=mean h(t) (since H(0)=1). The exact two-angle identity is
    Jbar(r):=mean_theta J_theta(r)
       = mean_(alpha,gamma) max(h(alpha),h(gamma))
       = J(H,r)+(1/2) mean_(alpha,gamma)|h(alpha)-h(gamma)|.  (5)
Indeed substitute alpha=theta+t, then gamma=alpha-2t runs twice around the circle as t runs once; normalized product averages are preserved. This is a deterministic torus change of variables, not an assumption of statistical independence of any coefficient, root, or modulus. Log singularities are integrable by factorization. The first term in (5) is the Jensen root-depth charge of the eliminated tail, and the second is its exact logarithmic spread charge.

In particular, with
    E_d(r)=sum_(j>=0) |a_(d+j)/a_d|^2 W_j^2 r^(2j),
the elementary log inequality / Jensen for the concave real log and Parseval give
    J_theta(r) <= min(log max_(|z|=r)|H(z)|,
                         (1/2) log(2 E_d(r))).              (6)
For the second bound use max(A^2,B^2)<=A^2+B^2, average t, and integrate log by concavity (or log x<=x-1 after normalizing). Parseval follows by orthogonality on finite sums and uniform convergence. The same bound holds for Jbar. Formula (4) itself is sharper than both estimates and is exact on the true entire series.

## 3. Charge total radial phase variation to actual support

Let F be zero-free on the compact radial segment exp(u+i theta), u0<=u<=u1, and choose its continuous argument psi_theta(u). Its derivative is Im L_F(exp(u+i theta)), where L_F=zF'/F. For v between u0 and u1 let Z_(theta,phi)(v) count distinct zeros of the real projection on the open real interval (exp(u0),exp(v)). For almost every phi these are the level crossings of psi_theta modulo pi at phi+pi/2. The exact identity is
    mean_phi Z_(theta,phi)(v)
      = (1/pi) integral_(u0)^v |psi_theta'(u)| du.            (7)
Proof: psi is real analytic on a neighborhood of the compact interval; if its derivative is not identically zero it has finitely many zeros there. Partition at these points into strictly monotone intervals. On each interval the integral of the number of levels phi+pi/2+j pi in its image is the length of that image, by translating the interval modulo pi and summing lengths. Endpoints and critical values have measure zero. In the constant case both sides are zero for almost every phi. This is a total variation identity, not merely an endpoint phase difference.

For any real analytic f and real s, (D-s) f(t)=t^(s+1) (d/dt)(t^(-s) f(t)) on positive t. Rolle's theorem shows the count of distinct real zeros on an open interval can decrease by at most one under this operation, since consecutive zeros give a distinct derivative zero between them. Applying all k factors in (1), unless an intermediate function is identically zero (impossible when the eliminated projection has cos beta !=0), gives
    Z_(theta,phi)(v) <= k + n_(theta,beta)(exp v),
where n counts all complex roots of H_(theta,beta) in the open disk with multiplicity. Roots on endpoints are irrelevant for the level integral. In particular, if r>exp v then n(exp v) log(r/exp v)<=J_(theta,beta)(r). Averaging and using (4),(7) proves
    integral_(u0)^v |Im L_F(exp(u+i theta))| du
        <= pi [k+J_theta(r)/log(r/exp v)] .                 (8)
The inequality holds at every such radial segment, without any quantitative bound on |F| there other than nonvanishing. It remains valid even when F has zeros elsewhere.

A stronger weighted version, with r=exp u1, follows by integrating the Rolle count over v from u0 to u1. The zero count integral is at most the full Jensen root-depth sum (each root contributes at most log(r/|alpha|)); Tonelli on the nonnegative counts and (7) gives
    (1/pi) integral_(u0)^u1 (u1-u)|Im L_F(exp(u+i theta))| du
        <= k (u1-u0)+J_theta(r).                             (9)
No division by the small radial margin appears in (9). The precise weighted charge retains the actual H and root depths. Both formulas hold simultaneously for all theta with the stated zero-free segments, without independent phase choices.

For maximum-term d at R, r=R exp(-a), equations (3),(8) imply on every zero-free segment ending at v<=log R-2a
    total radial phase variation <= pi [k+(k+1) log(1/(1-exp(-a)))/a].
Likewise (9) at u1=log R-a uses J_theta<= (k+1) log(1/(1-exp(-a))). These estimates are uniform in theta and apply with any moving a>0, using the actual support count k through the chosen cutoff. One can invert them to charge actual indices: e.g. with b=log(1/(1-exp(-a)))/a, V the variation in (8), k>=(V/pi-b)/(1+b). If R_j->infinity, d_j=nu(log R_j)->infinity and V_j/d_j has positive limsup for fixed a, the actual upper support density is at least limsup(V_j/d_j)/[pi(1+b)]. This is an explicit comparable-cutoff charge (the cutoff is the actual central degree at R_j), rather than the existence of a much later recovery degree. The hypothesis is not proved for arbitrary finite-fiber F. In particular the qualitative o(d) bound for fixed a alone is not claimed to improve #89's rapid-growth constraint; the new information is the exact reflected-tail budget, the total variation and adaptive interval forms.

## 4. Couple the charge to exact nested power sums and Hankel tests

Suppose F=P exp G, G(z)=sum g_m z^m, F(0)!=0, with polynomial P degree D0. Choose u0 so the annulus exp(u0)<=|z|<=exp(u1) strictly encloses all roots of P in its inner circle. For each root alpha, the path exp(u+i theta)-alpha is a straight radial segment shifted by -alpha. Its continuous argument has total variation at most pi: after rotation by exp(-i theta) its imaginary part is constant, so the argument is monotone in the real coordinate (or constant if the segment lies on the nonzero real axis). Thus
    integral_(u0)^u1 |Im L_P(exp(u+i theta))| du <= pi D0.
Combining with (9) and averaging theta gives
    integral_(u0)^u1 (u1-u) mean_theta |Im (z G'(z))| du
      <= pi [(k+D0)(u1-u0)+Jbar(exp u1)] =: Q.               (10)
The exact finite-zero correction is bounded here, not discarded. For any finite polynomial B(z)=sum_(m=1)^h b_m z^m with sup_(|z|=1)|B(z)|<=1, circle orthogonality yields
    |sum_(m=1)^h b_m m g_m exp(m u)|/2
       = |mean_theta B(exp(-i theta)) Im (zG'(z))|
       <= mean_theta |Im (zG'(z))|.
Multiply by (u1-u), integrate in u and apply triangle inequality and (10):
    |sum_(m=1)^h b_m m g_m I_m| <= 2 Q,                     (11)
    I_m=exp(m u1)[1-(1+m (u1-u0)) exp(-m (u1-u0))]/m^2.
The integral identity follows by integrating s exp(-m s) on [0,u1-u0]. This estimate is simultaneous for every finite bounded-symbol test, not per-mode with unrelated radii. In particular single monomial tests are allowed; products of two finite polynomials times z are Hankel bilinear tests, with their actual boundary sup norm as charge.

If T_e is ANY actual Taylor section through supported degree e, and alpha_i its roots, beta_j roots of P (all nonzero, counted with multiplicity), then for 1<=m<=e
    m g_m=sum_j beta_j^(-m)-sum_i alpha_i^(-m).              (12)
Indeed F and T_e have identical Taylor coefficients through e, and their analytic logarithms normalized by the common nonzero constant agree through e by the formal log expansion at zero. Factoring T_e and P and expanding log(1-z/alpha) gives (12). No assertion that section roots lie at any prescribed radius enters (12). Substitute (12) in (11) for h<=e: a weighted linear functional of actual stabilized reciprocal-root moments from every eligible nested section has the SAME explicit budget Q computed from the actual F's eliminated tail. This is the bridge to nested power sums and logarithmic-derivative Hankel constraints. The result does not bound the required Hankel determinant from below, or turn a large moment at an arbitrary scale into a comparable d without additional work. No new spectral cancellation or growth assumption is hidden in the test.

## 5. Adversarial checks and residual

The count charge cannot be independent of phase variation or the true tail. For F=exp(z^m), choose theta=pi/(2m). On a ray interval [R exp(-3a), R exp(-2a)] its unwrapped phase varies by R^m(exp(-2ma)-exp(-3ma)). The actual support is m N and at R the central index is m floor(R^m) (use the adjacent ratio R^m/(j+1), taking the larger maximizer at ties). Thus the ratio of variation to d has positive limit (exp(-2ma)-exp(-3ma))/m. As m varies this limit can be arbitrarily small, consistent with upper density 1/m. The example is zero-free entire, not Fabry. For concentrated locked jets F=exp(-sum_(j=1)^ell z^(m j)/j), the exact first nonzero terms are 1-z^m+z^((ell+1)m)/(ell+1), with every degree m+1 through ell m zero. This follows by subtracting the truncated log(1-z^m) identity. These genuine zero-free entire functions may have arbitrarily long exact blank windows; the theorem charges the true post-window tail, not just the first jet. In particular setting the tail to zero would be invalid. Exact finite regressions include these locks.

The dense infinite-order zero-free F=exp(exp z-1) defeats an automatic positive fixed-scale normalized variation hypothesis. Its coefficients are all positive by the exponential series, log M_F(R)=exp R-1 and |L_F(z)|=|z exp z|. For every fixed a>0, use the maximum term mu(R) and the elementary sum bound F(R exp(-a/2))<=mu(R)/(1-exp(-a/2)). Hence
    log mu(R)>=exp(R exp(-a/2))-1+log(1-exp(-a/2)).
Also log mu(R exp(-a))<=exp(R exp(-a))-1. Convexity of log mu in log radius (as a maximum of affine lines) implies
    nu(log R)>=[log mu(R)-log mu(R exp(-a))]/a.
Therefore nu(log R) grows at least as a positive constant times exp(R exp(-a/2)) for all sufficiently large R. On [R exp(-3a),R exp(-2a)] every ray has total variation at most a R exp(R exp(-2a)), so the ratio to nu(log R) tends uniformly to zero. This is an explicit obstruction to deducing the needed positive fixed-scale phase variation from finite fibers/infinite order alone. It is not a counterexample to extraction with Fabry sparsity. The new adaptive and exact moment inequalities survive these examples; none forces arbitrary F to have a positive variation/d ratio on the required scales.

Residual highest leverage: use (10)-(12) jointly at nested maximum-term cutoffs to lower bound one bounded-symbol weighted Hankel/phase test relative to its actual budget, or show that the exact Euler-tail charge must force positive upper support density through an adaptive scale. The fixed-scale calibration demonstrates why a raw phase-amplitude argument is insufficient. No assumption of a uniform return from residue occupancy, lower-density substitution, or finite-jet control of infinite tails is made.

## Certification

Exact finite arithmetic replay checks Euler weights and binomial envelopes, elimination on actual sparse polynomials including complex-rational real projections and reflection, the composition generating coefficients, nested power-sum invariance on a finite Taylor window via formal log recurrence, and locked exponential jets. The checker tests algebra only, not the analytic limits or real level-count integrals. Lean candidates isolate elementary gap factor domination and zero-count charges; dedicated exact-head warning-as-error and named transitive standard-axiom audit. No local proof of the analytic theorem, no external research, submission, merge, historical priority or solved-status claim.
