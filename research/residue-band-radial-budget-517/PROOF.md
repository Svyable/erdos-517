# Residue-band winding budget with quadratic symmetry gain

2026-12-13. **WRITTEN supporting theorem and obstruction. Not a resolution of unrestricted Erdős 517.** Exact arithmetic regressions and finite Lean candidates are separate from the analytic proof.

## Scan, specification, ranked gaps

Canonical Svyable/formal-conjectures main AGENTS.md blob 0e9ed03d43828254182649b4f99e02c3832305dd and exact unrestricted FormalConjectures/ErdosProblems/517.lean main blob 41f277cb76d31a525d257cbb79e27149207ec11a read before work. Own main base a2bccde5e47c13dd6e01292c54613df8a19fee38. Read own PR inventory through #85, #42/#51/#53 written proofs, #55/#80/#83/#84/#85 records, and existing main Erdos517/MahlerDerivativeSharp.lean (blob 25f220e7e3ce00dabbc07c5cfffbc4fc98d8b0d3). No external source, outside solution, or GRH premise.

Apex: for strictly increasing natural exponents n_k with n_k/k tending to infinity, all a_k nonzero and HasSum (a_k z^(n_k)) (f z) at every complex z, every complex fiber of f is infinite. Existing written reduction: a finite fiber yields, after subtraction, initial monomial removal and scalar normalization, a nonpolynomial F=P exp G with F(0)!=0, P polynomial, G entire, zero upper density of Taylor support; conversely such F gives a counterexample at value zero. This reduction is not newly certified here.

Backwards gaps: (1) exclude the normalized F; (2) couple actual repair coefficients to the finite-fiber condition globally, forcing a density rebound; (3) quantify a support-sensitive obstruction to hiding significant coefficients on separated radial or residue bands. #83-84 control common-tail defects via reflected lcm roots and outer maximum-term energy, but the missing suppression implication remains. #85 controls envelope plateau width via annular harmonicity, yet an envelope can move through arbitrarily large degree jumps. This cycle attacks (3) by an independent winding obstruction for any finite subset of actual supported coefficients with least index beyond deg P. Compression to a residue class makes the integrated radial budget quadratic in the modulus denominator. The analytic implication is derived explicitly below; it is not inherited from finite CI.

#85 original dedicated run 49159823664 failed at bcfdd01961434361cdbcfefa540e0f57cce5bac3 because mul_le_mul_right was applied as an iff. Inspected actual logs and patched that branch at b58f61768b2a62d0170bbaea02fa2c1d4bab11e0 with an explicit positive-product argument. Do not count the old ordinary green workflow as dedicated certification. This branch does not depend on that patch.

## 1. Exact radial winding budget

Let F(z)=sum_(n>=0) a_n z^n=P(z) exp G(z) be nonpolynomial entire with a_0!=0, P nonzero polynomial of degree D, G entire. Fix u_0 with exp(u_0) greater than every root modulus of P (any u_0 if P constant). Let A be any finite nonempty subset of the actual support of F, all indices >D. Write p=min A, q=max A. Fix any positive integer g dividing every n-p for n in A (g arbitrary for a singleton). Define
    B(z)=sum_(n in A) a_n z^n = z^p Q(z^g),
    m=(q-p)/g,
where Q has degree m, nonzero constant and leading coefficients. Roots alpha of Q are nonzero and counted with multiplicities.

At logarithmic radius u define the positive quantities
    M_B(u)=exp(mean_theta log|B(exp(u+i theta))|),
    T_A(u)=sum_(n notin A)|a_n| exp(nu),
    E_A(u)=max(0,log(M_B(u)/T_A(u))).
The logarithmic mean is finite even on circles through roots. T_A is positive (a_0!=0, 0 notin A) and continuous by local uniform absolute convergence of the entire series.

For a real t!=0 define kappa(t)=-log(1-exp(-|t|)), and kappa(0)=+infinity. By factorization, the circular geometric mean of Q at r^g is its leading coefficient modulus times product_alpha max(r^g,|alpha|). This follows by expanding log(1-w) for |w|<1, taking real parts and integrating; at equality the logarithmic singularity is integrable and the same mean follows, e.g. by L2 convergence of the square-summable cosine series. Composing with z^g preserves the angular mean by g-fold covering. Thus
    min_(|z|=exp u) |B(z)|
      >= M_B(u) product_alpha (1-exp(-|g u-log|alpha||)).       (1)
Each factor follows from the reverse triangle inequality. At a root radius the right side is zero.

For every u>=u_0, necessarily min|B|<=T_A(u). Indeed if the strict opposite held, the interpolation B+t(F-B), 0<=t<=1, never vanishes on the circle because |F-B|<=T_A. The winding number of the boundary curve about zero is therefore constant during the interpolation. For completeness, the winding is the integral (1/2pi i) integral (d_theta H)/H d_theta; differentiation in t gives the integral of a full theta derivative and hence zero when H has no zero. For each factor z-alpha the winding is one inside its root-containing circle and zero outside, by the geometric series for its logarithmic derivative. For exp G it is zero because the angular derivative of the entire G integrates to zero. Thus F has winding D, while B has winding at least p>D. Contradiction. This uses the actual finite-fiber condition and actual entire tail, not a finite-jet zero count.

Taking logarithms away from the finitely many root radii in (1) proves the simultaneous pointwise necessary inequality
    E_A(u) <= sum_alpha kappa(g u-log|alpha|).                   (2)
At root radii the extended upper bound is harmless. This is an actual support-subset winding budget, independent of phases of the omitted coefficients.

For t>0 the identity kappa(t)=sum_(j>=1) exp(-jt)/j follows by integrating the geometric series. Its nonnegative terms give, by monotone integration,
    integral_R kappa(t) dt = 2 sum_(j>=1) 1/j^2 =: C_* <=4,
using sum_(j>=1)1/j^2<=2 by comparison with integral_1^infinity x^-2 dx. Integrate (2) and substitute t=g u-log|alpha| for each root to obtain
    integral_(u_0)^infinity E_A(u) du <= C_* (q-p)/g^2.        (3)
No enclosing radius, minimal separation, uniform return time, or independence hypothesis occurs. Singleton A has zero budget, reproducing the strict dominant-monomial obstruction; nonsingleton A can detect dominance of a whole band even when no term dominates individually.

More locally, for any interval I of length L>0 contained in [u_0,infinity),
    integral_I E_A <= (m/g) K(g L),
    K(x)=2 integral_0^(x/2) kappa(t) dt <= min(C_*, x[1+log(1+2/x)]).  (4)
The integral of an even decreasing nonnegative kernel over an interval of length x is maximized by the centered interval: use its symmetric-interval superlevel sets and integrate their intersection lengths. For the explicit bound, exp(t)>=1+t gives kappa(t)<=log(1+1/t)<=log(1+x/2)-log t on 0<t<=x/2; integrate. Keeping the actual root shifts in (2) is stronger still. These integrals are over true logarithmic radii of the same fixed F.

The factor g^(-2) is not a formal counting artifact. For Q(w)=1-w/R^g, B=z^p Q(z^g), the ratio min|B|/M_B is exactly 1-exp(-g|u-log R|). Its negative logarithm has integral C_*/g, exactly the kernel cost in (3). This establishes sharpness of the root-distance kernel cost, NOT equality in the finite-fiber tail budget.

## 2. Coefficient and two-sided energy versions

Fix a tagged d in A and put b_d(u)=|a_d| exp(du). By elementary symmetric expansion of Q at radius exp(g u), each summand of its coefficient has modulus bounded by the product of max(1,scaled root modulus) times the leading coefficient modulus. Therefore
    b_d(u) <= C_A M_B(u), C_A=binom(m,(d-p)/g).
A stronger choice uses own main's checked sharp Mahler derivative contraction and the two-ended capacity derivation in #53. To make the dependency explicit: in Q, remove the lowest supported monomial and differentiate divided by the current span, multiplying the surviving tag coefficient by (d'-l)/(h-l) for current supported endpoints l<h and tag d'. To remove the highest instead, reverse, differentiate divided by span, and reverse back; multiplier (h-d')/(h-l). Monomial shifts and reversal preserve Mahler measure by the root formula, and differentiation divided by span contracts it by Erdos517Sharp.mahlerMeasure_derivative_le_sharp. At an endpoint, the coefficient is bounded by measure with factor one. Choose the better elimination path by finite induction. The capacity recursion C(l,h)=min((a+b)C_next_low/a,(a+b)C_next_high/b) with a=d'-l,b=h-d' satisfies C<=binom(K-1,k) for K supported terms and tag rank k starting at zero: min((a+b)c/a,(a+b)e/b)<=c+e, and use Pascal induction. The elementary binomial choice needs no derivative theorem and suffices for all subsequent conclusions; the capacity option is explicitly a reuse of checked in-repository infrastructure, not a new formalization of the analytic argument.

Write the normalized omitted mass R_A(u)=T_A(u)/b_d(u). Then
    max(0,log(1/(C_A R_A(u)))) <= E_A(u).                       (5)
For t>0 split actual omitted indices into n<d and n>d (d in A), and define
    W_- = sum_(n<d,n notin A,a_n!=0) exp(-2t(d-n)),
    W_+ = sum_(n>d,n notin A,a_n!=0) exp(-2t(n-d)),
    X_-(u)=sum_(n<d,n notin A) |a_n|^2 exp(2n(u-t))/b_d(u-t)^2,
    X_+(u)=sum_(n>d,n notin A) |a_n|^2 exp(2n(u+t))/b_d(u+t)^2.
All sums finite or absolutely convergent; W's bounded by geometric series. Direct Cauchy-Schwarz for the two tails gives
    R_A(u) <= sqrt(W_- X_-(u))+sqrt(W_+ X_+(u))
            <= sqrt((W_-+W_+)(X_-(u)+X_+(u))).
Use finite partial sums and their convergent limits for the infinite upper tail. Consequently (3) implies the true two-circle energy budget
    integral_(u_0)^infinity max(0,log[1/(C_A^2 (W_-+W_+)(X_-+X_+))]) du
       <= 2 C_* (q-p)/g^2.                                  (6)
No replacement of total actual recovery energy by cardinality has been made. The first omitted term on either side may carry all the energy. Both (3) and (6) are one-sided necessary constraints.

## 3. Deterministic comparable-modulus second moment

Let an integer N>=1 and real constant C>=1 be given, and choose integers D<L<=H with H-L<=C N. Define S={n in [L,H]:a_n!=0}, K=|S|. For each integer modulus g in [N,2N], and each occupied residue a modulo g in S, use A_(g,a)={n in S:n≡a mod g}. Each is eligible in (3). Let
    Z_g= sum_(occupied a) integral_(u_0)^infinity E_(A_(g,a))(u) du.
Singletons contribute exactly zero under the finite-fiber hypothesis. For each nonsingleton lane, q-p<=C N, and its contribution is <=C_* C/N. Charge that lane to its distinct endpoint pair. For a fixed distinct unordered support pair, the number of g in [N,2N] dividing its positive difference is at most floor(C): if difference=j g then 1<=j<=C, with each j giving at most one g. There is at most one charged lane per pair and modulus. Therefore
    sum_(g=N)^(2N) Z_g <= (C_* C floor(C)/N) binom(K,2),
    (1/(N+1)) sum_g Z_g <= (C_* C floor(C)/2) (K/N)^2.       (7)
This is a quadratic deterministic collision budget, not an independence or typical-phase assumption. The same estimate holds with Z_g replaced by the sum of the energy exposures in (6), multiplying the right sides by two. It is uniform over the choice of the single band and over all exterior radii; the radial integration spans the whole ray. Under global zero upper density, for bands with H=O(N), K=o(N), so the average exposure is o(1) at all such large cutoffs. Even the exceptional-modulus count with Z_g>eta is bounded by the total divided by eta. This controls a specific *positive log dominance* defect, not the variance of all residue lane energies and not a count of mandatory repairs.

## 4. Explicit adversarial wall: broad maxima erase all comparable-lane exposures

There is a single entire globally Fabry-sparse series with divergent positive reciprocal support sum, for which ALL the comparable-modulus exposure functionals above vanish for every sufficiently large radius (uniformly over bands of span <= C N and moduli >=N, C fixed). Thus one cannot obtain a positive lower bound on these exposures from sparsity and entireness alone. It is not asserted to be finite-fiber.

Take S={0,1} union over k>=2 of multiples of k in [2^k,2^(k+1)). Set a_n=1/n! on S and zero otherwise. Entire convergence follows directly by comparison with exp(|z|). The set has zero upper density: for k>=k0, counting the multiples up to X gives <=X/k0+O(log X), with fixed finite smaller blocks. Its positive reciprocal sum diverges since a full block contributes >=(2^k/k-1)/2^(k+1), with harmonic lower bound. This is one fixed series, not a sequence of finite jets.

For r large write M=floor r and J=floor sqrt(M). Let t_n=r^n/n!. The ratio t_(n+1)/t_n=r/(n+1) shows t_M is a maximum of the unrestricted positive sequence. For 0<=j<=J,
    t_(M+j)/t_M >= (1+j/M)^(-j) >= exp(-1),
    t_(M-j)/t_M >= (1-j/(M+1))^j >= exp(-2),
for M>=4. The latter follows by bounding -log(1-x)<=2x on 0<=x<=1/2; both elementary log bounds follow by integrating 1/(1+x) or 1/(1-x). At least one of the at most two dyadic blocks meeting [M-J,M+J] contains at least J consecutive positions for all sufficiently large M. Those positions contain >=J/k-1 supported multiples of its block index k<=log_2(2M), so the number of supported terms in the interval tends to infinity. With mu(r)=max_(n in S) t_n<=t_M, it follows that
    sum_(n in S) t_n / mu(r) -> infinity.                     (8)
For any lane of modulus g>=N in a band of span <= C N, the number of terms is <=floor(C)+1. Thus its total absolute mass is <=(floor(C)+1) mu(r); its Mahler measure is <= that mass by the circle triangle inequality. By (8), for all large r the omitted mass is greater than the lane mass, simultaneously for every such N, band and lane. Every E_A is then zero. This also forces the coefficient-normalized exposures (5) and (6) to vanish since they are bounded by E_A and 2 E_A. No finite-fiber property was used. The example has growth at most exp(r); it is not a counterexample to #517.

Genuine zero-free controls: F=exp(z^m) for any fixed positive integer m has support density 1/m, arbitrarily small in the family, and the same broad-maximum property by applying the preceding factorial comparison to r^m. Its comparable-lane exposures are eventually zero. For concentrated coefficients and blank windows, take F=exp(-sum_(k=1)^L z^(dk)/k) with d,L>=1. Formal log expansion at zero gives F=1-z^d+z^((L+1)d)/(L+1)+ higher terms, so the next supported term after d is exactly (L+1)d. This is genuinely zero-free entire and the gap length is arbitrary; on r=1 the monomial z^d does not strictly dominate the omitted constant. It is consistent with (3), not a Fabry counterexample. For a narrow band of several comparable terms, z^p(1+z^g+z^(2g)) has three equal terms at r=1, no dominant monomial, and a root-distance kernel cost of order 1/g after compression. Adding a sufficiently small constant and sufficiently small entire upper tail makes the band exposure positive over a whole small interval while no monomial dominates there. By (3), if p>D and that interval is exterior, this construction cannot be finite-fiber with degree D. This is a winding test strictly beyond testing one term; no claim of full infinite-fiber resolution for arbitrary sparse series.

## 5. Certification and residual

Finite checker uses exact integer/rational arithmetic for compressed root-distance products, coefficient capacities via ordinary binomial, residue pair incidence and quadratic bound, finite two-sided Cauchy-Schwarz, factorial near-maximum lower bounds, and locked-window recurrences. Finite arithmetic is not proof of an analytic limit. Lean candidates isolate finite positive-part sums, two-energy Cauchy-Schwarz, and the scalar quadratic normalization; no formal proof of winding, logarithmic integrals, or infinite passage is asserted. Local lean/lake absent (command -v checked). Dedicated exact-head warning-as-error replay, admission scan and named transitive standard-axiom audit required. Report observed CI status separately.

Residual target: derive a nontrivial positive residue-band exposure on actual comparable cutoffs using the SAME finite-fiber factorization P exp G (or combine (2) with signed/logarithmic or masked quotient constraints). The fixed sparse factorial example proves that entireness and Fabry support alone cannot force exposure; #85's envelope movement alone also does not count recovery indices. Do not conflate small upper support density with a narrow set of significant terms or infer a density contradiction from (7). No full solution, certified analytic reduction, external search, GRH premise, merge, registry/upstream action or priority claim.
