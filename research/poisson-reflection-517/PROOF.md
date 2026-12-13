# Top-gap Poisson contraction and joint reflected logarithm defect

2026-12-12. WRITTEN finite analytic theorem and exact rational regression; Lean algebra candidates pending CI. Not unrestricted #517 resolution.

## Scan, specification and dependency ledger

Read canonical Svyable/formal-conjectures AGENTS.md (main blob 0e9ed03d43828254182649b4f99e02c3832305dd), and its exact 517.lean statement (main blob 41f277cb76d31a525d257cbb79e27149207ec11a). Research base 5cf834053745f20239324e5d5ca9f10b33d66ce3, toolchain v4.35.0-rc2. Read own Challenge.lean, RANK-TRUNCATION-517, BOREL-RESIDUE-RIGIDITY, RECIPROCAL-REFLECTION-DEFECT, DYADIC-ANNULUS-WALL, and screened 15 open PR descriptions. The closest approaches use one-frequency reflected Cauchy-Schwarz, sparse angular Fejer counts, or filtered logarithmic sampling. Here exact top-gap moments give an operator contraction simultaneously for all frequencies through the gap; radial transport preserves that contraction with an integrable loss even at the smallest escaping root radius. No outside literature, external conjecture assumptions, or priority claim.

Exact target: for strictly increasing n_k with n_k/k -> infinity, nonzero a_k and HasSum of a_k z^n_k to f(z) for every complex z, every complex fiber is infinite. Backward skeleton: finite fiber => polynomial times exponential => zero upper support density impossible for nonpolynomial P exp G. Factor by the finitely many zeros; the logarithmic derivative of the zero-free quotient is entire and its primitive exponentiates to that quotient after normalization. Strip an initial monomial and scalar, so F(0)=P(0)=1, G(0)=0; this preserves density zero. Positive support density is still the decisive open gap. Rank the joint reflection transport ahead of another single-moment inequality, because it bounds all accessible log coefficients at the SAME section radius without a factor equal to the number of frequencies. Full radial-defect versus support-count control is missing. No Borel independence or GRH claim is used.

## Finite theorem

Let x_1,...,x_n be nonzero complex nodes in the closed unit disk, counted with multiplicity, and suppose sum_i x_i^j=0 for 1<=j<=h. Let E be a nonempty subset of node indices with u_i=-log|x_i| in [0,W] for i in E, where W=max_{i in E} u_i. Write N(t)=#{i in E:u_i>=t}, A=sum_{i in E} u_i and

    D_j = sum_{i in E} (x_i^(-j)-conj(x_i)^j),
    L^2 = sum_{j=1}^h |exp(-W j) D_j / j|^2.

Then

    L <= 2 sqrt(n) integral_0^W sqrt(N(t)) K_W(t) dt,
    K_W(t)=1 for t<=W/2, sqrt(t/(W-t)) for W/2<t<W.

In particular L <= (2+pi/2)n W and L^2 <=18 n W A. W=0 gives L=0. These bounds do not involve hW, phase separation, or independence; the frequency range is the whole top gap. The integrable endpoint is interpreted as an improper integral. Empty E gives zero.

### Proof, from finite orthogonality

For any polynomial p(z)=sum_{j=1}^h v_j z^j and |x|<1, define the probability measure on the unit circle with Poisson density (1-|x|^2)/|exp(i theta)-x|^2 relative to dtheta/(2pi). Multiplying the geometric series gives its moments integral exp(i j theta)=x^j for j>=0, and the conjugate moments for negative j. For |x|=1 use the point mass at x. Thus p(x) is the integral of p; Cauchy-Schwarz gives |p(x)|^2 <= integral |p|^2. Sum over all nodes. Every cross-frequency term in |p|^2 has difference at most h-1 and vanishes on summing these measures by the exact moment assumption. Therefore

    sum_i |p(x_i)|^2 <= n sum_j |v_j|^2.

This contraction passes to every subset by positivity, not by an independence assumption. By finite-dimensional duality (apply Cauchy-Schwarz and take the supremum over unit v), the vector (sum_{i in B} conj(x_i)^j)_{j=1}^h has Euclidean norm <=sqrt(n |B|).

For 0<t<W, set B={i in E:u_i>=t}, s=exp(2t-W). The same bound holds for (s x_i) on B with multiplier K_W(t). If t<=W/2, s<=1, this follows by replacing v_j by s^j v_j in the contraction. If t>W/2 then s>1 but |s x_i|<=exp(t-W)<1 for i in B. We compare Poisson densities on the same ray at radii r and r'=sr. For 0<=r<=r'<1 and c=cos(theta), cross multiplication gives

    (1+r'^2-2r'c)(1-r)^2
       -(1+r^2-2rc)(1-r')^2
      =2(1-c)(r'-r)(1-rr') >=0.

Hence the ratio of the new density to the old is bounded by
    K=(1+r')(1-r)/((1-r')(1+r)).
For fixed s>=1 this ratio increases with r: writing N_s(r)=(1+sr)(1-r), D_s(r)=(1-sr)(1+r), the cross difference
    N_s(R)D_s(r)-N_s(r)D_s(R)=2(R-r)(s-1)(1+s R r)>=0
for r<=R<1/s. At r=exp(-t) the ratio is tanh(t/2)/tanh((W-t)/2)<=t/(W-t), since tanh is concave and vanishes at zero (its derivative sech^2 decreases on the positive axis). Summing the Poisson majorants over B, then all original nodes, yields sum_B |p(s x_i)|^2 <= n K_W(t)^2 sum_j |v_j|^2. Duality yields the claimed subset vector estimate.

For each i, x_i^(-j)=conj(x_i)^j exp(2j u_i), hence
    exp(-W j) D_j/j = 2 integral_0^W sum_{i in B(t)} conj(s(t) x_i)^j dt.
The endpoint convention at u_i has no effect. Apply the Euclidean triangle inequality to the vector integral, then the subset bound. This proves the stated integral inequality. It is finite-dimensional; no exchange with an entire-function limit occurs.

Using N<=n, the integral of K_W is W(1+pi/4): substitute t/W=sin(theta)^2 on the second half. This yields (2+pi/2)nW. For the profile-sensitive bound, on the first half Cauchy-Schwarz gives integral sqrt(N)<=sqrt(W A/2), since integral N=A. On the second half use t N(t)<=A, so the integrand is <=sqrt(A/(W-t)); its integral is <=2 sqrt(W A/2). Multiplying by 2 sqrt(n) and squaring gives 18 n W A.

## Transport to the exact Taylor section

Let T be a degree-n Taylor section of normalized F=P exp G, agreeing through M>=n, and let its top h coefficients below the leading one vanish. Its nonzero roots are alpha_i and reciprocals b_i=1/alpha_i. The reversed polynomial normalized at zero has zero coefficients through h, hence so does its formal logarithm. Expanding log(1-alpha_i z) gives sum alpha_i^j=0 for 1<=j<=h, exactly.

For large sections under the finite-zero hypothesis, isolate the D=deg P bounded roots near the true nonzero zeros of P (counting multiplicity), the remainder E escaping each fixed disk. This follows from uniform Taylor convergence and the argument principle on disjoint circles around the true zeros and on a larger fixed circle avoiding them. No uniform approximation on expanding circles is required. Choose C=1/max_{i in E}|alpha_i| so x_i=C alpha_i have modulus <=1 for all roots for sufficiently large sections. Then r_*=exp(-W)/C=min_{i in E}|alpha_i|.

Let c_i be the reciprocals of the true zeros and write g_j=[z^j]G. The normalized germ log T agrees with log F through M, hence sum_all b_i^j=sum_true c_i^j-j g_j. The reverse moments yield sum_E b_i^(-j)=-sum_near b_i^(-j). Define the exact finite-zero correction
    e_j=(sum_true c_i^j - sum_near b_i^j
           + C^(2j) conj(sum_near b_i^(-j)))/j.
Since C^j D_j=sum_E b_i^j-C^(2j) conj(sum_E b_i^(-j)), the finite theorem gives

    sum_{j=1}^h r_*^(2j)|g_j-e_j|^2
       <= min((2+pi/2)^2 n^2 W^2, 18 n W A).

For P=1 the corrections vanish exactly, including at moving h; for P nonconstant no claim that weighted corrections vanish uniformly in growing h. At fixed j the unweighted e_j tends to zero by multiset root convergence and C->0. This is a joint necessary condition on EVERY section with a top gap, not a density theorem. It applies equally to adaptively selected sections. The explicit scaling reaches the nearest escaping root, not an artificially shrunk radius depending on h.

## Sharp-order wall and adversarial checks

For A0=B0+1 positive integers, take B0 copies of x=1 and A0 copies of x=-B0/A0. Their first moment is exactly zero. W=log(A0/B0), n=A0+B0, and the h=1 scaled defect is A0-B0^2/A0. Its ratio to n/B0 is B0/A0 ->1, and W<=1/B0. Thus no universal o(nW) bound holds even as W->0. Repeat all multiplicities L0 times and take C=B0/[L0(A0^2-B0^2)]. The polynomial with roots alpha=x/C and constant one has log coefficient g_1=1 and smallest root modulus L0(A0^2-B0^2)/A0, arbitrarily large. For ANY M>=degree, exp of the degree-M truncation of the germ log of this polynomial is a genuine zero-free entire extension matching exactly through M. Thus it can have an arbitrarily long following blank window while obeying the bound, with fixed first coefficient. This family is not a single Fabry function or a disproof of eventual density rebound.

Reproduce: python3 research/poisson-reflection-517/check.py. Locally executed 192 exact cyclic packet fixtures (multiple radial depths, q=1..8 and gap h=2q-1, signed direct moments nonzero), plus 996 exact algebra and sharpness checks; SHA256 of tested script 629df9297f3c692aff8355f7dce4f294c78a2526e15037ada18cf86a342778d9. Packet Gram matrices have blocks of size at most two, tested exactly via their principal minors. Rational energy tests use weaker rational majorants, not numerical claims about pi/log. These checks are not a proof of the analytic theorem.

Lean candidates certify only the two cross-multiplication inequalities, not Poisson integration, the operator inequality, or the entire-function transfer. No local Lean executable. Dedicated CI checks warning-as-error, named axiom outputs, and the exact regression script. Until exact-head CI is observed the candidates are unverified.

## Residual target

The bound enforces radial thickness/total logarithmic depth whenever the simultaneous log energy at the escape radius is large. It does NOT establish that Fabry support gives a sufficiently small n W A (or even small W) on any sequence, and for finite P the weighted correction must be tracked. Next high-leverage gap: charge the logarithmic depth profile to actual intermediate Taylor support across nested sections, using exact low moments and the joint bound rather than separate per-frequency budgets. Cofinal thin annuli or long blank windows alone cannot do this, as the existing cascade obstruction and the example above show. The full target remains unresolved; no external submission or solved-status change.
