# Saturated radial-shift elimination and signed reciprocal-series transport

2026-12-13 (Chicago). **WRITTEN supporting theorem and obstruction. Unrestricted Erdős 517 remains open.** Neither the analytic arguments nor the full reduction are kernel-certified.

## Scan, specification, gap ledger

Read canonical Svyable/formal-conjectures main AGENTS.md (blob 0e9ed03d43828254182649b4f99e02c3832305dd), FormalConjectures/ErdosProblems/517.lean (41f277cb76d31a525d257cbb79e27149207ec11a), and HasGaps.lean (9e417ea87f7cc04b88e7e509d35db0f19eba90fb). Reviewed own PR inventory through #94, including #6, #13, #38, #47-53, #56-62, #71-76, #83-94; read #94 full proof at a86e0adeeaec9ec362155017d5608d87d09d0318. Its dedicated run 49200901055 failed at workflow setup, not at a mathematical check: job 151357986133 could not resolve the same pinned lean-action revision as main. Ordinary CI was green, which is not its dedicated gate. Requested one retry of the failed job, retaining the pin. No external browsing, GRH premise or outside solution used.

Apex unchanged: for strictly increasing natural n_k with real n_k/k -> infinity, all a_k nonzero and HasSum (a_k z^(n_k)) (f z) for every complex z, every complex fiber is infinite. Written reduction: subtract a finite-fiber value, remove the initial monomial, normalize the constant, factor the finitely many remaining zeros into P and integrate the entire logarithmic derivative of the zero-free quotient. Exclude every nonpolynomial F=P exp G with zero upper actual Taylor-support density, F(0)!=0. Conversely such F is a counterexample at zero. Fixed shifts and a finite change of support preserve zero upper density; counting at supported cutoffs gives the equivalence with Fabry gaps. The reduction is not newly kernel-certified.

Ranked gaps: (1) force positive actual upper support density for the same F; (2) connect exact phase defects to simultaneous stabilized logarithmic jets and recover a quantitative lower bound; (3) remove the unbounded high-frequency derivative multiplier and outward-radius margin in the phase upper budget of #94. This cycle attacks (3) and gives a signed test for (2). Replace Euler derivatives by inward real shifts, use discrete sign crossings (not continuous Rolle) and exact phase averaging. The price is wrapped phase increments rather than total unwrapped variation; the distinction is essential. The new budget has no outer-radius derivative amplification and no mandatory retreat from the tagged circle. It is not claimed to improve #94 for all choices of parameters or to give a new fixed-scale qualitative contradiction. Rechecked own PR inventory before opening isolated branch.

## 1. Exact saturated multiplier on the true entire tail

Let F(z)=sum a_n z^n be nonzero entire, S its actual support, d in S, k=#{s in S:s<d}. Let h>0, q=exp(-h), and T_h f(z)=f(q z). Define the normalized operator
    A_h=product_(s in S,s<d) (I-exp(h s) T_h)/(1-exp(-h(d-s))).
The denominators are positive; operators commute. Applying it to the actual power series on compact disks gives
    A_h F(z)=a_d z^d H_h(z),
    H_h(z)=sum_(j>=0)(a_(d+j)/a_d) w_j(h) z^j,
    w_j(h)=product_(s<d,s in S)
            (1-exp(-h(d+j-s)))/(1-exp(-h(d-s))).
Here H_h(0)=1. All power series are genuinely entire: the shifts are finite and inward, and the normalized weights below are bounded independently of j. Every occupied n<d is killed exactly. No tail is truncated.

The weights satisfy
    1<=w_j(h)<=min(W_j, exp B_d(h)),
    W_j=product_(s<d)(d+j-s)/(d-s),
    B_d(h)=sum_(s<d) -log(1-exp(-h(d-s))).                 (1)
For the first upper bound, (1-exp(-hx))/x is decreasing for x>0, since it equals integral_0^h exp(-tx) dt. Thus w_j(h)<=W_j, the exact Euler multiplier in #94, strictly when k,j>0. For the second upper bound each numerator is <=1. The saturation is independent of j, unlike the Euler multiplier's degree-k growth.

Two explicit bounds, with the zero case k=0 understood as B=0:
    B_d(h)<= min(2/h, k log(e(1+1/(hk)))).                (2)
Indeed the increasing ordered distances d-s are at least 1,...,k. The first bound follows by expanding the positive logarithm series and summing:
    sum_(l>=1) -log(1-exp(-h l))
       =sum_(m>=1) 1/[m(exp(h m)-1)]
       <=(1/h)sum_(m>=1) m^-2 <=2/h.
For the second use (1-exp(-x))^-1<=1+1/x from exp(x)>=1+x, and
    product_(l=1)^k(1+1/(h l))
       <= (k+1/h)^k/k! <= [e(1+1/(hk))]^k
by integrating log t to bound log(k!). These are exact deterministic counts of actual support distances, not averages over independent gaps.

At any R>0 define the genuine tail energy
    E_d^+(R)=sum_(j>=0) |a_(d+j)/a_d|^2 R^(2j)>=1,
    E_h(R)=sum_(j>=0) |a_(d+j)/a_d|^2 w_j(h)^2 R^(2j).
By (1),
    (1/2)log(2 E_h(R))<= B_d(h)+(1/2)log(2 E_d^+(R)).   (3)
In particular this bound is evaluated at R itself, not an enclosing radius chosen to absorb high derivatives. The logarithms are finite by entireness and bounded weights.

## 2. Discrete sign loss and exact wrapped phase charge

For a finite real sequence x_0,...,x_m with all entries nonzero, let V be its adjacent sign-change count. If c>0, then the shortened sequence y_j=x_j-c x_(j-1), 1<=j<=m, has at least V(x)-1 sign changes after ignoring zeros. At each sign-change index of x, y_j is strictly of sign x_j. Those signs alternate at successive sign changes of x. Between these selected entries the shortened sequence therefore has at least one sign change per pair, even if other entries are zero. The V=0 case is automatic. Applied successively on an equally spaced log-radius lattice, each factor of A_h loses at most one sign change (generic phase/offset removes zero entries of intermediate sequences). The positive normalizations do not change signs.

Fix real A<U, a ray theta, and assume F does not vanish on the ray segment exp(x+i theta), A<=x<=U. Set
    Delta_h(x,theta)=dist_(2 pi Z)(arg F(exp(x+h+i theta))
                                  -arg F(exp(x+i theta))), 0<=Delta_h<=pi
when A<=x<=U-h. This is wrapped absolute phase increment, independent of argument branch. For two nonzero complex numbers, the proportion of projection directions phi mod pi for which their real projections Re(exp(-i phi)F) have opposite signs is their wrapped phase distance divided by pi: rotate the first to positive real, take the difference angle in [-pi,pi], and measure the symmetric difference of the two half-circle sign sets over 2pi. This uses a single phi for the entire lattice, no independence assumption.

For t in [A,U], take an offset v in [A,A+h), and all consecutive nodes v+jh in [A,t]. Prepend k earlier lattice nodes, where F is allowed to have zeros. Apply the sign lemma k times to the projections of F at the extended nodes. The resulting projected values of A_h F are exactly the values on the original nodes. At any real radius r>0 these are a positive multiple of
    H_(theta,beta)(r)=[exp(i beta) H_h(exp(i theta)r)
                     +exp(-i beta) conj(H_h(exp(i theta)r))]/2,
    beta=arg a_d+d theta-phi.
The right side extends to an entire function by replacing the second r by conjugate z before conjugating. Its constant term is cos beta. A sign change implies a distinct positive real zero in its open edge. Thus the number of sign changes of the original samples is <= k+n_(theta,beta)(exp t), where n counts all complex zeros of H_(theta,beta) in that disk, with multiplicity. Genericity: each intermediate complex entire function is nonzero because the d-th coefficient survives; it has discrete ray zeros. For each lattice node discard the null offsets hitting those zeros and then the null projection directions making a nonzero complex value's projection zero. There are only finitely many nodes for fixed A,U,h,k, and finitely many intermediate factors. The count inequality holds almost everywhere, including all t except immaterial endpoints. Empty or single-node sequences cause no issue.

Averaging the original sign count over v and phi gives exactly
    (1/(pi h)) integral_A^(t-h) Delta_h(x,theta) dx
        <= k+mean_beta n_(theta,beta)(exp t),                (4)
with empty integral interpreted as zero. To see the left equality, integrate the finite edge sum over the length-h offset interval; its translates partition the eligible start interval [A,t-h] up to endpoints.

Let R=exp U, J_(theta,beta)(R)=sum_(|alpha|<R) log(R/|alpha|) for the entire projected residual. For cos beta!=0 the root count integral from A to U is bounded by J (each root contributes at most its logarithmic depth). Integrate (4) in t and use Tonelli:
    (1/(pi h)) integral_A^(U-h) (U-h-x) Delta_h(x,theta) dx
        <= k(U-A)+J_theta(R),                               (5)
where J_theta is the mean over beta mod pi. This is valid for U-A>=h. No assumed absence of aliasing: Delta_h is wrapped, not unwrapped total variation.

For completeness, factor the finitely many roots of H_(theta,beta) on the disk; the remaining logarithmic modulus is harmonic. The angular log mean of each linear factor is log max(R,|alpha|) by the power series of log(1-w) (at equality use integrability of the log singularity, or L2 convergence of its cosine series). This proves Jensen's formula with subtraction of log|cos beta|. For complex A0,B0 not both zero,
    mean_beta log|(exp(i beta)A0+exp(-i beta)B0)/2|
       =log max(|A0|,|B0|)-log 2
by the same log identity. With A0=B0=1 it gives mean log|cos beta|=-log 2. Apply and cancel the constants:
    J_theta(R)=mean_t log max(|H_h(R exp(i(theta+t)))|,
                             |H_h(R exp(i(theta-t)))|).
Fubini holds: positive log parts bounded above on the circle, and the beta-averaged negative parts controlled by a constant minus the integrable logarithm of one H_h value. Common zeros occur only on a finite set of t. Concavity of log, max(a,b)^2<=a^2+b^2, and exact Fourier orthogonality on the actual entire series give J_theta(R)<=(1/2)log(2 E_h(R)). Combine with (3),(5) to obtain the main inequality:
    integral_A^(U-h) (U-h-x) Delta_h(x,theta) dx
       <= pi h [ k(U-A)+B_d(h)+(1/2)log(2 E_d^+(R)) ].      (6)
The right side is the same for EVERY theta. It contains no outer radial margin and no j-dependent derivative weight. The exact J_theta form (5) is sharper. This is a deterministic phase-transport theorem, not an assumption about the sign distribution of coefficients or Taylor phases.

## 3. Same-circle comparable cutoffs and all-step control

Take d=nu(U), the largest maximum-term index at R, for nonpolynomial F with nonzero constant. The central index is nondecreasing, locally bounded and unbounded: log mu(U) is a locally finite maximum of affine lines log|a_n|+nU (high terms tend uniformly to zero on compact radius intervals), and every fixed initial segment is eventually dominated by a fixed later supported term. The envelope is convex and piecewise affine on compacts with derivative nu away from ties.

Outside a set of finite Lebesgue measure in U, for sufficiently large d,
    nu(U+1/d)<=2d.
To see this, for each large dyadic threshold 2^j let tau_j be its first crossing. If 2^j<=d<2^(j+1) and the next step reaches threshold 2^(j+1), U lies in [tau_(j+1)-2^(-j),tau_(j+1)]. Exclude these intervals, whose total length is finite, allowing skipped levels and endpoint ties. Else nu(U+1/d)<2^(j+1)<=2d. Convexity then gives log mu(U+1/d)-log mu(U)<=2. Consequently each normalized coefficient on the tagged circle is bounded by
    |a_(d+j)| R^(d+j)/mu(U) <= exp(2-j/d)
and
    E_d^+(R)<=exp(4)/(1-exp(-2/d))<=exp(4)(1+d/2).          (7)
The regularity argument uses the true entire function and no fixed order bound. Formula (6) itself needs no regularity or larger-radius hypothesis; (7) just verifies a useful energy bound at regular radii.

Suppose global zero upper support density. Put eps=k/d ->0 and h=lambda/d for fixed lambda>0. For L=U-A fixed and U large beyond all zeros when F=P exp G, (2),(6),(7) give, uniformly in theta,
    integral_(U-L)^(U-h) (U-h-x) Delta_h(x,theta) dx
      <= pi lambda [eps L + eps log(e(1+1/(lambda eps)))
                         +O(log d/d)] ->0.                 (8)
More generally, for all h in [H,2H] with H>0, 2H<L, the same upper bound with h replaced by 2H outside the brackets and B_d(H) inside them follows from monotonicity of B_d. Thus if H k ->0 and H log(2 E_d^+)->0, the weighted defect tends uniformly to zero on this whole range of steps. This includes H=1/sqrt(kd) for infinite support at regular sparse cutoffs, where H d ->infinity. To remove the weight, split off the last interval of length t>0: the unweighted integral is <= weighted bound/t + pi t. Optimizing t (or taking fixed t then decreasing it) gives unweighted L1 coherence of the wrapped phase increments. A positive limiting weighted defect at h=lambda/d would force actual positive upper density by (8), with explicit monotone dependence on eps. No such lower bound is claimed here. The fixed-L vanishing itself is not a new full-solution route: #89's growth law and #94's derivative bounds can also force inner-circle smallness after a retreat. The new information is the exact same-circle finite-step budget, no unbounded Euler weights, and all-step transport.

## 4. A signed reciprocal-series Hankel test on the same budget

Let F=P exp G, F(0)!=0, degree(P)=D. For t in [A+h,U] assume e^A greater than twice all root moduli of P. Define the two entire reciprocal half-series
    X_h(z)=exp((G(z)-G(qz))/2)=sum u_n z^n,
    Y_h(z)=1/X_h(z)=sum v_n z^n,
with u_0=v_0=1. The angular phase of exp(G(z)-G(qz)) is exactly X_h(z) conj(Y_h(z)). Its real part is a cosine, hence
    D_h(t)=mean_theta [1-cos(Im(G(z)-G(qz)))]
          =-Re sum_(n>=1) u_n conj(v_n) exp(2nt)>=0,
    z=exp(t+i theta).                                      (9)
This is exact Fourier orthogonality, not independence or a termwise sign assumption. Absolute locally uniform convergence follows from Cauchy-Schwarz or the entire series on compact disks. For the finite-zero factor the change of its argument over one step is at most 2Dh: each term z/(z-alpha) has modulus <=2 along that segment. Since 1-cos x<=dist_(2pi Z)(x,0) and this distance satisfies the triangle inequality, D_h(t)<=mean_theta Delta_h(t-h,theta)+2Dh. Multiply by U-t and integrate (6):
    0<= -Re sum_(n>=1) u_n conj(v_n) I_n
       <= pi h[kL+B_d(h)+(1/2)log(2 E_d^+(R))]
                              +Dh(L-h)^2,                  (10)
    I_n=exp(2nU)[1-(1+2n(L-h))exp(-2n(L-h))]/(4n^2),
    L=U-A.
The I_n formula is elementary integration; exchange of sum/integral on the compact log interval is justified by absolute uniform convergence at R. This gives a simultaneous signed test of actual logarithmic coefficients using only actual Taylor energy on R. Specifically the coefficient recursions for X_h and Y_h are
    n u_n= sum_(m=1)^n [m(1-q^m)g_m/2] u_(n-m),
    n v_n=-sum_(m=1)^n [m(1-q^m)g_m/2] v_(n-m).
For any exact Taylor section T_e through supported degree e, with nonzero roots alpha_i and P roots beta_j, for m<=e the quantity m g_m equals sum beta_j^(-m)-sum alpha_i^(-m), by agreement of logarithmic Taylor jets and expanding log(1-z/alpha). Thus the first e entries in each reciprocal half-series can be computed from ANY later nested section's stabilized moments. No tail of (10) has been discarded or bounded by finite jets. In particular (10) is not a positive termwise Hankel energy: if G(z)=a z, the two coefficient series are exp(bz), exp(-bz) for b=(1-q)a/2, and the signed summands alternate (-1)^n |b|^(2n)/(n!)^2. Their absolute sum is unbounded as |b| increases even though D_h(t)<=2. One must keep cancellation and entire-tail control; this is the remaining problem, not an implicit positivity assumption.

## 5. Strict improvement and same-function adversarial wall

There are genuine zero-free entire controls for which the exact Euler-reflected Jensen charge at the tagged circle is arbitrarily larger than the new finite-shift charge. For integer m>=1 and J>=5 take
    T(z)=(1+z^m/2)^4+(1/64) z^((J+1)m).
At |z|<=1 the polynomial (1+z^m/2)^4 has modulus >=1/16, larger than the added term. It has a holomorphic log on a slightly larger disk (expand 4 log(1+z^m/2)+log(1+ added/(1+z^m/2)^4)); the radius may depend on J. Let F_N=exp(trunc_N log T), for N>=(J+1)m. These are genuine zero-free entire functions, with exact Taylor coefficients of T through N and convergence to T uniformly on a disk of radius >1 by log-series convergence. Arbitrarily long exact blank windows after the last displayed term are available by increasing N. At R=1 the unique maximum-term index of T is d=m (coefficient 2), and for sufficiently large N the same holds for F_N: earlier coefficients fixed, and sup norm convergence bounds every later coefficient by Cauchy's formula. Prefix k=1. At h=1/m the saturation W_infty=(1-exp(-1))^-1 is independent of J,m. For T, E_d^+(1) is bounded by an absolute constant (the few coefficients of the fixed binomial polynomial and one tail coefficient); for F_N the same uniform bound with additive slack follows by Parseval and convergence on the unit circle. The Euler residual of T has high-term coefficient (J+1)/128 at degree J m, while the sum of the fixed low coefficients is bounded independently of J,m. For large J this high term dominates on the unit circle, so the angular mean log modulus is >=log((J+1)/128-O(1)) ->infinity. For fixed J,m, Euler residuals for F_N converge uniformly there by Cauchy derivative convergence on the larger disk, and the mean remains arbitrarily close when the limiting circle is zero-free. The reflected Euler Jensen budget of #94 is at least that angular mean (average max >= average of first argument), hence diverges along such controls. The saturated charge (3) remains bounded. This is a strict finite-budget improvement on actual entire zero-free functions at a central cutoff, not a claim of uniform improvement over all possible outer-radius choices in #94.

Aliasing cannot be silently removed. For a finite positive log grid t_0<...<t_M (ordinary radii), append to any real locked log polynomial g(z) the term i B z^N product_j(z-t_j) with integer N beyond the Taylor lock. Its imaginary part vanishes exactly at the grid nodes, but along the real segment its variation can be made arbitrarily large by |B|. The exponential is zero-free entire and the locked Taylor jet is unchanged. More strongly one fixed entire F with arbitrarily fine cofinal log grids, almost zero wrapped sample phase, unbounded unwrapped phase variation, and arbitrarily long exact blank windows can be constructed as follows.

Start G_0=z with Taylor lock through degree 1 and radius R_0=1. At stage l fix tolerance epsilon_l=2^(-l-10), earlier polynomial G_prev and lock L_prev. Choose an actual supported degree d>L_prev of exp G_prev as large as needed (it is nonconstant zero-free, hence not polynomial by the fundamental theorem of algebra). Its section T_d converges uniformly on |z|<=2R_prev to exp G_prev, which has positive minimum there. Thus log(T_d/exp G_prev), expanded as log(1+w), is holomorphic and arbitrarily small on that disk and starts in degree d+1. Truncate through M=(l+2)d; Cauchy's bound on the smaller disk gives norm at most twice the sup on the larger disk, independent of M. Choose d large so this correction has norm <=epsilon_l/3 on R_prev, and add it to G_prev. Exponentiation then agrees with T_d through M, locking the blank (d,M] and preserving all earlier locks.

To ensure the example is NOT a Fabry counterexample, force a dense recovery block from M+1 through L=(l+2)M: successively adjust each corresponding logarithm coefficient by an arbitrarily small complex increment avoiding the single bad value that would make the exponential coefficient zero. This follows from the coefficient formula for exp with constant term 1: dependence on the newest log coefficient is affine with slope 1. Choose each increment so the finite sum has norm <=epsilon_l/3 on R_prev. The blank and all previous locks survive.

Let t_j=B(1+1/d)^j, 0<=j<=d, with B>2R_prev and growing unboundedly, and select one point strictly inside each adjacent interval (e.g. arithmetic midpoint). These finitely many distinct nodes are exterior; their log-grid step tends to zero and interval length d log(1+1/d) tends to one. Denote all nodes by b_i and the current polynomial by g. Prescribe G(b_i)=0 at grid nodes and G(b_i)=i l^2 at midpoints. Let L_i(z) be the finite Lagrange basis polynomials with L_i(b_j)=delta_ij. Add
    z^N sum_i [(desired_i-g(b_i))/b_i^N] L_i(z)
with N>L chosen so large that its norm on R_prev is <=epsilon_l/3. This is possible since every |b_i|>2R_prev and the fixed finite basis norms are finite; the correction has zero jet through L and exact desired values at all nodes. Set R_l larger than all nodes and previous radius, L_prev=L. This completes one stage with total compact change <=epsilon_l.

The increments sum uniformly on every compact disk; their entire polynomial limit G is entire by the Cauchy integral formula. Future stages preserve all locked exponential jets (Cauchy coefficient convergence) and change each earlier prescribed value by at most sum_(j>l) epsilon_j, tending to zero. Therefore F=exp G is one fixed zero-free entire function with F(0)=F'(0)=1, lower support density zero at M, upper density one at L, and wrapped differences across every edge of its l-th exterior grid tending uniformly to zero while the actual phase variation on that segment is >=2d(l^2-2 sum_(j>l) epsilon_j), using the exact continuous phase Im G. This construction is an obstruction to replacing (6) by unwrapped variation without controlling mesh relative to actual phase oscillation. It does not assert that the grid covers all offsets or is tied to the central index, nor does it provide an obstruction under the full global upper-density assumption.

## 6. Certification, remaining gap

Exact finite checker exercises discrete sign loss, finite-shift annihilation/saturation vs Euler factors, normalized reciprocal half-series recurrences and interpolation locks, including same-circle high-lag controls. These are finite algebra checks, not proof of the analytic limits or Jensen integrals. Local lean/lake absent (command -v checked); finite Lean candidate declarations isolate one-step sign and multiplier inequalities, with strict exact-head and named standard-axiom audit. Keep draft until verification. The residual highest-leverage problem is to lower bound the actual signed expression (10) or a comparable-cutoff phase defect on ONE globally sparse finite-fiber F, using its nested section moments without replacing a signed entire series by independent terms or a finite jet. The same-function alias construction proves why a single sampled grid cannot stand in for continuous variation. No full resolution, certified analytic reduction, priority claim, external submission or merge.
