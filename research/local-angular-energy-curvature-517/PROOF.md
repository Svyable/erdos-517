# Local angular energy, signed entropy, and radial curvature

2026-12-13. **WRITTEN supporting theorem and obstruction. Unrestricted Erdős 517 remains open.** The analytic argument is not kernel-certified.

## Scan, specification, gap ledger

Read Svyable/formal-conjectures main AGENTS.md blob 0e9ed03d43828254182649b4f99e02c3832305dd and exact unrestricted FormalConjectures/ErdosProblems/517.lean main blob 41f277cb76d31a525d257cbb79e27149207ec11a before proof construction. Own PR inventory through #86; read #86 proof at 406c04899c656fdfec4a556d500ad5ff7080b0c5 and reviewed #38/#41/#43/#55/#61/#65-74/#83-85 summaries. #85 repaired head b58f61768b2a62d0170bbaea02fa2c1d4bab11e0 dedicated CI 49160992718 and #86 dedicated CI 49161660176 completed successfully. These certify their finite Lean declarations only.

Apex: for strictly increasing natural exponents n_k with n_k/k tending to infinity, every a_k nonzero, and HasSum (a_k z^(n_k)) (f z) for each complex z, every complex fiber is infinite. Existing written reduction: subtract a finite-fiber value, remove the initial power of z, factor all remaining zeros into P and integrate the logarithmic derivative of the zero-free quotient. Exclude every nonpolynomial F=P exp G with F(0)!=0, P nonzero polynomial, G entire and zero upper Taylor-support density. Conversely such an F supplies a counterexample at zero. Not newly kernel-certified.

Ranked gaps: (1) global support-density rigidity for this SAME F; (2) obtain a signed/logarithmic obstruction when individual residue lanes have no positive dominance exposure; (3) relate angular clustering to radial growth, with true entire tails and adaptive radii. Attack (3). #85 used a strip Harnack inequality with a single angular high point and maximum-term plateaus. Here the normalization is the **energy-weighted mean index**, radial curvature is exactly twice the degree variance, and triangular angular smoothing gives a high point near EVERY angle or an exact exceptional-arc charge. The new signed entropy and autocorrelation conditions hold outside a set of finite logarithmic radial measure, not just on selected section cutoffs. A fixed entire sparse binomial-cluster adversary then locates the remaining wall. No external search, priority claim, GRH premise, or dependency on an unproved transfer theorem.

## 1. Exact local energy and radial curvature

Write F(z)=sum a_n z^n, S its actual support, D=deg P. Let u=log r,
    E(u)=sum |a_n|^2 exp(2nu), L(u)=(1/2)log E(u),
    x_n=a_n exp(nu)/sqrt(E(u)), w_n=|x_n|^2,
    d=d(u)=sum n w_n.
Thus sum w_n=1. Entireness gives absolute locally uniform convergence of all coefficient sums used here, including differentiated sums: at any fixed compact radial interval bound polynomial degree weights by an exponential factor and use the power series at a larger radius. Direct differentiation gives
    L'(u)=d(u), d'(u)=2[sum n^2 w_n-d(u)^2]>=0.                 (1)
For a nonpolynomial F, d is continuous, strictly increasing and tends to infinity. Indeed, the variance is positive whenever two distinct terms are nonzero; each fixed initial segment has energy fraction tending to zero because a single fixed nonzero higher-degree term eventually dominates that finite segment.

For 0<a<h define
    J_h=L(u+h)+L(u-h)-2L(u),
    W=sum_(n in S) exp(-2(h-a)|n-d|),
    U=sum |x_n| exp(a|n-d|).
All are genuine infinite-series quantities, W finite by geometric comparison. For w complex with |Re w|<=a,
    H(w)= F(exp(u+w)) exp(-d w)/sqrt(E(u))
has modulus <=U. The exponent d is real, not necessarily integer; the modulus of H is 2pi-periodic in Im w, and H is holomorphic. Its central circle has mean squared modulus one, so U>=1.

Split e^(2h|n-d|) by the sign of n-d and bound the sum by the sum of BOTH full shifted energies. Cauchy-Schwarz gives
    U^2 <= W [exp(2 B_+) + exp(2 B_-)],
    B_+=L(u+h)-L(u)-h d, B_-=L(u-h)-L(u)+h d.
Both B are nonnegative by (1), with sum J_h. Hence
    log U <= J_h + (1/2) log(2W),                              (2)
    0<=J_h<=h[d(u+h)-d(u-h)].                                  (3)
The last inequality follows by integrating d-d(u) on each side. The elementary bound W<=2/(1-exp(-2(h-a))) holds even for noninteger d: each side is a subseries of a geometric progression with first term <=1. These estimates neither replace a true tail by a jet nor assume a bound on the maximal degree.

Let 0<T<=pi and define the triangular angular average
    K_T(t)=(1-|t|/T)/T for |t|<=T, zero otherwise,
    m_T(theta)=integral K_T(t) |sum x_n exp(i n(theta+t))|^2 dt.
Its mean on the angular circle (normalized dtheta/(2pi)) is one. The function is continuous and strictly positive: an interval cannot be a zero interval of a nonzero analytic function. Direct integration gives the real nonnegative Fourier multiplier
    k_T(k)=(sin(kT/2)/(kT/2))^2 for k!=0, k_T(0)=1.
Indeed integrate the two linear halves, or expand K_T as the convolution of two normalized interval kernels of width T. Let
    C_k=sum_(n>=0) x_(n+k) conj(x_n) (k>=0),
    A_T= -mean log m_T >=0,
    V_T= mean (m_T-1)^2 = 2 sum_(k>=1)|C_k|^2 k_T(k)^2.          (4)
The nonnegative entropy A_T follows from log y<=y-1. The Fourier formula is exact by absolute convergence and Parseval: the coefficient of frequency k in m_T is C_k k_T(k); negative coefficients are their conjugates. Cauchy-Schwarz gives |C_k|<=1. There is no probabilistic independence premise.

## 2. Signed logarithmic transport by local high points

Assume the entire closed annulus exp(u-a)<=|z|<=exp(u+a) lies strictly beyond all roots of P. The function
    V(w)=log U-log|H(w)|
is nonnegative harmonic on the strip |Re w|<a and continuous on its closure. Its angular mean at x=Re w equals its mean at x=0 plus (d-D)x. Indeed the mean Re G(exp(u+x+i theta)) is Re G(0); each factor z-alpha of P contributes u+x to the mean log modulus by integrating the convergent log(1-alpha/z) power series. Thus the nonnegative inner-circle mean yields
    a(d-D)<=mean_theta V(i theta).                            (5)

For completeness, two points on the central line at distance ell in imaginary coordinate have Harnack ratio at most exp(pi ell/(2a)). Translate the first point to zero and map the strip conformally to the unit disk by tan(pi w/(4a)) (the Cayley transform of exp(i pi w/(2a))). At w=i ell the disk modulus is tanh(pi ell/(4a)). For nonnegative harmonic functions the disk ratio at z relative to zero is at most (1+|z|)/(1-|z|), obtained by the Poisson kernel on radius R>|z| and letting R increase to one. The kernel follows by summing the geometric Fourier series; its maximum is (R+|z|)/(R-|z|). Add a positive constant and take it to zero if necessary. Substitution gives the stated strip ratio.

For EVERY theta, there is theta' at distance <=T with |H(i theta')|^2>=m_T(theta), because m_T is an average with nonnegative kernel of mass one. Consequently
    V(i theta)<= exp(pi T/(2a)) [log U-(1/2)log m_T(theta)].
Integrate, use (2),(5), and rearrange to get the signed entropy-curvature inequality
    A_T >= 2 exp(-pi T/(2a)) a(d-D) - 2 J_h - log(2W).         (6)
Unlike single-lane dominance, this remains meaningful when many coefficients have comparable size.

There is also an exact bad-arc version which avoids estimating log m_T. For 0<eta<1 let b_eta be the normalized angular measure of {m_T<eta}. The good set is closed and nonempty since mean m_T=1. The distance of any angle to the good set is at most pi b_eta: every component of its open complement has length at most 2pi b_eta, and distance to one of its endpoints is at most half the component length. For a good center choose the preceding high point within T; for other angles first go to the nearest good center. Harnack and (5) give
    a(d-D) <= exp(pi T/(2a)+pi^2 b_eta/(2a))
                  [J_h+(1/2)log(2W/eta)].                    (7)
Chebyshev from the definition of V_T gives
    (1-eta)^2 b_eta <= V_T.                                  (8)
All measures here are on a single actual circle. One can retain the exact distance-to-good-set exponential integral instead of its maximum; (7) suffices below.

## 3. Adaptive regular radii with finite total exceptional measure

Fix real 0<alpha<1 and 0<beta<min(alpha,1-alpha), set T=d(u)^(-alpha), h=2T, a=T at large u. Except on a set of finite Lebesgue measure in the log-radius variable u, one has
    d(u+2T)-d(u-2T)<=d(u)^(1-beta).                            (9)
Proof: choose a large M_0, and consecutive levels M_(j+1)=M_j+(1/2) M_j^(1-beta). They increase unboundedly (a bounded sequence would have increments bounded below). Let tau_j be the unique crossing times d(tau_j)=M_j; by (1) all sufficiently large levels have crossing times. For u in [tau_j,tau_(j+1)] whose distance to both endpoints is at least 2 M_j^(-alpha), both adaptive endpoints stay in the level, and the change is <=(1/2) M_j^(1-beta)<=d^(1-beta). The excluded part of each level interval has length at most 4 M_j^(-alpha). On levels in [2^k,2^(k+1)), the increment is >=2^(k(1-beta))/2; therefore at most 1+2*2^(k beta) such levels occur. Summing 4 M_j^(-alpha) by dyadic blocks converges because alpha>beta. This proves (9) outside a set of finite measure, including any initial segment needed to keep the annuli beyond the fixed zeros.

At these regular radii, (3) gives J_h<=2 T d^(1-beta). The geometric bound on W in (2) gives log(2W/eta)=O(log d) for each fixed eta; this is o(T d^(1-beta)) because alpha+beta<1. Substitute in (6):
    liminf along regular u->infinity A_T/(T d) >= 2 exp(-pi/2).
                                                                  (10)
For sufficiently large regular u, d-D>=d/2 and
    J_h+(1/2)log(2W/eta)<=3 T d^(1-beta).
By (7) with a=T, this forces exp(pi/2+pi^2 b_eta/(2T))>=d^beta/6, or
    b_eta >= (2T/pi^2)[beta log d-log 6-pi/2].                (11)
Combining with (8) yields an explicit signed spectral lower bound, outside finite total log-radius measure.

For example take alpha=1/4, beta=1/8, eta=1/2, and M=floor sqrt(d). Since |C_k|<=1 and k_T(k)^2<=16/(T^4 k^4), the contribution from k>M to (4) is at most 32/(3 T^4 M^3)=O(d^(-1/2)), by comparison with integral_M^infinity x^(-4) dx. It is o(T log d). Hence
    liminf along regular u->infinity
      [sum_(1<=k<=M)|C_k|^2 k_T(k)^2]/[T log d]
          >= beta/(4 pi^2)=1/(32 pi^2).                      (12)
In particular this is a lower bound on actual low-lag coefficient autocorrelation energy, not only on a logarithmic coefficient, a maximum term, or an entire-tail norm. It does not imply a cardinality lower bound without controlling how much weighted mass lies in crowded support clusters.

## 4. Deterministic close-pair charge for the same weighted energy

Let q be any positive integer with qT>=8. For any subset Q of S with distinct indices separated by at least q, the local squared norm of its coefficient subseries is at least (3/4) sum_(n in Q) w_n, uniformly in theta. To see this, each absolute off-diagonal kernel row sum is at most
    2 sum_(j>=1) 4/(T^2 q^2 j^2) <=16/(T^2 q^2)<=1/4.
Use |x_n x_m|<= (w_n+w_m)/2 and symmetry to bound the absolute cross sum by (1/4) times the energy. For infinite Q pass to the limit by absolute convergence on the circle, using the same row bound. This proof is independent of phases and does not require consecutive support gaps to be large.

Put e_Q=sum_(n notin Q)w_n. If e_Q<=1/4, the local norm of the Q part is at least sqrt((3/4)(1-e_Q))>=3/4. On a bad center with m_T<1/4 the full local norm is <1/2; by the reverse triangle inequality the omitted part has local norm >=1/4, so its local squared norm is >=1/16. Integrating over the bad centers and then using angular invariance and Parseval for the entire omitted series gives
    e_Q >= b_(1/4)/16.                                     (13)
If e_Q>1/4 the same bound is immediate. Thus (13) holds for EVERY q-separated subset, not merely an extracted favorable set; no pointwise global tail-energy condition is needed.

For each unordered pair of supported indices with distance strictly less than q, remove its lower-energy endpoint (break ties by lower index). The union of removed endpoints covers all such pairs, so its complement is q-separated. Its energy is at most the sum of min(w_n,w_m) over the pairs, even for countably many pairs by monotone summation. It follows that
    sum_(n<m, m-n<q) min(w_n,w_m) >= b_(1/4)/16.              (14)
With q=ceil(8/T), (11),(13),(14) give the required weighted crowding floor
    e_Q and the close-pair sum >=
       T/(8 pi^2) [beta log d-log 6-pi/2]
at every sufficiently large regular exterior radius, for every such Q. This is a deterministic necessity from finite fibers; global sparsity alone is not being substituted for a small weighted close-pair sum.

## 5. Adversarial wall even outside finite log-radius measure

The asymptotic conclusions (10)-(14) do NOT themselves contradict global zero upper density. Construct one fixed entire series with zero upper Taylor-support density and divergent reciprocal support, whose binomial clusters satisfy these necessary lower bounds (with room to spare) outside a set of finite log-radius measure, for EVERY fixed alpha,beta as in section 3. No finite-fiber claim for this example.

For integers j>=3 set N_j=2^(2^j), m_j=N_j/2^j, epsilon_j=2^(-floor(j/2)). The integer clusters [N_j,N_j+m_j] are disjoint. Set c_3=0 and
    c_(j+1)=c_j-(j+1/2)(N_(j+1)-N_j).
At n=N_j+i, 0<=i<=m_j, set a_n=exp(c_j-ij) binom(m_j,i). On the additional set S0={0,1} union over k>=2 of multiples of k in [2^k,2^(k+1)), outside clusters, put a_n=exp(-n^2), and zero elsewhere. All coefficients on this support are positive. The log coefficient ratios c_j/N_j tend to minus infinity: for every T0>0 all sufficiently late anchor decrements are at least T0 times their positive degree increments, and telescope. Since m_j/N_j tends to zero and binom<=2^m_j, the full cluster coefficient log divided by degree tends to minus infinity. The hidden coefficients have log divided by degree -n. Geometric comparison proves absolute locally uniform convergence at every finite radius. No finite jets have been substituted.

The additional set has zero upper density by counting multiples: above any fixed block k0 the count up to X is <=X/k0+O(log X), and the earlier count is fixed. Its reciprocal sum diverges since each full block contributes >=(2^k/k-1)/2^(k+1). The cluster total through X between N_j and N_(j+1) is <=2(m_j+1) for all large j (m grows more than geometrically), so its fraction is O(2^-j). The union therefore has genuine global zero upper density, not just cofinal sparsity.

Define H_k(u)=c_k+N_k u. On the wider interval
    I_j^wide=[j-1/2+epsilon_j, j+1/2-epsilon_j]
the jth anchor exceeds each earlier k by at least epsilon_j(N_j-N_k), and each later k by at least epsilon_j(N_k-N_j); telescope the successive crossings at i+1/2. The full kth cluster absolute mass is exp(H_k(u))(1+exp(u-k))^m_k. For k<j the correction to its anchor log is <=(j-k+2)m_k<= (j+2)m_(j-1)=o(epsilon_j N_j). For k>j the correction is <=m_k log 2=o(epsilon_j N_k), uniformly since m_k/N_k<=2^(-j-1). In both cases N_j-N_k or N_k-N_j is at least half the larger anchor for all large j. Therefore relative to exp(H_j), each earlier cluster mass is <=exp(-epsilon_j N_j/4) and each later mass <=exp(-epsilon_j N_k/4), for sufficiently large j. The same estimates after multiplication by 1+2N_k (the largest cluster degree plus one) remain exponentially small when summed over k!=j: earlier k are at most j many, later N_k at least double successively; use geometric domination of exp(-epsilon_j N_k/8) and absorb polynomial factors. For hidden indices, completing the square gives sum_(n>=0)(1+n) exp(-n^2+u n)<=C(1+u) exp(u^2/4) for u>=0, with absolute C: use n<=u/2+|n-u/2| and group by integer distance to u/2. On I_j^wide, H_j>=epsilon_j(N_j-N_(j-1))>=epsilon_j N_j/2 since earlier anchor heights are nonnegative at such u. Combining these bounds proves, for some absolute c>0 and all sufficiently large j uniformly on I_j^wide,
    sum_(n outside jth cluster)(1+n)|a_n|exp(nu)
        <= exp(H_j(u)) exp(-c epsilon_j N_j).                (15)
The exponent epsilon_j N_j dominates m_j, since epsilon_j 2^j -> infinity.

The actual mean index differs by o(1) uniformly from the mean of the jth cluster alone. Indeed its energy is >=exp(2H_j) from the first term, its mean is <=N_j+m_j, and (15) bounds both omitted energy and its degree-weighted energy by exp(2H_j) times an exponentially small factor. Thus d(u)~N_j uniformly. We now check regularity for ALL fixed power scales, not just a crude support-width bound. Write t=exp(u-j), and p_i proportional to binom(m_j,i)^2 t^(2i). Let B_i=t^2(m_j-i)^2 and D_i=i^2. The exact adjacent ratio gives p_i B_i=p_(i+1) D_(i+1), with endpoint rates B_m=D_0=0. Hence E[B-D]=0 and Cov(i,B_i-D_i)=-E[D_i]. For i<k,
    (B_i-D_i)-(B_k-D_k)
       = (k-i)[t^2(2m_j-i-k)+(i+k)]
       >= 2 min(t^2,1) m_j (k-i).
The independent-copy identity for covariance is just the finite double sum of paired differences divided by two; it gives
    2 min(t^2,1) m_j Var(i) <= E[D_i] <= m_j^2.
No assumption of statistical independence about the coefficients is used. Since t>=exp(-1/2), the derivative of the cluster mean is 2 Var(i)<=e m_j by the same differentiation as (1).

Take the narrower intervals I_j=[j-1/2+2epsilon_j,j+1/2-2epsilon_j], eventually nonempty. Their complement in the late log-radius ray has finite measure because sum epsilon_j<infinity. For any fixed alpha,beta in section 3, on I_j we have 2T<<epsilon_j; the adaptive endpoints belong to I_j^wide. Thus
    d(u+2T)-d(u-2T)<=4 e T m_j+o(1)=o(d^(1-beta))
uniformly. These are genuine regular radii.

On the angular arc theta in [3pi/4,5pi/4] and |s|<=T<=pi/12, cos(theta+s)<=-1/2. The dominant cluster there has modulus exp(H_j)|1+t exp(i(theta+s))|^m_j. Since exp(-1/2)<=t<=exp(1/2), there is an absolute rho<1 with
    |1+t exp(i phi)|/(1+t)<=rho for cos phi<=-1/2:
the squared ratio is 1-2t(1-cos phi)/(1+t)^2, uniformly bounded away from one on this compact t interval. Its energy on the full circle is at least exp(2H_j)(1+t)^(2m_j)/(m_j+1) by the finite Cauchy-Schwarz inequality for the m_j+1 positive coefficients. Equation (15) and epsilon_j N_j/m_j -> infinity ensure the entire omitted amplitude divided by exp(H_j)(1+t)^m_j is <=rho^m_j eventually. Therefore on the specified arc
    m_T(theta)<=4(m_j+1) rho^(2m_j).
It follows that for every fixed eta in (0,1), b_eta>=1/4 eventually, V_T>=(1-eta)^2/4, and A_T>=c1 m_j-1 for some absolute c1>0 (integrate -log on the arc; elsewhere log^+ m_T<=m_T has mean <=1). Since m_j/(T d)~N_j^alpha/2^j -> infinity, this exceeds the necessary signed lower bound (10). The close-pair/omitted-energy lower bound (13) holds for this series as well since its proof was purely Fourier; b_(1/4)>=1/4 gives e_Q>=1/64 for every qT>=8. Also C_1 is bounded away from zero: on the dominant binomial cluster the normalized adjacent correlation satisfies sum_i sqrt(p_i p_(i+1))>=constant for large m_j. One elementary verification: the ratio of consecutive unnormalized amplitudes is t(m_j-i)/(i+1), bounded above and below by positive absolute constants when i is between m_j/4 and 3m_j/4. The p_i mass in that interval tends to one uniformly on the t interval, by geometric ratio decay outside a slightly narrower interior interval (e.g. between m_j/3 and 2m_j/3, since exp(1/2)<2 and exp(-1/2)>1/2). More explicitly, each ratio above 2m_j/3 is <=exp(1/2)/2<1 and each below m_j/3 is >=2 exp(-1/2)>1, up to rounding; the tails past 3m_j/4 and below m_j/4 are exponentially small relative to an interior term. All coefficients are positive and omitted energy negligible, so the full C_1 has a fixed positive lower bound. Thus (12) is also compatible with this example.

This adversary meets the ASYMPTOTIC necessary entropy, variance, low-lag and close-pair conditions on all sufficiently large radii outside finite total log-radius measure, for every fixed pair alpha,beta. It is NOT asserted to satisfy the full two-circle inequalities (6),(7) at arbitrary parameters or to have finite fibers. It shows that the new necessary asymptotics, even together with global Fabry sparsity and genuine infinite tails, do not suffice for the apex. The local cluster width m_j is sublinear but much larger than T d at every fixed power scale.

Genuine zero-free controls: exp(z^m) for integer m>=1 has a separated lattice support but q=ceil(8/T) eventually exceeds its fixed separation as d->infinity; it is not Fabry. For arbitrary blank windows use exp(-sum_(k=1)^L z^(dk)/k): the formal log series shows its exact Taylor jet 1-z^d with next supported exponent (L+1)d and coefficient 1/(L+1); the function is truly entire and zero-free. This prevents treating a finite locked window as global separation of weighted energy. Concentrated zero-free control exp(-sum_(k=1)^L z^k/k) converges uniformly on each |z|<=r<1 to 1-z by the log series, so arbitrarily small local angular energy near the boundary of a near-cancelling pair is compatible with zero-freeness and entireness in the varying-family setting. None is a Fabry counterexample.

## 6. Certification and residual

Exact finite checks use integer arithmetic for weighted mean/variance, tilted binomial detailed balance/covariance, finite autocorrelation identities, row bounds via rational majorants, bad-arc energy scalar implications, and the anchor/cluster construction on finite fixtures. They test finite algebra only. Lean candidates isolate scalar budget implications and the omitted-energy floor; they do not formalize Harnack, the analytic regular-radius lemma, or the entire-series adversary. Local lean/lake absent; dedicated warning-as-error and named transitive axiom audit at exact head required.

Residual decisive target: use the full finite-fiber harmonic/logarithmic derivative constraints on the SAME F to force substantial signed transport on scales larger than a sparse binomial cluster's width, or derive a density rebound from their simultaneous all-parameter constraints. The fixed-power regular-radius conditions (10)-(14) have a rigorous globally sparse adversary; neither cofinal nor almost-every-radius use of those asymptotics settles the problem. A scale depending on actual weighted support/crowding (with a justified summable exceptional set or an alternative global argument) remains open. Do not claim that the necessary conditions alone contradict Fabry density. No external literature, GRH assumption, registry action, submission, merge, or solved-status change.
