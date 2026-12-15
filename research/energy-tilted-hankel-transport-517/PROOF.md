# Energy-tilted Hankel transport on the actual entire series

**WRITTEN supporting theorem and same-function obstruction. Not a resolution of unrestricted Erdős 517.**

## Scope and backwards ledger

Read canonical Svyable/formal-conjectures AGENTS.md on main, blob 0e9ed03d43828254182649b4f99e02c3832305dd, including the gap-hunt and submission gates; exact FormalConjectures/ErdosProblems/517.lean on main, blob 41f277cb76d31a525d257cbb79e27149207ec11a. Apex: strictly increasing natural n_k with n_k/k tending to infinity, nonzero a_k and HasSum (a_k z^(n_k)) (f z) for every z imply every complex fiber infinite. The existing written reduction subtracts a finite-fiber value and factors F=P exp G. The target remains exclusion of a nonpolynomial such F with zero upper Taylor-support density. Neither this factorization nor the apex is newly kernel-certified.

Scanned own PRs #1–98; rechecked latest inventory through #98 before claiming this isolated branch. #98 exact head 40a54313b8cb19291ce167749782f86764b186e8 dedicated run 49228964231 and ordinary run 49228964113 succeeded. Read its proof (especially actual cyclic energy and thin-residue jet locking). #38 and #41 give finite-prefix quadratic sampling; #42–43 give polynomial log sampling; #63 transports selected residue tails; #87 uses the energy-mean degree. #98 constructs locally sparse regular central-index controls with generic cyclic energy; it does not establish an entire-series uniform transport theorem for arbitrary Fabry support and all radial multipliers. #6 concerns logarithmic-derivative Hankel tail rates, not the positive radial quotient Gram below.

Ranked gaps: (1) global upper-density contradiction or actual sparse counterexample; (2) couple the unweighted logarithmic/Hankel defect to the actual support across all scales, defeating concentrated and near-monomial energy; (3) exact positive simultaneous transport for the full entire series at actual regular energy radii, with a support-sensitive count of defects and a falsifier of automatic positive extraction. This iteration proves (3). No external claims as premises, no literature lookup, no GRH premise. Transfer only the orthogonality, deterministic incidence and marginal completion method, not the status of any conjecture.

## 1. Full-series simultaneous cyclic transport

Let F(z)=sum a_n z^n be any nonzero entire function, S={n:a_n!=0}, A(N)=#(S intersect [0,N]). Write r=exp t>0, b_n=a_n r^n, E(t)=sum |b_n|^2>0. For an integer d>=1 set
    delta_d = sup_{N>=d-1} A(N)/(N+1).
Assume E(t+1/d)<=B E(t), B>=1. In particular under global Fabry sparsity delta_d tends to zero. No finite-zero hypothesis in this section.

Define the full multiplier class M_d={f:N->C : |f(n)|<=exp(n/(2d))}. For f in M_d let
    X_f(theta)=sum b_n f(n) exp(i n theta).
All these series converge absolutely, uniformly in theta and f, by entire convergence at r exp(1/(2d)). The continuous normalized Gram is
    H(f,g) = sum |b_n|^2 f(n) conj(g(n))/E(t).
The discrete Gram at any grid origin theta for integer q in [d,2d] is
    H_q(theta;f,g)=sum_{ell=0}^{q-1} X_f(theta+2pi ell/q)
                      conj(X_g(theta+2pi ell/q))/(q E(t)).
Exact finite geometric summation is 1 for q|(n-m) and zero otherwise. Absolute convergence passes this identity to both full series, so the error is bounded by
    J_q/E(t),  J_q=sum_{n!=m, q|(n-m)}
                  |b_n b_m| exp((n+m)/(2d)).
The bound is independent of the two multipliers and grid origin, including choices made after q.

Partition n into I_j=[jd,(j+1)d-1], j>=0. Put
    L_j=sum_{n in I_j}|b_n| exp(n/(2d)),
    U_j^2=sum_{n in I_j}|b_n|^2 exp(2n/d).
There are <=delta_d (j+1)d supported indices in I_j. Cauchy-Schwarz gives
    L_j <= sqrt(delta_d d(j+1)) exp(-j/2) U_j.
For n!=m in I_j,I_k, the number of q in [d,2d] dividing n-m is at most j+k+1, because each such q has a distinct positive quotient |n-m|/q <= j+k+1. This is <=(j+1)(k+1), by jk>=0. No independence or collision-free assumption. Therefore by nonnegative summation and a second Cauchy-Schwarz,
    sum_q J_q <= (sum_j (j+1)L_j)^2
       <= delta_d d (sum_j U_j^2) sum_j (j+1)^3 exp(-j)
       <= 52 delta_d d B E(t).
For the last constant use exp(-1)<1/2 and sum_{j>=0}(j+1)^3 x^j=(1+4x+x^2)/(1-x)^4, by differentiating the geometric series three times. This equals 52 at x=1/2. Similarly the full multiplier supremum satisfies
    sup_{f,theta}|X_f(theta)|^2 <= (sum L_j)^2 <=4 delta_d d B E(t)
using sum (j+1)2^(-j)=4. All infinite sums are justified by the displayed summable majorants, not an unknown finite truncation horizon.

Thus
    (1/(d+1)) sum_{q=d}^{2d} sup_{theta,f,g}|H_q-H|
       <=52 B delta_d.                                      (1)
For every epsilon>0, at most 52 B delta_d (d+1)/epsilon moduli have J_q/E(t)>epsilon. At every other modulus the same Gram bound epsilon holds simultaneously for ALL multipliers in M_d, ALL origins, all orders of the normalized jets below and ALL inward radii. This extends finite-prefix quadratic sampling to actual entire cross-Grams; does not rely on k=o(sqrt d), k log^2 d=o(d), or a truncation at d log d. The conclusion is an entrywise uniform bound with a prescribed multiplier envelope, not an operator-norm bound over arbitrary polynomials in the derivatives without normalization.

## 2. Regular energy radii on one whole function

For nonpolynomial F let
    mu(t)=sum n |b_n|^2/E(t)=(log E)'(t)/2.
Termwise derivatives are valid by entire convergence at larger radii. Differentiating gives mu'=2 Var_t(n)>=0. For every fixed N choose an occupied degree m>N: the energy fraction on n<=N is O(exp(-2(m-N)t)), so mu(t)->infinity. Set d(t)=ceil(mu(t)) when mu>=1. If mu(t+1/d)<=2d, then integration of the derivative gives E(t+1/d)/E(t)<=exp(4).

The set of failures at sufficiently large t has finite length in log radius. For mu(t) in [2^j,2^(j+1)), a failure implies the crossing of level 2^(j+1) occurs between t and t+2^(-j), because 2d>=2^(j+1). Thus every failed t in this level lies in an interval of length <=2^(-j) just before the first crossing of that level. The union has finite measure by geometric summation. This argument needs no independence across levels, and applies to the actual energy mean, not the maximum-term index. In particular (1) holds with B=e^4 outside finite log-radius measure, at all sufficiently large t. Under Fabry sparsity, choose epsilon=sqrt(delta_d), for example, to obtain a common good-modulus fraction tending to one and simultaneous errors tending to zero.

## 3. Positive radial quotient Hankel kernel

Now specialize to F=P exp G and r larger than every root modulus of P. All denominators below are nonzero on the tagged circle. Write p_n=|b_n|^2/E(t). For h>=0 and integer j>=0 define
    Y_{h,j}(theta)= [(D/d)^j F](r exp(-h+i theta))
                    /[2^j j! F(r exp(i theta))],  D=z d/dz.
The numerator corresponds exactly to multiplier f_{h,j}(n)=exp(-hn)(n/d)^j/(2^j j!), with 0^0=1 for j=0. The exponential series shows |f_{h,j}(n)|<=exp(n/(2d)). It follows that (1) works for all h,j simultaneously, even orders and radii depending on q. In the finite-fiber case these ratios are P factors times exponentials of log increments and logarithmic jet polynomials: differentiation of F=P exp G gives D F/F=D P/P+D G and iterating D(F U)=F(D U+(D F/F)U). This recursion is used away from polynomial zeros; the numerator definition itself is entire and valid at inward zeros too.

At a good grid define the actual probability weights
    w_ell=|F(r exp(i(theta+2pi ell/q)))|^2 / sum_l |F(r exp(i(theta+2pi l/q)))|^2.
The continuous version is |F|^2 dtheta/(2pi E(t)). Cancellation of the common denominator and exact Parseval give the continuous Gram
    E_w [Y_{h,j} conj(Y_{k,l})]
      = sum_n p_n exp(-(h+k)n) (n/d)^(j+l)/(2^(j+l) j! l!). (2)
This is a positive Laplace/Hankel kernel of the actual Taylor-energy distribution. In particular the j=l=0 kernel depends only on h+k, and mixed jets are derivatives of it with their explicit normalization. On every good grid, for 0<epsilon<1, the same right side differs from the discrete tilted Gram by at most
    epsilon(1+B)/(1-epsilon).                               (3)
Indeed the numerator divided by q E(t) has error <=epsilon by (1); the normalizing grid energy divided by E(t) differs from 1 by <=epsilon. The continuous Gram magnitude is <=B by the multiplier envelope and the energy bound (or Cauchy-Schwarz). Subtract before dividing to obtain (3). The sum of the weights is exactly one, and each w_ell<=4B delta_d/(1-epsilon) by the pointwise supremum. In particular the inverse participation count 1/sum w_ell^2 tends to infinity on good grids under Fabry sparsity.

Formula (2) is not the Hankel tail-rate criterion of #6. It is a new positive energy-tilted bridge from simultaneous actual radial logarithmic ratios to a normalized moment kernel. It does not control the unweighted log jet or phase where |F| is very small.

## 4. Positive support-sensitive count without a fourth-moment hypothesis

Fix h>=0, define f0=F on the tagged circle and f1=F on the h-inward circle at the same angle, and
    ell=sum p_n exp(-hn), beta=sum p_n exp(-2hn),
    V=beta-ell^2=(1/2) sum_{n,m} p_n p_m (exp(-hn)-exp(-hm))^2.
The identity follows by expanding the square; V>=0, 0<=ell,beta<=1. If the energy distribution gives masses at least u,v to n<=a d and n>=b d, a<b, at h=1/d, then V>=u v (exp(-a)-exp(-b))^2 by retaining the two ordered cross rectangles. This condition is on actual energy, not unweighted count of support.

Use the combined measure proportional to |f0|^2+|f1|^2, and bounded relative shape defect
    Q(theta)=|f1-ell f0|^2/(|f0|^2+|f1|^2).
By Cauchy-Schwarz Q<=1+ell^2<=2. Its exact continuous mean in the combined measure is V/(1+beta), by Parseval. On a good grid its combined weighted mean is >=(V-epsilon)/(1+beta+2epsilon), because the numerator multiplier exp(-hn)-ell has magnitude <=1 and (1) applies directly to its squared norm. The combined denominator is also sampled with individual error <=epsilon for each term. Thus when V>=v0>0 and epsilon<=min(v0/4,1/4), the mean is at least v0/4. The combined probability of Q>=v0/8 is at least v0/16: the complement contributes at most v0/8 and the selected set at most twice its probability. Every combined atom is <=16 B delta_d, since the denominator divided by q E(t) is >=1+beta-2epsilon>=1/2 and each numerator summand is bounded by 4 B delta_d d E(t). Consequently at EVERY good modulus and EVERY origin at least
    v0/(256 B delta_d)                                     (4)
distinct grid positions exhibit Q>=v0/8. This is an actual count, not a variance-only inference; the normalization by both amplitudes eliminates the fourth-moment requirement for this *relative complex shape* defect. The defect may be entirely modulus-driven and is not the unweighted clipped log-phase defect of #96. No claim that V is positive uniformly under the hypotheses alone.

## 5. Same-function obstruction to automatic spectral spread, with arbitrary finite sparse horizons

For every sequence of finite nondecreasing integer maps Phi_j>=id there exists one zero-free entire F=exp G, F(0)=F'(0)=1, with cofinal actual energy-mean regular circles r_j, d_j=ceil(mu(log r_j)), such that:
* the Taylor support satisfies A(x)/(x+1)<=2/j for every integer ceil(d_j/j)<=x<=Phi_j(d_j);
* there are arbitrarily long exact blank Taylor windows, with end/start ratios tending to infinity;
* for every fixed s>=0, ell at h=s/d_j tends to exp(-s), beta to exp(-2s), and V tends to zero;
* E(t_j+1/d_j)/E(t_j)<=e^4 for all late j;
* lower support density zero, upper support density one (dense recovery deliberately imposed AFTER each finite horizon).

This is a rigorous obstruction to extracting positive spectral spread from energy regularity, finite fibers, and arbitrarily extensive local sparsity. It is not a Fabry counterexample. It is not just a varying family exp(z^p).

Construction. Start polynomial G_0=z, first Taylor lock 1 and compact radius Q_0=1. At stage j let g be the previous polynomial and choose R>2 Q_prev, R>j. Choose L larger than previous lock, an occupied degree of exp g, so large that its Taylor section T_L/exp g is uniformly as close to 1 as desired on |z|<=4R. Such L are unbounded since exp g is nonconstant zero-free and hence not polynomial (the fixed first derivative is 1). Uniform convergence of its Taylor series and positive minimum of exp g on the compact disk suffice. The analytic correction H=log(T_L/exp g), using log(1+w), is uniformly arbitrarily small there and vanishes to order >=L+1. Let eps_j=2^(-j-10), choose its sup <=eps_j/8. For any K>=L the Taylor truncation H_K has norm <=eps_j/4 on |z|<=2R by the Cauchy coefficient bound and the geometric sum. It vanishes through L; exp(g+H_K) agrees with T_L through K by the exponential series. This is independent of K.

Choose integer p sufficiently large after R,L,g are fixed, with p>(j+2)(L+1), p>=2, and (L+1)/p<=1/j. Put A=p (the amplitude here, not the support-count function) and C(z)=p (z/R)^p. Require ||C||_{Q_prev}<=eps_j/4, which is possible as Q_prev/R<1/2. Also require ||g||_{2R}=o(p^(3/4)) along the stages, e.g. <=p^(1/2)/j, and p^2/(4j)>=j(L+1). Take K>=max(p+L,ceil(2p^2),Phi_j(ceil(2p^2))) and form g*=g+H_K+C. The exponential's coefficients through K are exactly those of T_L exp C, supported in {a+p b: 0<=a<=L,b>=0}. They vanish on (L,p), and the degree L coefficient remains nonzero. The mask count is <=(L+1)(floor(x/p)+1), so A_F(x)/(x+1)<=(L+1)/p+(L+1)/(x+1) through K.

To preserve a non-Fabry control, choose J=(j+2)K and add a polynomial supported in [K+1,J] with sup <=eps_j/4 on |z|<=2R and with every exponential coefficient in this interval nonzero. Choose its coefficients successively: the nth exponential coefficient depends affinely with slope 1 on the nth logarithm coefficient, so arbitrarily small choices avoiding a single forbidden value exist, and the sum of their disk norms can be made <=eps_j/4. This does not affect earlier locked coefficients. Set G_j to the resulting polynomial, Q_j=2R and new lock J. Its increment on Q_prev is <=eps_j. Compact convergence gives entire G (Cauchy's formula gives convergence of derivatives on smaller disks). The tail of later increments on Q_j is at most sum_{l>j} eps_l, so the final G differs from g+C on |z|<=2R by O(eps_j); and all locked Taylor coefficients of exp G persist exactly by Cauchy's formula. The first jet is unchanged throughout.

Verify the actual energy normalization of the final function, rather than assume it. For |pu|<=1 and r=R exp(u), let x=p exp(pu). The preceding bound gives
    log E(log R+u)= log I(x)+O(||g||_{2R}+1),
    I(x)=(1/(2pi)) integral_{-pi}^{pi} exp(2x cos phi) dphi,
since p is an integer and angular wrapping preserves normalized measure. I(x)<=exp(2x). For x>=1 integrate |phi|<=1/sqrt x, where cos phi>=1-phi^2/2, to obtain I(x)>=exp(2x-1)/(pi sqrt x). Therefore uniformly on the window
    log E(log R+u)=2p exp(pu)+O(||g||_{2R}+log p+1).         (5)
The error is o(p^(3/4)) by construction. Convexity of log E follows from the variance identity in section 2. Apply the left and right secant slope bounds at any |u|<=C/p^2 for fixed C, using secants of length p^(-5/4) (so p times that length tends to zero). The model slopes divided by 2p^2 tend to 1 uniformly, and the error divided by p^2 times the secant length is o(1). Hence mu(log R+u)/p^2->1 uniformly there. In particular d=ceil(mu(log R))~p^2, d<=2p^2 for late stages, and integrating this uniform derivative estimate gives E(log R+1/d)/E(log R)->e^2, so the stated e^4 bound holds. For h=s/d,
    ell=E(log R-h/2)/E(log R)->exp(-s),
    beta=E(log R-h)/E(log R)->exp(-2s).
These exact identities follow from the Taylor energy series; the limits follow by integrating the same derivative estimate for each fixed s. No interchange with an unbounded family of s is asserted.

Finally d>=p^2/2 for late stages, so for x>=ceil(d/j), the second mask term <=1/j and K covers Phi_j(d). At each dense endpoint J, the occupied fraction >=(J-K)/(J+1)->1. At p-1 the occupied fraction <=(L+1)/p->0. Thus both density conclusions and the blank windows are for the SAME final entire function. This test deliberately pays dense recovery; it does not falsify extraction under the global upper-density premise.

## 6. Residual and checks

The new transport removes the finite truncation and exceptional-modulus quantifier problems for the entire energy-tilted quotient kernel. Its direct count (4) is conditional on actual spectral spread; section 5 proves this condition cannot be inferred merely at regular energy cutoffs from finite fibers and arbitrarily long local sparse horizons. The remaining decisive gap is a global charge linking the same function's energy-concentrated intervals (V small at all mesoscopic h) and its mandatory unweighted log/reciprocal-root defects, including recovery outside those finite horizons. In particular it is invalid to discard energy-small angular regions or to infer the #6 logarithmic Hankel tail-rate assertion from (2). The proof uses neither an independence assumption nor a uniform first-return estimate.

Exact finite replay covers the divisor-block envelope, complex cross-Gram expansion via residue sums, scalar normalization and positive variance/defect inequalities, and thin-residue locked exponential jets. These are finite regressions only. Four finite Lean candidates are gated by pinned exact-head warning-as-error and named transitive axiom audit. Local lean and lake not installed (command -v returned no path); full analysis and construction written only. No external literature, GRH premise, submission, merge, priority or solved-status claim.
