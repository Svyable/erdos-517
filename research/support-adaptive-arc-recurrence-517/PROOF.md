# Support-adaptive local arc recurrence and radial occupation

2026-12-13. **WRITTEN supporting theorem and obstruction. Unrestricted Erdős 517 remains open.**

## Scan, exact spec, backward gap ledger

Read canonical Svyable/formal-conjectures AGENTS.md on main (blob 0e9ed03d43828254182649b4f99e02c3832305dd) and exact FormalConjectures/ErdosProblems/517.lean on main (blob 41f277cb76d31a525d257cbb79e27149207ec11a). Own PR inventory through #87; read full #87 proof at 77ec8cd8b7a2d07e437d8932c5c0d6044c0342a6 and relevant #38/#41-43/#51/#53/#55/#61/#65-74/#84-86 summaries. #87 dedicated run 49168027750 and ordinary run 49168027673 succeeded at that immutable head; their scope is finite Lean lemmas only.

Apex: for strictly increasing natural n_k with n_k/k -> infinity, every a_k != 0, and HasSum (a_k z^(n_k)) (f z) for every complex z, every complex fiber is infinite. Existing written reduction: subtract a hypothetical finite-fiber value, remove the initial power of z, factor remaining finite zeros into P and integrate the logarithmic derivative of the zero-free quotient. Exclude every nonpolynomial F=P exp G with F(0)!=0, P nonzero polynomial, G entire and zero upper Taylor-support density. Conversely such an F supplies a counterexample at zero. No new kernel certification of that reduction.

Ranked gaps: (1) global positive upper density of actual Taylor support of this same F; (2) force actual support cost for the signed local angular entropy from #87 on a scale depending on sparsity rather than fixed powers; (3) derive a local energy lower bound that depends on the number of supported terms instead of the degree span, with a true entire-tail perturbation. Attack (3), then derive a necessary adaptive radial movement inequality. Previous #87 lower entropy estimates at every fixed power scale admitted a sparse binomial-cluster adversary. The new upper entropy estimate works on the actual comparable-degree support and rules out that particular slow radial occupation. No external literature, external claims, GRH premises or priority claim.

## 1. Exact finite exponential recurrence, including repeated phases

Let p(theta)=sum_(n in B) x_n exp(i n theta), where B is a finite set of k>=1 distinct integer exponents. Put E_p=sum |x_n|^2, and define m_T(p,theta)=integral_(−T)^T K_T(v)|p(theta+v)|^2 dv with K_T(v)=(1−|v|/T)/T, 0<T<=1.

For ANY real h and starting angle v, the sequence s_j=p(v+jh), j>=0, is a sum of k geometric sequences with unit bases lambda_n=exp(i n h). The bases may coincide; no inverse determinant is used. Form D(t)=product_n(1-lambda_n t)=sum_(i=0)^k d_i t^i. Its coefficients obey |d_i|<=binom(k,i) by elementary symmetric expansion. As formal series,
    D(t) sum_(j>=0) s_j t^j = N(t), deg N<k,
    N_r=sum_(i=0)^r d_i s_(r-i) for 0<=r<k.
The inverse D(t)^(-1) has coefficients b_l given by the complete homogeneous sum over all k-tuples of nonnegative integers of total l. Thus |b_l|<=binom(l+k-1,k-1) by stars-and-bars. For any L>=k,
    s_L=sum_(i=0)^(k-1) c_i s_i,
    c_i=sum_(r=i)^(k-1) d_(r-i) b_(L-r).
Every |c_i|<=2^k binom(L+k-1,k-1), so
    sum |c_i| <= R(k,L):=k 2^k binom(L+k-1,k-1).             (1)
The coefficients depend on h, not on the initial angle v. The calculation is valid at aliased phases and with arbitrary complex input.

Choose L=ceil(4 pi k/T) and put R=R(k,L). For any t in [-pi,pi], use h=t/L. For v in [-T/4,T/4], all first k samples at angles theta+v+ih are within T/2 of theta. Their v-integrated squared moduli are each at most 2T m_T(p,theta), since K_T>=1/(2T) there. Weighted Cauchy-Schwarz gives
    integral_(−T/4)^(T/4) |p(theta+v+t)|^2 dv
          <= 2T R^2 m_T(p,theta).
Average t uniformly on [-pi,pi]. By exact Fourier orthogonality the left side is (T/2)E_p. Consequently, uniformly in theta and in the degree span,
    m_T(p,theta) >= E_p/(4 R^2).                              (2)
For k>=2, L+k-1<14k/T. The binomial bound binom(m,l)<=(em/l)^l follows by bounding a single coefficient in (1+l/m)^m<=e^l; thus binom(L+k-1,k-1)<=(84/T)^(k-1). Using k<=2^k gives R<=(512/T)^k; for k=1 R=2 also satisfies this. Hence log R<=k log(512/T). This is a local energy lower bound with an actual support-count cost, not a degree-span or a separation cost. In particular it applies to binomial packets, widely spaced terms, and arbitrary phases.

## 2. True entire-tail perturbation

Normalize the full circle coefficients x_n=a_n exp(nu)/sqrt(E(u)), E(u)=sum |a_n|^2 exp(2nu). Then sum |x_n|^2=1. For any finite nonempty actual subset B let e=sum_(n notin B)|x_n|^2; p is its subseries and q the rest. The series converges absolutely at every fixed circle, so Fourier orthogonality gives the exact entire-tail energy e. Since K_T<=1/T,
    m_T(q,theta) <= (2 pi/T)e.
If e<=T/(64 pi R^2), then e<=1/2, the prefix local norm is at least 1/(2 sqrt(2) R) by (2), and the tail local norm is at most 1/(4 sqrt(2) R). Reverse triangle in the weighted L2 norm therefore gives, for every theta,
    m_T(F_normalized,theta)>=1/(32 R^2),
    A_T:=-mean_theta log m_T <= log 32+2 log R.                (3)
There is no assumption that the tail is zero or that a finite jet controls the full entire function. The error threshold is exponential in actual term count.

## 3. Finite-fiber entropy bridge on a support-adaptive scale

Write L(u)=(1/2)log E(u), d=L'(u) and D=deg P. By termwise differentiation (use absolute convergence at a larger radius to absorb powers of n), d is strictly increasing for a nonpolynomial F and d'=2 weighted degree variance. It tends to infinity since every fixed prefix is eventually outweighed by a fixed higher nonzero coefficient.

We recall and rederive the needed #87 inequality. For 0<T<=1, h=2T, define J=L(u+h)+L(u-h)-2L(u) and W=sum_(n in support) exp(-2T|n-d|). For H(w)=F(exp(u+w)) exp(-dw)/sqrt(E(u)), on |Re w|<=T the triangle inequality and Cauchy-Schwarz give a bound U with
    log U<=J+(1/2)log(2W), W<=2/(1-exp(-2T)).
Indeed use U=sum |x_n| exp(T|n-d|), Cauchy-Schwarz with the decaying factor exp(-T|n-d|), and bound the remaining squared sum by the two shifted full energies. The two centered radial increments are nonnegative and have sum J. Also J<=2T[d(u+2T)-d(u-2T)] by integrating the monotone mean index.

Assume the annulus exp(u-T)<=|z|<=exp(u+T) lies beyond all zeros of P. V=log U-log|H| is nonnegative harmonic on the strip. Its angular mean has slope d-D in the real direction: expand G and log(1-alpha/z) for each root alpha of P and integrate Fourier modes. Thus mean V(i theta)>=T(d-D). Each theta has a point within distance T at which |H|^2>=m_T(theta), by the nonnegative averaging kernel. The central-line strip Harnack ratio for distance T is <=exp(pi/2), from the disk map tan(pi w/(4T)) and the disk Poisson kernel bound (1+|z|)/(1-|z|); the latter follows by summing the geometric Fourier series and taking radii to one. It follows after averaging that
    A_T >= 2 exp(-pi/2) T(d-D)-2J-log(2W).                   (4)
No independence hypothesis or fixed-power regular radius is needed.

Now let B be the actual supported exponents in [d/2,2d], K=|B|, and Delta=d(u+2T)-d(u-2T). Suppose
    d>=4D, d>0, 0<T<=1,
    Td>=64 log(256 pi/T),
    K log(512/T)<=Td/64.                                     (5)
Then necessarily
    Delta>d/64.                                              (6)

Proof by contradiction: if Delta<=d/64, monotonicity gives d_-=d(u-2T)>=63d/64 and d_+=d(u+2T)<=65d/64. Exponential tilting of the genuine coefficient energy bounds the two omitted tails:
    e_low<=exp(4T(d/2-d_-))<=exp(-31 Td/16),
    e_high<=exp(4T(d_+-2d))<=exp(-63 Td/16).
For the low tail use E(u-2T)/E(u) times exp(4T*d/2) and L(u-2T)-L(u)<=-2T d_-. For the upper tail use E(u+2T)/E(u) times exp(-4T*2d) and L(u+2T)-L(u)<=2T d_+. Thus e<=2 exp(-31 Td/16)<1/2; in particular B is nonempty. With (1),(5), 2 log R<=Td/32 and log(128 pi/T)<=Td/64; therefore e<=T/(64 pi R^2). Equation (3) gives A_T<=log 32+Td/32<=3Td/64.

On the other hand exp(-pi/2)>1/6, d-D>=3d/4, J<=2T Delta<=Td/32, and 2W<=8/T because 1-exp(-2T)>=2T/(1+2T)>=T/2. Equation (4) yields A_T>=Td/4-Td/16-log(8/T)>=11Td/64, contradiction. This proves (6) at each actual admissible radius, not merely almost everywhere. The lower tail is excluded along with the high tail, so K counts only comparable degrees, not all prefix support. All constants are conservative.

## 4. Consequences for global zero upper density

Under genuine global Fabry sparsity, K(d)=|S intersect [d/2,2d]|=o(d). For all sufficiently large d define the adaptive scale
    T(d)=128 (K(d)+1)/d * log(512 d/(K(d)+1)).
This tends to zero. Put v=(K+1)/d, eventually in (0,1). The function v log(512/v) is increasing there; since v>=1/d, Td>=128 log(512d). Also T>=v, so K log(512/T)<=K log(512/v)<=Td/128. Since T>=1/d, log(256 pi/T)<=log(256 pi d)<=2 log(512d). Conditions (5) follow, and all sufficiently large annuli are exterior because T<=1. Hence at EVERY sufficiently large u, any hypothetical finite-fiber sparse F must change its actual energy-mean degree by more than d(u)/64 inside a logarithmic radial window of half-width 2T(d(u)). This improves fixed-power necessary crowding conditions by adding a support-count-adaptive scale. It does not imply a positive density bound: arbitrarily rapid degree growth can pay the movement requirement.

For an explicit occupation interpretation take N=2^j and K_j=|S intersect [N/2,4N]|, v_j=(K_j+1)/N, T_j=128 v_j log(512/v_j). For large j and d in [N,2N], T(d)<=T_j by monotonicity. Divide the degree interval into 128 equal subintervals of width N/128. If the corresponding crossing-time interval had length >4T_j, choose a center with both radial endpoints within that interval. Delta<=N/128<=d/128 contradicts (6). Therefore the logarithmic radial time spent with d in [N,2N] is <=512 T_j. Summing times (d continuous, strictly increasing, unbounded) gives the necessary divergence
    sum_j v_j log(512/v_j)=infinity.                          (7)
This is an occupation estimate, not an improvement of the existing Fejer theorem: convergence here is a stronger restriction than summability of the reciprocal support. Do not infer it from a density limit alone.

For the precise #87 binomial-cluster adversary with N_j=2^(2^j), m_j=N_j/2^j, the comparable support count on its interior plateau is O(m_j+N_j/log N_j)=O(N_j/2^j). The full proof there gives d~N_j, d(u+2T)-d(u-2T)<=4e T m_j+o(1) whenever the endpoints stay in the wider interval; at the new scale T=O(j/2^j), this is o(d). Its excluded margins have size 2^(-floor(j/2)), larger than the new T. Thus the same explicit entire adversary cannot satisfy the new finite-fiber movement condition, even though it met all of #87's fixed-power asymptotic conditions. This eliminates that precise obstruction, not all sparse clustered functions.

## 5. Adversarial tests and remaining wall

Uniform arc cost cannot discard the factor log(1/T) in (2) at fixed k>=2. Let p(z)=(1-z)^(k-1), take r=1-T/4 and center theta=0. For |theta|<=T, |1-r exp(i theta)|<=5T/4. Its energy is at least one. This is also a genuine zero-free control: F_M(z)=exp(-(k-1) sum_(l=1)^M z^l/l) converges uniformly to p on each fixed disk |z|<=r<1, directly by the logarithm series. For each fixed T,k choose M as large as needed so the error on that disk is <=T^(k-1); its energy is >=1 from its constant coefficient. Thus the normalized local energy is <=[((5/4)^(k-1)+1)^2] T^(2k-2). Taking M arbitrarily large preserves the exact polynomial Taylor jet through M, so the intervening blank window is arbitrarily long. This varying zero-free family shows why the finite-window upper entropy estimate requires control of the true tail; it is not a fixed Fabry counterexample.

The scalar movement condition (6) on its support-adaptive scale also admits globally sparse entire functions. Use S={0,1} plus multiples of j in [2^j,2^(j+1)) for j>=2, with a_n=exp(-n log log n) for n in S,n>=4, a_0=a_1=1, and all other coefficients zero. The support has zero upper density and divergent reciprocal sum (count each dyadic block: 2^j/j+O(1) terms). The series is entire by the root test. To verify the growth property, put phi(x)=x log log x, x>=4. For sufficiently large u the unique continuous N solves phi'(N)=u, since phi''(x)=(log x-1)/(x log^2 x)>0 there. The continuous maximum of u x-phi(x) is N/log N. A supported n0 within O(log N) of N exists by the dyadic multiple construction; its loss from the continuous maximum is O(log N/N), by twice integrating phi'' on [N/2,2N].

For any fixed 0<eta<1/2, the loss at (1±eta)N is >=c_eta N/log N, by integrating phi''>=c/(N log N) between these endpoints and N. Monotonicity of the objective on either side bounds all indices n between 4 and 2N outside [(1-eta)N,(1+eta)N] by that loss. For n>=2N the derivative is <=-c/log N (integrate phi'' between N and 2N); hence their loss grows at least linearly with n-2N on top of the loss at 2N. Geometric summation, also weighted by n, makes both the omitted energy and first moment divided by |a_n0|^2 exp(2n0u) tend to zero (the polynomial/logarithmic prefactors are dominated by exp(-c_eta N/log N)). The finitely many terms n<4 are negligible because N/log N >> u. Thus d(u)/N(u)->1 by arbitrary eta. Counts in [d/2,2d] are bounded above and below by positive constants times d/log d: the interval intersects only a bounded number of adjacent dyadic blocks, and one of its subintervals inside [d,2d] has length >=d/2; each such block has spacing j comparable to log d. Hence T(d) is of order log log d/log d. But phi'(2N)-phi'(N)<=log 2/log N, by integration of phi''<=1/(x log x). Consequently at u+2T(d(u)), N is at least 2N(u) for all sufficiently large u, and d(u+2T)/d(u)>=2-o(1). This entire sparse series satisfies (6) for all sufficiently large u. It is NOT asserted to have finite fibers; it shows the adaptive movement restriction alone does not contradict Fabry sparsity. Unlike the preceding zero-free finite-jet test, this is one fixed globally sparse entire series.

## 6. Certification and next decisive gap

Exact arithmetic checker tests the repeated-phase recurrence and coefficient envelope, the local norm budget and strict entropy contradiction as rational scalar implications, and comparable-band occupation bookkeeping. The Lean candidates isolate scalar contradiction and tail perturbation inequalities, not the analytic Fourier/strip/entire-tail arguments. Local command -v lean and lake returned no path; require dedicated exact-head warning-as-error verification and named standard-only axiom audit. Report observed status separately.

Residual: exploit the full same-F finite-fiber/logarithmic-derivative constraints on intervals where the support-adaptive scale forces rapid index movement. Need turn repeated movement into actual support cardinality, or rule out the fast-growth alternative using signed phase/coefficient transport. The high-growth entire example establishes that a purely scalar growth and sparsity argument using (6) is insufficient. The analytic theorem is a written supporting result, not a certified reduction of the apex and not an unconditional resolution. No external search, GRH premises, submission, merge or solved-status change.
