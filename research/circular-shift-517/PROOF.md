# Circular-shift pressure: eliminate outer-radius Taylor inflation

2026-12-13. WRITTEN supporting theorem and obstruction. Unrestricted Erdős 517 remains open.

## 0. Scan, exact spec and backward ledger

Read canonical Svyable/formal-conjectures AGENTS.md on main (blob 0e9ed03d43828254182649b4f99e02c3832305dd), FormalConjectures/ErdosProblems/517.lean (41f277cb76d31a525d257cbb79e27149207ec11a) and HasGaps.lean (9e417ea87f7cc04b88e7e509d35db0f19eba90fb). Own main pinned at 5cf834053745f20239324e5d5ca9f10b33d66ce3; Challenge.lean blob a8f5f31c4ca8ac8cf3e0569374ecec127e31af83, Lean v4.35.0-rc2. Recent repository PRs through #67 inspected, including #67 full proof at a25041e36512a179ff1331eeacfc78c9af55bd3b; exact-head dedicated CI 49082923007 and ordinary CI 49082922964 reported success. Scoped searches of our own PRs on Mahler, variance, angular shifts distinguish this lane from #53's clipped Jensen and #42's root-count Fourier variance. No external search, no GRH theorem assumed, no monitoring or public submission.

Exact apex: for strictly increasing natural n_k with n_k/k -> infinity, nonzero complex a_k and HasSum (a_k z^n_k) at every complex z, every complex fiber of the sum is infinite. No growth hypothesis. If a fiber is finite, subtract that value, remove any initial zero at the origin, and divide by the remaining constant term. Factor its finitely many zeros into a polynomial P with P(0)=1; the nonvanishing quotient has an entire log by integration of its entire logarithmic derivative (normalize G(0)=0). We get nonpolynomial F=P exp G with F(0)=1. Counting between consecutive supported exponents proves equivalence of Fabry gaps and zero upper Taylor-support density; finite changes and finite degree shifts preserve it. Conversely a nonpolynomial such F with zero upper density is a counterexample at zero. This is the written reduction in the existing campaign, not a newly kernel-certified implication.

Ranked gaps: (1) show positive upper Taylor-support density for every nonpolynomial F=P exp G; (2) force simultaneous prefix coefficient / shift-separation / harmonic pressure balance at a sequence of actual radii; (3) remove the unavoidable-in-the-previous-bound outer Taylor-energy inflation and control close-pair angular resonance without any outer-radius derivative estimate. This iteration closes (3) at the level of the written pressure inequality. It is not a proof of (2) or (1). The determinant coefficient remains the product of the first s supported coefficients, not arbitrary largest coefficients. No inference of a uniform residue return bound, lower density, or entire control from a finite jet.

## 1. Same-law inputs (rederived)

Write the Taylor series F=sum_m a_m z^m and the first s supported degrees 0=n_1<...<n_s, with 1<=k<=s, s>=2. Let omega_i be s torus variables; X_(i,j)=omega_i^n_j for j<=k. On product Haar measure use probability density D/(s)_k with D=det(X* X), (s)_k=s(s-1)...(s-k+1). Expansion of each square minor into permutations and Fourier orthogonality give integral k! per minor and total (s)_k. This law is a uniform mixture over k-row subsets, with the selected nodes distributed with density |det X_I|^2/k! and other nodes unweighted. It is absolutely continuous and X is full rank almost surely (its minors are nonzero polynomials, their zero sets null by iterated one-variable polynomial finiteness).

Set w=e_1^*(X*X)^(-1)X*, H(z)=sum_i w_i F(omega_i z). Then sum w_i=1, H=1+sum_(m>n_k) a_m c_m z^m, c_m=sum_i w_i omega_i^m. For v_i=omega_i^m, b=(X*X)^(-1)X*v, e=v-Xb, let W replace column 1 of X by v and Z append v; let B be Gram of columns 2,...,k (empty determinant 1). Orthogonal projection off those k-1 columns and Pythagoras give det(W*W)=D|b_1|^2+det(B)||e||^2, det(Z*Z)=D||e||^2, D<=s det(B). Thus D|c_m|^2<=det(W*W)-det(Z*Z)/s. At singular X the augmented Gram determinant vanishes. The two determinant integrals are (s)_k and (s)_(k+1), the latter zero if s=k, again by orthogonality. Hence E_law |c_m|^2<=k/s, without independence under the law.

For D_s=det[omega_i^n_j]_(i,j<=s), the SAME law satisfies E_law log|D_s| >= (log k!)/2. Indeed by minor mixture and permutation invariance put the selected k rows first. Integrate the s-k other variables successively. For a one-variable polynomial the circle mean of log modulus is at least log absolute leading coefficient: factor its roots and use mean log|e^(it)-a|=log max(1,|a|), from the logarithm series and integrability at a boundary root. The leading coefficient in the last variable is the preceding minor with last exponent removed; iterate to D_k. With p=|D_k|^2/k!, integral p=1 and integral p log|D_k|=(log k!+integral p log p)/2 >=(log k!)/2 by p log p>=p-1. Upper bounds by log(s!) and Tonelli justify finite negative parts. This is the same-law entropy bound, not an independently selected favorable rotation.

## 2. New RMS pressure theorem for arbitrary complex steps

Let x be a nonzero complex number with x^n_i pairwise distinct, r>0. Set r_j=r|x|^j for 0<=j<s, R=max_j r_j, B_P=max(1,M_P(R)). Define
    E_k(t)=sum_(m>n_k)|a_m|^2 t^(2m),
    Ebar_x=(1/s) sum_(j=0)^(s-1) E_k(r_j),
    u_r(theta)=Re G(r e^(i theta)),
    T(r)=mean (u_r)_+,
    A_x(r)=mean_theta max_(0<=j<s) Re(G(x^j r e^(i theta))-G(r e^(i theta)).
In particular A_x>=0 since j=0 is included. All series are genuinely entire and converge absolutely on every compact disk.

**Theorem (written).**
    T(r) <= log(1+sqrt((k/s) Ebar_x)) + log s + (s/2)log s
            + s log B_P + s A_x(r)
            - sum_(i=1)^s log(|a_(n_i)| r^n_i)
            - sum_(i<j) log|x^n_j-x^n_i| - (log k!)/2.              (1)

Proof: set A_(j,i)(z)=F(omega_i x^j z) exp(-G(omega_i z)), j=0,...,s-1. By determinant expansion over Taylor monomials, the first nonzero degree of det A is W=sum_i n_i and leading coefficient (up to sign)
    D_s prod_i a_(n_i) prod_(i<j)(x^n_j-x^n_i).
Repeated degrees give zero and the first s distinct supported degrees are the unique set of minimum sum. The ordinary Vandermonde determinant follows by factoring the alternating polynomial, with leading coefficient 1. The exponential column multiplier has constant 1. Absolute compact convergence justifies coefficient extraction. For almost every omega, det A is not identically zero. Factor the finitely many roots of det A/z^W in the closed disk of radius r; the remaining nonvanishing factor has harmonic log modulus. The root mean identity from section 1 now gives
    mean_theta log|det A(r e^(i theta))|
        >= log|D_s|+sum_i log(|a_(n_i)| r^n_i)
            +sum_(i<j)log|x^n_j-x^n_i|.                           (2)
Boundary zeros are integrable, so no minimum-modulus assumption is needed.

For |z|=r put m_i=max_j Re(G(omega_i x^j z)-G(omega_i z)), C_i=sqrt(s) B_P exp(m_i). Then each column norm <=C_i, with C_i>=sqrt(s). A times the vector w_i exp(G(omega_i z)) is the column y_j=H(x^j z). Choose i with |w_i|>=1/s, fixed for that rotation tuple, independent of theta. Cramer and Hadamard (orthogonalize columns and multiply the projected norms) give
    |w_i| exp(Re G(omega_i z)) |det A|
        <= ||y|| prod_(l!=i) C_l
        <= (1+||y-1||/sqrt(s)) prod_l C_l.
Here 1 is the all-ones column; triangle inequality bounds ||y||. Also |det A|<=prod C_l. The right side of the logarithmic bound below is nonnegative, hence
    (Re G(omega_i z))_+
       <= log s + log(1+||y-1||/sqrt(s)) + sum_l log C_l - log|det A|.

The key change from #67 is to average this actual vector norm, NOT the maximum modulus of H. For each fixed tuple and x, ordinary Fourier orthogonality gives exactly
    mean_theta ||y-1||^2/s
       = (1/s) sum_j sum_(m>n_k) |a_m c_m|^2 r_j^(2m).
This requires no independence of the different rows. Taking the SAME law, nonnegative summation and the variance bound give <=(k/s) Ebar_x. Concavity of sqrt and log, or Cauchy-Schwarz then concavity of log, gives the first term of (1). Each mean m_i is A_x by angular translation invariance, and the left side averages to T(r) even though the selected i depends on the tuple. Combine (2) with the entropy bound to finish. This is an exact entire-function necessary inequality, not a finite certificate promoted to an infinite statement.

**Strict improvement of #67's radial bound at its very same parameters:** take real x>1, R=r x^(s-1), S>R. A_x<=V(r,R) by positive radial variation as in #67 (integrate the positive real derivative along each ray). With t=R/S, B=t^(2(n_k+1))/(1-t^2), monotonicity and the lower cutoff on m give
    Ebar_x <= E_k(R) <= t^(2(n_k+1)) E_k(S) = (1-t^2) B E_k(S).
The final inequality is coefficientwise. For nonpolynomial F the energy is positive; (1)'s Taylor term is strictly smaller than log(1+sqrt(k B E_k(S)/s)). Other terms are no larger than in #67 equation (5). Thus strict improvement for every admissible radial parameter tuple, not merely asymptotically. No auxiliary outer Taylor radius is needed in (1).

## 3. One-circle shift averaging and explicit gap loss

Now x=e^(ih), h uniform on [0,H] for any H>0. For a given finite supported prefix, resonance x^n_i=x^n_j occurs at finitely many h in this interval, a null set. Here every r_j=r, so Ebar_x=E_k(r) and B_P=max(1,M_P(r)) exactly. Define
    Abar_s(r,H)=(1/H) integral_0^H A_(e^(ih))(r) dh,
    psi(y)=-(1/y) integral_0^y log(2|sin(t/2)|) dt, y>0.
Averaging (1) gives the **one-circle pressure inequality**
    T(r) <= log(1+sqrt((k/s) E_k(r))) + log s + (s/2)log s
            +s log max(1,M_P(r)) +s Abar_s(r,H)
            -sum_i log(|a_(n_i)| r^n_i)
            +sum_(i<j) psi(H(n_j-n_i)) - (log k!)/2.             (3)
All terms involve the one circle and the fixed supported prefix; no radial transport or outer Taylor energy appears. All step-dependent logarithms are integrable (finitely many logarithmic singularities); A is continuous and bounded for fixed r. No favorable step needs to be selected independently of the weighted rotation tuple.

The signed gap loss psi has an explicit envelope. The 2pi-periodic f(t)=log(2|sin(t/2)|) has mean zero by the root-factor identity above. For 0<t<=pi, concavity of sin on [0,pi/2] gives f(t)>=log(2t/pi). Therefore the total negative integral over one period is at most pi: the bound on [0,pi] is integral_0^(pi/2) log(pi/(2t))dt=pi/2, and reflect. Split [0,y] into complete periods and a remainder. This gives psi(y)<=pi/y for every y>0. For y<=pi, direct integration gives psi(y)<=1+log(pi/(2y)). Consequently
    phi(y)=min(pi/y, 1+log(pi/(2y))) for y<=pi, and pi/y otherwise
is a nonnegative upper envelope. Exact psi can have either sign. In particular for H=2pi times any positive integer the ENTIRE gap penalty is exactly zero. For small H, distant supported exponent pairs have loss O(1/(H gap)), not a common logarithmic loss for all pairs. Since n_j-n_i>=j-i,
    sum_(i<j) phi(H(n_j-n_i))
      <=(pi/H) sum_(l=1)^(s-1)(s-l)/l <=(pi/H) s H_(s-1),
where H_(s-1) denotes the harmonic sum, not the step cutoff. Thus for fixed H this bound is O(s log s), versus a quadratic uniform small-step charge. It does not imply favorable pressure because the angular cost also changes with H; no assertion that density-zero globally rules out dense local packets.

## 4. Deterministic angular second moment and saturation

Write G=sum_(m>=1) g_m z^m. For delta_j=u_r(theta+jh)-u_r(theta), max(0,delta_1,...,delta_(s-1))<=sqrt(sum_(j>=1) delta_j^2). Orthogonality of the positive and negative frequencies gives
    mean_theta delta_j^2 = (1/2) sum_m |g_m|^2 r^(2m) |exp(i j h m)-1|^2.
Averaging in h and using Cauchy-Schwarz establishes the genuine joint second-moment bound
    Abar_s(r,H) <= sqrt(sum_m |g_m|^2 r^(2m)
                        sum_(j=1)^(s-1) [1 - sinc(jmH)]),         (4)
where sinc(y)=sin(y)/y (sinc(0)=1). This uses only orthogonality; correlations are unrestricted. Also for every real t, |exp(it)-1|<=min(2,|t|) by triangle inequality and integration of the unit-speed exponential. Therefore direct Taylor expansion and triangle inequality, then concavity of min(2,c h), give
    Abar_s(r,H) <= sum_m |g_m| r^m min(2,(s-1)mH/2).              (5)
For small frequencies the bound is linear in the angular cutoff; for high frequencies the weight saturates at 2. Formula (4) is a different L2 bound, not always smaller than (5). Absolute convergence for G on the circle and Tonelli of nonnegative terms justify every step. One can also use the crude exact A_x<=sT(r) on a single circle: average max_j u_r(theta+jh) <= sum_j mean (u_r)_+, and mean u_r=0. No uniform smallness follows from this.

These inequalities are methodological analogues of Fourier filtering, reflection, variance and transport. No GRH statement or result is a dependency.

## 5. Adversarial scope and strict elimination of outer-radius blowup

Fix n>=1, M>=n as large as desired, r>0 and R>r. Let H_0=[log(1-z^n)]_(<=M) be the finite Taylor logarithm. For J>M set
    G_J=H_0+epsilon r^(-J) z^J, F_J=exp G_J, epsilon>0 fixed.
These are genuine zero-free entire functions with exact first two supported degrees 0,n, a_0=1,a_n=-1 and exact blank window n<m<=M. Exponentiating the locked jet proves these assertions by multiplication of convergent power series near zero. With k<=s=2, fixed H>0 and r, every term of (3) is bounded uniformly in J: the coefficient and gap terms are fixed; P=1; |F_J| on r is at most exp(M_(H_0)(r)+epsilon), so E_k(r) <= that squared bound by Fourier Parseval; (5) gives angular cost <=2 sum_m |[z^m]H_0| r^m+2epsilon. This is true despite J tending to infinity. In contrast T_J(R)>=epsilon(R/r)^J/pi-T_(-H_0)(R) and T_J(r)<=T_(H_0)(r)+epsilon/pi. Positive radial variation is at least T_J(R)-T_J(r), hence diverges. For the fixed radial parameters reaching R, #67's RHS diverges (other coefficient and determinant terms fixed; energy term nonnegative). Thus one-circle pressure removes this actual outer-radius instability, not just a proof artifact. This is a family of extensions, not a single globally zero-density counterexample.

The angular cost cannot simply be treated as negligible. For s=2 and u_r(theta)=c cos(J theta), c>0, direct trigonometry gives A_(e^(ih))=2c|sin(Jh/2)|/pi, T(r)=c/pi. At h=pi/J the Vandermonde gap for degrees 0,J is 2, its maximal modulus, and A=2T. The actual normalized angular defect need not be small at well-separated steps, even for the zero-free F=exp(c(z/r)^J). In particular choosing a high-frequency chord with maximal separation does not itself solve the pressure balance. This example and the locked windows exclude using derivative-smallness or negligible angular cost as an unconditional shortcut.

## 6. Certification and remaining apex

Exact checker run in tool runtime: phaseParseval=1170, realDifference=1170, unitChord=3720, radialEnergy=5040, rankGap=39900, sharpChord=150 (sharpChord is a subset of unitChord). Discrete Fourier checks use exact polynomial congruences modulo 1+X+...+X^(q-1) for prime q, with degrees restricted to avoid aliasing, and rational unit-circle chords are tested by Gaussian-integer powers and clearing denominators. The real-part difference check uses four times the stated variance. Radial tail transport and rank-gap tests are integer identities/inequalities. No transcendental evaluation or independence hypothesis is hidden in these checks. They are regression tests, not proof of the unrestricted analytic inequality.

Two Lean finite-core candidates prove the unit-circle chord bound by telescoping and triangle inequality and cap it at 2. Local Lean/Lake unavailable, so their exact-head warning-as-error replay and named transitive axiom audits are queued through the copied repository verification infrastructure. Do not mark them certified without the receipt. No analytic theorem is yet kernel-certified in this change.

Decisive residual: for one fixed nonpolynomial F=P exp G with zero upper density, prove some k,s,r,H give RHS(3)<T(r), or find another rigorous route to positive upper density. All quantities in (3) are at one radius and the gap penalty has an explicit averaged bound, but the first-s coefficient product and angular log oscillation remain. Fabry sparsity by itself has not been shown to control them jointly. No full solution, proof-priority claim, publication or submission.
