# Excess-only rectangle obstruction and radial transport

Status: **written supporting theorem and falsifier of a proposed estimate; unrestricted #517 remains open**. No new Lean certification.

## Scan, exact specification, backward ledger

Canonical AGENTS.md on Svyable/formal-conjectures main was read before proof work (blob 19f84f57875843da5acdab4b03d264e073ba605c). Source-faithful FC statement on main: FormalConjectures/ErdosProblems/517.lean, blob 41f277cb76d31a525d257cbb79e27149207ec11a. Repository Defs.lean and Main.lean blobs 63197edf79ccb63958dc8e5515a92b76c4de302f and 9701c504439512f119a71f84dc7341b6f7df5ca0. Parent #139 head dd73b9040c495a19b13dba92b7b39ccdc16beb97; both workflows returned success. Recent own PRs through #139 scanned; isolated branch, no external search.

Exact target: for strictly increasing n : Nat -> Nat with n(k)/k tending to infinity, nonzero a(k), and HasSum (fun k => a(k)*z^n(k)) (f z) for every complex z, every fiber {z | f z = w} is infinite. Assume a finite fiber and use the existing factorization F=f-w=P exp G (P nonzero polynomial, G entire). Then the degree-indexed support of F has zero upper density. The finite-order and Fejer results do not settle this case.

Backward ledger: (1) force positive upper support density for any hypothetical nonpolynomial finite-fiber F; (2) obtain a cofinal quantitative pressure estimate for the same F, with genuine entire tails and finite P; (3) transport actual symbol mismatch rather than the raw shift-translation residual. This run falsifies the naive excess-only rectangle transport proposed after #139, then derives an independent, signed radial transport equation for the actual excess. Gap (2) remains open. There is no claimed complete or kernel-certified reduction.

## 1. A sharp failure of excess-only rectangle coercivity

Use #139 notation on any actual circle: normalized coefficients a_i, p_i=|a_i|^2, sum p_i=1, y_i=i*a_i, T=sum |y_i|^2. For d>0 let K_d=sum conj(a_i)y_(i+d), h_d the positive Fourier coefficient of zF'/F, e_d=h_d-K_d. On a circle outside all zeros of P, h_d=d*g_d*r^d where g_d=[z^d]G. For finite shifts D with probability weights w, define

    A=sum_d w_d |e_d|^2,
    L=sum_(s>=0,u<v in D) w_u w_v (v-u)^2 p_(s+u) p_(s+v),
    kappa=min(max w_d, sup p_i).

There is no universal inequality L <= C0*kappa*A, even for genuine zero-free entire F, all consecutive positive shifts through an exact half-energy cutoff, and positive normalized pressure L/(kappa*T).

Proof. Take any integer m>=3, F(z)=exp(t*z^m), on radius 1, D={1,...,2m-1}, uniform weights, cutoff C=2m-1. Write q_k=t^k/k!, S=sum q_k^2, p_(km)=q_k^2/S. Choose t in (1,3) with S(t)=2(1+t^2): the continuous series satisfies S(1)<=3<4 and S(3)>=1+9+81/4>20. Thus sum_(i<=C) p_i=1/2. Continuity follows by uniform convergence on bounded t intervals. The elementary bound sum 1/k!<=3 follows from k!>=2^(k-1) for k>=1. All other p_i are zero.

For d not divisible by m, h_d=K_d=0 by exact support. The sole multiple of m in D is m. The coefficient recurrence (i+m)a_(i+m)=m*t*a_i holds for every i>=0, so K_m=m*t=h_m by normalization. Consequently A=0 exactly, not merely in a finite jet.

The pair (m,2m) contributes for every u=1,...,m-1 with v=u+m and s=m-u. Therefore

    L >= m^2*(m-1)/(2m-1)^2 * p_m*p_(2m) > 0.

Here p_m,p_(2m) and T/m^2 are constants independent of m at the chosen t. Since kappa<=1/(2m-1),

    L/(kappa*T) >= (m-1)/(2m-1) * p_m*p_(2m)/(T/m^2),

which is bounded away from zero. These are actual infinite series. The support density is 1/m, not zero. This disproves a uniform local estimate, not #517.

Why the mechanism fails: the rectangle commutator in #138/#139 is invariant under changing each shared symbol by any scalar. Substituting R_d(i)=Q_d(i)-e_d*a_i with Q_d(i)=y_(i+d)-K_d*a_i, all e terms cancel between the top and bottom edges exactly. In the displayed control every contributing base for the pair (m,2m) is a hole, and the commutator is a pure derivative translation defect. Consequently simply projecting the old rectangle residual onto a or subtracting T_d-|K_d|^2 cannot preserve L as pressure. Any repair must genuinely change the observable (e.g. occupied bases and symbol-active shifts), then reprove the analytic connection.

## 2. Robust fixed-first-jet obstruction

The zero-free obstruction survives a prescribed nonzero first coefficient with arbitrarily long exact blank windows. Let alpha=1/2,

    Q_m(z)=sum_(j=1)^(m-1) (-1)^(j+1) (alpha*z)^j/j,
    F_(m,t)(z)=exp(Q_m(z)+t*z^m),
    H_(m,t)(z)=(1+alpha*z) exp(t*z^m).

F has Taylor prefix (1,alpha,0,...,0) through degree m-1, by the log series. On |z|=1, uniformly for 1<=t<=3, the log tail is O(2^-m/m), and its Euler derivative is O(2^-m) by geometric summation. Since |exp(t z^m)|<=e^3 and its Euler derivative is O(m), product differentiation gives

    ||F-H||_2=O(2^-m/m),
    ||z(F'-H')||_2=O(2^-m).

The same estimates hold for their coefficient sequences by angular orthogonality (absolute convergence on the circle). Both unnormalized coefficient norms are at least 1; normalizing changes the first difference by at most twice its bound, and the derivative difference is still O(2^-m), using ||zH'||_2=O(m).

For H, the unnormalized total energy is (1+alpha^2)S(t), and energy below or at C=2m-1 is (1+alpha^2)(1+t^2). The endpoint signs just proved at t=1,3 are strict and uniform in m. The norm perturbation (also on each prefix by contractivity) preserves these signs for F for all sufficiently large m. Continuity gives t_m in (1,3) with exact half energy at C. The probabilities p_m and p_(2m) of normalized F are bounded below by a positive absolute constant: those of H are t^2/((1+alpha^2)S(t)) and t^4/(4(1+alpha^2)S(t)), and the coefficient difference tends uniformly to zero. Thus L>=c*m and T=O(m^2).

For normalized H, K_d is zero for 1<=d<=2m-1 outside {1,m-1,m,m+1,2m-1}, by the two residue lanes. On those five shifts, |K_d|<=sqrt(T_H)=O(m). More precisely K_m=m*t+alpha^2*sum_k q_k*q_(k+1)/((1+alpha^2)S(t)), by the exact recurrence in both lanes; the correction is bounded by 3. For normalized F and H, each K differs by O(2^-m), uniformly in d: split their bilinear inner products and use the two norm perturbations above and ||y_H||=O(m). For F the actual h_m=m*t, h_j=(-1)^(j+1)alpha^j for 1<=j<m, and h_j=0 for j>m. Hence sum_(d in D)|e_d|^2=O(m^2), A=O(m), kappa*A=O(1), while L>=c*m. No universal excess-only estimate can be rescued by adding a fixed first jet, arbitrarily long exact blanks, or even a uniform positive normalized L/(kappa*T).

This is a family of entire functions, not a single globally upper-sparse function. No claim that the family has zero upper density is made.

## 3. Replace the rectangle with signed radial transport

Let F(z)=sum f_i z^i=P exp G be the genuine entire function. For the squared radial parameter x define

    M(x)=sum |f_i|^2 x^i,
    B_d(x)=sum conj(f_i) f_(i+d) x^i,
    N_d(x)=d*g_d*M(x)-(d+x*partial_x)B_d(x).

These are entire functions of complex x: Cauchy bounds on F at arbitrarily large circles give locally uniform absolute convergence, also after differentiation. M(x)>0 on positive real x for F nonzero. For x=r^2>0 put p_i(x)=|f_i|^2*x^i/M(x), c_d(x)=x^(d/2)*B_d(x)/M(x), h_d(x)=d*g_d*x^(d/2). The actual excess outside the zeros is exactly

    e_d(x)=x^(d/2)*N_d(x)/M(x).

Indeed multiplying normalized coefficient vectors gives K_d=x^(d/2)*(d+x*partial_x)B_d/M. This identity keeps the actual logarithmic symbol, rather than allowing arbitrary scalar replacements.

Fix X>X0>max root modulus squared (or X0>0 for constant P), and define the positive kernel and its mass

    W_d(t;X)=(t/X)^d * M(t)/M(X),
    J_d=integral_(X0)^X W_d(t;X) dt/t
       =sum_i p_i(X)*(1-(X0/X)^(i+d))/(i+d),
    b_d=(X0/X)^(d/2)*M(X0)/M(X)*c_d(X0).

For d*g_d nonzero the exact transport identity is

    c_d(X)-b_d =
      h_d(X) * [J_d - integral_(X0)^X W_d(t;X) (e_d(t)/h_d(t)) dt/t].

Proof: derivative of t^d B_d(t) is t^(d-1)*(d+t*partial_t)B_d(t). Substitute N_d, integrate on [X0,X], divide by X^(d/2)*M(X), and use h_d(t)=d*g_d*t^(d/2). The series formula for J follows by termwise integration of the nonnegative M series (uniform convergence on the compact interval also suffices). The root cutoff ensures that all symbols are the actual positive Laurent coefficients throughout the integration. For g_d=0 the undivided equation with e_d remains valid; no division by zero is permitted.

The boundary b_d has |b_d|<= (X0/X)^(d/2)*M(X0)/M(X) since |c_d(X0)|<=1. Define endpoint hit masses

    U_d=sum_(i>=0, f_(i+d)!=0) p_i(X),
    V_d=sum_(j>=d, f_(j-d)!=0) p_j(X).

Cauchy-Schwarz on the actual paired coefficients gives |c_d(X)|<=sqrt(U_d*V_d). Apply weighted Cauchy-Schwarz to the transport identity:

    integral_(X0)^X W_d(t;X) |e_d(t)/h_d(t)|^2 dt/t
      >= J_d * [1-(sqrt(U_d*V_d)+|b_d|)/(|h_d(X)|*J_d)]_+^2.

Here [a]_+=max(a,0). In detail, the complex weighted average of e_d/h_d equals J_d-(c_d-b_d)/h_d(X); its modulus is at least the positive part of J_d-(|c_d|+|b_d|)/|h_d(X)|. Divide the squared lower bound by J_d>0. Summing over any finite set of symbol-active shifts with nonnegative weights requires no independence and retains the exact radial kernels. The resulting lower bound charges only genuine symbol mismatch, and an inactive shift cannot manufacture pressure.

A complementary reflection identity on the complex x-circle is exact:

    (1/(2*pi))*integral_0^(2*pi) |N_d(X exp(i*theta))|^2 dtheta
      = sum_i X^(2i) |d*g_d*|f_i|^2-(i+d)*conj(f_i)*f_(i+d)|^2
      >= |d*g_d|^2 * sum_(i: f_(i+d)=0) X^(2i) |f_i|^4.

Proof: orthogonality of the monomials in x, valid by local uniform absolute convergence. The final bound drops nonnegative hit terms. The phase here is a complex **squared-radius parameter**, not the physical angular variable of F. It does NOT imply a physical real-radial bound by itself.

## 4. Verification and next flip

Exact rational replay: python3 research/tail-absorption-517/excess_radial_control.py. Local run returned EXCESS_RADIAL_REPLAY_PASS 8648 exact rational assertions (180 sparse signed rational fixtures, multiple shifts, finite radial integral and endpoint hit identities, one-/two-lane lattice boundary corrections and direct/pair-kernel comparisons). These verify algebra and finite controls, not the infinite analytic proofs or the root factorization. Exact infinite lattice equalities and radial identities were derived above without finite-jet substitution. Local lean/lake unavailable; no new Lean kernel or axiom certification. A separate exact-head arithmetic workflow is configured.

Ranked residual: (1) extract cofinal physical radial intervals and symbol-active shifts with |h_d(X)| J_d exceeding the true hit masses and boundary by fixed relative slack, under globally zero upper support density; (2) obtain a simultaneous upper bound on the weighted physical radial excess budget (not complex-radius Parseval, not raw translation energy), or show that sustained excess forces positive upper density by an alternative route; (3) formalize and compose with the exact source. The control shows why the old rectangle cannot supply (1). A new upper-bound mechanism remains necessary, and the written radial lower bound alone is not a resolution. No external search, submission, or merge.
