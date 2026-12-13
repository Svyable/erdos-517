# Moving-radius coherence: mass obstruction and arbitrarily large multiplicity charge

2026-12-13. WRITTEN analytic obstruction and finite supporting estimates; unrestricted #517 remains open.

## Scan, exact specification and gap ledger

Canonical AGENTS.md main blob 0e9ed03d43828254182649b4f99e02c3832305dd, exact FormalConjectures/ErdosProblems/517.lean main blob 41f277cb76d31a525d257cbb79e27149207ec11a; own main 5cf834053745f20239324e5d5ca9f10b33d66ce3. Read the source statement, README, adjacent-gap density note, all 73 PR titles, PR 72 fixed-function construction at 60d59f583033eaae88c99122ddb52d6ba04c2c85 and PR 73 full-symbol proof at f3b731ac0ba7c0311d229aa7d74f1a0939ab31a0. No external sources or GRH assumptions.

Apex: HasFabryGaps n (strictly increasing exponents with n_k/k tending to infinity), every a_k nonzero, and HasSum (a_k z^(n_k)) (f z) for every complex z imply each fiber of f infinite. Backwards: subtract a finite-fiber value, divide out its zero at 0, normalize constant term to 1. Finite coefficient edits and a fixed index translation preserve zero upper support density. Factor the remaining finitely many zeros as normalized P; the zero-free quotient has an entire logarithm by integrating its entire logarithmic derivative. Thus a counterexample gives a nonpolynomial F=P exp G with F(0)=P(0)=1, G(0)=0 and K_S(X)=o(X). Conversely such an F is a counterexample at 0 (enumerate its infinite support). This is the existing written reduction, not a new kernel certificate. U=PF=P^2 exp G, H=zG', V=P zF'-(zP')F, UH=V; support of U,V is contained in A=S+{0,...,deg P}. PR 73 replaces a section minimum by a weighted signed log-band correlation D_G.

Ranked gap list: (1) global upper-density rigidity; (2) simultaneous localization and a useful normalized full-symbol lower bound; (3) test whether bounded L/M, or a logarithmic upper bound on the coherence charge, is viable at moving radii. This round closes (3) negatively and supplies explicit multiplicity-sensitive finite bounds. It does not close (1),(2).

## 1. A previously proposed localization hypothesis is impossible

For r larger than the moduli of all nonzero roots alpha of P (multiplicities included), let
  M=prod_alpha (r/|alpha|)^2,
  L=sum_{i<=d}|[z^i]U|r^i, e=sum_{i>d}|[z^i]U|r^i.
The coefficient l1 sum is finite, L>=1. Put A_r=log((L+e)/M). On the unit circle the function
  v(theta)=log(L+e)-log|U(r exp(i theta))|
is nonnegative by the triangle inequality. Factoring P and expanding log(1-z) on |z|<1 gives mean log|U|=log M, so mean v=A_r. For each integer k>=1, the magnitude of the k-th Fourier coefficient of v is at most A_r, by integrating against a character of modulus one. Writing G=sum g_k z^k, exact Fourier extraction gives

  log((L+e)/M) >= |g_k r^k/2 - sum_alpha (conj(alpha)/r)^k/k|.       (1)

Consequently
  log(L/M) >= |g_k|r^k/2 - sum_alpha (|alpha|/r)^k/k - log(1+e/L).
For any fixed nonconstant G and any d varying with r, if r tends to infinity and e/L tends to zero, L/M necessarily tends to infinity, at least exponentially in a positive power of r. For transcendental G the lower bound on log(L/M) dominates every fixed power of r (choose a nonzero coefficient of higher degree). This disproves the feasibility of bounded L/M in PR 73's proposed asymptotic localization criterion, not the finite inequality itself. A hypothetical nonpolynomial finite-fiber F cannot have constant G. The relevant charge is instead the normalized deficit
  log((L+e)/M)+D_G = integral (|H_B|^2/E) [log(L+e)-log M-Re G],
up to the explicit polynomial-root correction in PR 73. With that exact correction it is the mean of v against the band-energy probability density, hence nonnegative. The right side of the master inequality must decay fast enough to pay this actual charge; it is not enough that it tends to zero. A uniform bound on D_G alone would no longer suffice.

## 2. Exact near-root multiplicity asymptotics

Fix a real-coefficient normalized polynomial T with a root at positive alpha of multiplicity m>=1, and all other roots outside |z|<=2alpha. Let d=deg T, b=d-m. For any entire zero-free F agreeing with T through degree 2N, its normalized logarithmic derivative has the same coefficients there, by the formal identity F H=zF'. Set t=1-1/(N+1)^2, r=t alpha, and h_l=[z^l]H r^l. For 1<=l<=2N,

  h_l=-m t^l + R_l,  |R_l|<=b 2^(-l).                              (2)

This follows by the finite factorization of T and expansion of each factor's logarithmic derivative at 0. All h_l are real because T is real. Write
  E=sum_{j=N}^{2N}h_j^2, C_l=sum_{j=N}^{2N-l}h_(j+l) h_j,
  W=E/max_{j in B}h_j^2, J0^2=sum_{l<N}h_l^2,
  D_G=-sum_{l=1}^N h_l C_l/(l E).
Define delta=2N/(N+1)^2+(b/m)2^(-N) and beta=2(2delta+delta^2)/(1-delta)^2 for delta<1. Bernoulli and (2) give |(-h_j/m)-1|<=delta on B. Then each product of two such normalized coefficients differs from 1 by at most 2delta+delta^2, by expanding (1+x)(1+y). Thus E/m^2 differs from N+1 by at most (N+1)(2delta+delta^2), and C_l/m^2 differs from N+1-l by at most (N+1-l)(2delta+delta^2). Using E/m^2 >= (N+1)(1-delta)^2, common denominators give

  |C_l/E - (N+1-l)/(N+1)| <= beta,
  W >= (N+1)(1-delta)^2/(1+delta)^2,
  J0^2 <= 2m^2 N+2b^2/3.                                            (3)

The last inequality uses (x+y)^2<=2x^2+2y^2 and sum_{l>=1}4^(-l)=1/3. Cauchy-Schwarz gives |C_l/E|<=1. With H_N=sum_{l=1}^N 1/l, equations (2),(3) now give the explicit bound

  |D_G - m(H_N-N/(N+1))|
     <= m beta H_N + m N/(N+1)^2 + b.                               (4)

Indeed the autocorrelation replacement costs at most m beta H_N; replacing h_l by -m costs at most sum (m l/(N+1)^2+b 2^(-l))/l <= m N/(N+1)^2+b. No independence. For a fixed T, integral comparison gives H_N=log N+O(1), beta=O_T(1/N), so D_G=m log N+O_T(1), W/(N+1) tends to 1, and J0/sqrt(E) is bounded (in fact limsup <=sqrt(2)). The multiplicity charge, not just presence of a nearby root, controls the coefficient of log N. Exact inequalities (2)-(4) apply to the true entire logarithmic derivative through its locked jet; no claim about later coefficients.

## 3. A single fixed entire function with arbitrary logarithmic charge at moving radii

We construct one real-coefficient entire G with G(0)=0, G'(0)=1 and F=exp G. There exist r_j->infinity, N_j->infinity, d_j=o(N_j), for which, with P=1 and all quantities from the actual F,
  K=0 on [N_j+d_j,2N_j], W/(N_j+1)->1,
  e/L<=N_j^(-2), J0/sqrt(E)<=3,
  log L/log N_j->0, D_G/log N_j->infinity.
Moreover the support has lower density 0 and upper density 1. This is NOT a Fabry counterexample; it rules out any fixed O(log N) coherence bound based solely on these local conditions, even along moving radii in one fixed entire function. It extends the simple-nearest-root, exact-boundary shared-cancellation example of PR 72 to arbitrary multiplicity and actual full Taylor tails strictly inside the root radius. PR 73's varying binomial functions at bounded radii do not establish this.

Construction with explicit control. Start with G_0=z and lock J_0=1. At stage j>=1 set m=j. Choose a disk radius R_j>=j, larger than 2r_i for every earlier stage i (and increasing). Set
  eps_j=2^(-j) min(1, min_{i<j} 1/(16 N_i^2)),
with empty inner minimum ignored. Choose alpha_j>2R_j, positive, so large that the tail after J_(j-1) of m log(1-z/alpha_j) has supremum <eps_j/4 on |z|<=R_j. This is possible by the geometric-series estimate for the log tail. Put
  B_j=G_(j-1)-m[log(1-z/alpha_j)]_{<=J_(j-1)}.
The entire exp B_j has nonzero minimum on |z|<=2alpha_j. Choose its Taylor polynomial Q_j of arbitrarily large degree cutoff D, with D>=j(J_(j-1)+1), so that the relative error on that disk is sufficiently small (less than 1/2 and small enough that |log(Q_j/exp B_j)|<eps_j/4). The elementary log series bounds this error. Perturb the real coefficients of Q_j of indices J_(j-1)+1 through D by arbitrarily tiny amounts, maintaining the bound, with q_D nonzero. Require every coefficient of T_j=(1-z/alpha_j)^m Q_j from J_(j-1)+1 through D to be nonzero: each excluded condition is a proper affine hyperplane in the free coefficients, since the coefficient of q_n in [z^n]T_j is one. A finite union of proper hyperplanes cannot fill an open ball (for example restrict to a generic line). This preserves all earlier locked coefficients. The relative error ensures Q_j has no zeros on |z|<=2alpha_j; hence T_j has its sole nearest root exactly at alpha_j, of multiplicity m. Its normalized analytic log on |z|<alpha_j is
  B_j+m log(1-z/alpha_j)+log(Q_j/exp B_j).
On |z|<=R_j it differs from G_(j-1) by <eps_j/2. Formal Taylor expansion proves agreement through J_(j-1) (the product cancels the truncated logarithmic factor). Set d_j=D+m.

Now keep T_j fixed and choose N_j arbitrarily large, larger than prior N, so that d_j/N_j<=1/j, r_j=t alpha_j>R_j, equations (3),(4) ensure W/(N_j+1)>=1-1/(j+1), J0/sqrt(E)<=3, D_G/log N_j>=j-1/(j+1), and log ||T_j||_1(alpha_j)/log N_j<=1/j. The existence of each bound follows from the fixed-polynomial asymptotics just proved. Choose the lock J_j>=3N_j strictly larger than the preceding lock so the Taylor truncation G_j=[log T_j]_{<=J_j} differs from log T_j in weighted coefficient l1 norm at r_j by at most min(eps_j/2,1/(4N_j^2)); this follows by absolute convergence strictly inside alpha_j. In particular |G_j-G_(j-1)|<=eps_j on |z|<=R_j. All previous Taylor locks of G survive, and exp G_j agrees with T_j through J_j.

Because sum eps_j converges and R_j increases to infinity, G_j converges uniformly on every compact disk to an entire G. Cauchy's coefficient formula on fixed circles preserves all locked coefficients in the limit. For any later stage k>j, its disk contains |z|<=2r_j; Cauchy gives ||G_k-G_(k-1)||_1(r_j)<=2 eps_k. Therefore
  ||G-log T_j||_1(r_j)
   <= 1/(4N_j^2)+2 sum_{k>j}eps_k <=1/(2N_j^2).
Here log T_j is its analytic branch normalized at zero, and the norm is the absolutely convergent coefficient sum. By multiplying power series and using the triangle inequality, ||AB||_1<=||A||_1||B||_1; expanding the exponential gives
  ||F-T_j||_1(r_j)<=||T_j||_1(r_j)(exp(1/(2N_j^2))-1)
                 <=||T_j||_1(r_j)/N_j^2.
Since F and T_j agree through J_j, this is exactly the actual tail e after d_j; L=||T_j||_1(r_j). Thus the stated relative tail bound holds for the SAME limit F, not just an approximating polynomial or varying family. The logarithmic derivative through 2N_j is exact by the locks. K=0 because the whole interval [N_j+d_j,2N_j] lies beyond d_j and before J_j. At X=D the fraction of nonzero Taylor coefficients is at least (D-J_(j-1))/(D+1) tending to 1. At X=J_j it is at most (d_j+1)/(J_j+1) tending to 0. This proves the advertised upper and lower densities, nonpolynomiality, and rules out falsely calling the example Fabry. All parameters for each stage are finite and depend only on its already constructed predecessor.

## 4. What global sparsity would have to control

A nonzero root multiplicity of any k-term polynomial is at most k-1. Indeed if T=sum c_i z^(n_i) vanishes to order >=k at alpha!=0, its Euler derivatives of orders 0,...,k-1 also vanish there (inductively Euler differentiation is a linear combination of ordinary derivatives of no higher order). Hence sum c_i alpha^(n_i) n_i^l=0 for each such l. For each i use the degree-(k-1) Lagrange polynomial equal to 1 at n_i and 0 at the other exponents; taking the corresponding linear combination gives c_i alpha^(n_i)=0, a contradiction. This is an exact local bridge from log-band charge to support, but k=o(d) still permits unbounded multiplicity. It neither forces a positive upper density nor makes the charge bounded. Need a cross-scale constraint on multiplicity-weighted nearest-root transport versus the ACTUAL global support repair count, or a fundamentally different proof. Do not attempt to close #517 by assuming bounded L/M, or by bounding coherence using only these local conditions.

## 5. Evidence

Exact BigInt checker verifies the normalized polynomial logarithmic derivative identities, finite correlation and effective bandwidth inequalities (3),(4) and low energy on real rational three-root fixtures. These are finite regression checks only. Lean candidate isolates the scalar common-denominator step; analytic estimates and compact-limit argument remain written only. Local lean/lake absent. Dedicated exact-head warning-as-error and named transitive axiom audit required. No public submission, external search, merge, priority or solved-status claim.

Executed checker counts: {"fixtures":237,"jetRows":6702,"correlations":3351,"bandwidth":237,"coherence":237,"lowEnergy":237}
