# Cyclic-coherence pressure: exact alias-weighted transport

2026-12-13. WRITTEN supporting theorem and obstruction, not a resolution.

## Spec and gap ledger

Read canonical Svyable/formal-conjectures AGENTS.md on main (blob 0e9ed03d43828254182649b4f99e02c3832305dd), exact FormalConjectures/ErdosProblems/517.lean (41f277cb76d31a525d257cbb79e27149207ec11a), HasGaps.lean (9e417ea87f7cc04b88e7e509d35db0f19eba90fb). Own main 5cf834053745f20239324e5d5ca9f10b33d66ce3, Challenge.lean blob a8f5f31c4ca8ac8cf3e0569374ecec127e31af83, Lean v4.35.0-rc2. Read own PRs through #68 and its proof at a3836e95c24d3f8a234e879c1532d5de0220b05a; dedicated workflow 49088782993 and ordinary 49088783008 succeeded. Own PR searches for resonance/jitter returned no matches. Own root AGENTS.md absent; canonical applied. No external search, literature, monitoring or GRH dependency.

Apex: for strictly increasing natural n_k with n_k/k -> infinity, nonzero a_k, and HasSum (a_k z^n_k) at every complex z, each complex fiber is infinite, no growth premise. If a finite fiber exists, subtract its value, remove the initial zero at 0, normalize the constant and factor the remaining finite zeros into polynomial P, P(0)=1. The nonvanishing quotient has an entire logarithm by integrating its logarithmic derivative; normalize G(0)=0. This yields nonpolynomial F=P exp G with F(0)=1 and zero upper Taylor-support density (count between successive supported exponents; finite changes and shifts preserve the limit). Conversely such F is a counterexample at zero. Existing written reduction, not a new kernel-certified implication.

Ranked gaps: positive upper density (apex); simultaneous coefficient product and same-circle pressure balance; exact angular coherence/separation tradeoff. This iteration quantifies the last, not the first two.

## 1. Same-circle input from own #68

First s supported degrees 0=n_1<...<n_s, 1<=k<=s, s>=2. Set E_k(r)=sum_(m>n_k)|a_m|^2 r^(2m), u(theta)=Re G(r exp(i theta)), T=mean u_+, A(h)=mean max_(0<=j<s)[u(theta+jh)-u(theta)]. Write
 C=log(1+sqrt(k E_k(r)/s))+log s+(s/2)log s+s log max(1,M_P(r))
   -sum_i log(|a_(n_i)|r^n_i)-(log(k!))/2.
For distinct exp(i h n_i), #68 eq. (1) proves
 T <= C+s A(h)-sum_(i<j)log|1-exp(i h(n_j-n_i))|. (1)

Recall: determinant-weighted continuous rotations with density det(X*X)/(s)_k give expected squared filter multiplier <=k/s by minor expansion and orthogonality. The same law gives E log|rotation determinant|>=log(k!)/2 by successive one-variable Jensen and entropy. Cramer on A_(j,i)=F(omega_i exp(ijh) z) exp(-G(omega_i z)), Hadamard and Jensen on the leading determinant coefficient give (1); Parseval charges the actual tail E_k. See pinned #68 proof for the existing complete written argument and convergence. No claim of kernel certification of this analytic input. Only the step distribution changes.

## 2. Exact grid plus jitter

q>=2 integer, L uniform on 0,...,q-1, v uniform on [0,H], H>0, h=2pi L/q+v. For gap d>0, let g=gcd(q,d), p=q/g. The numbers exp(2pi i Ld/q) are all p-th roots each g times, by coprime multiplication modulo p. Factor X^p-1:
 prod_(L=0)^(q-1)(1-X exp(2pi i Ld/q))=(1-X^p)^g.
Put X=exp(i d v), take log absolute values and integrate; finitely many logarithmic singularities are integrable. With psi(x)=-(1/x)int_0^x log(2|sin(t/2)|)dt,
 E[-log|1-exp(i d h)|]=(g/q) psi(H d q/g). (2)
This discount and gap amplification are exact. Coprime gaps cost psi(H d q)/q; aliases q|d receive no discount. Composite q allowed.

For G=sum g_m z^m, w_m=|g_m|^2 r^(2m), mean squared real difference at fixed h,j is sum_m w_m[1-cos(jmh)] by orthogonality of positive and negative frequencies. Grid orthogonality kills the cosine mean unless q|jm, when jitter gives sinc(jmH). Bound max(0,delta_1,...,delta_(s-1)) by sqrt(sum delta_j^2), then Cauchy-Schwarz:
 E A(h) <= sqrt(sum_m w_m sum_(j=1)^(s-1)[1-1_(q|jm)sinc(jmH)]). (3)
Terms nonnegative; entire convergence justifies integration. Averaging the already pointwise (1) gives (2)-(3)'s new pressure bound. No independence of root data and no uniform bounded alias loss as H decreases.

## 3. Prime grid, exact negative gap penalty, L1 coherence

q prime, q>=s, first s degrees distinct modulo q. Take h=2pi L/q, L uniform nonzero mod q, no jitter. Every gap is coprime to q, and evaluating (X^q-1)/(X-1) at X=1 gives product of the nonzero-grid chord lengths q, by permuting residues. Thus
 T <= C+s B_q-binom(s,2) log(q)/(q-1), (4)
where B_q is the mean grid A(h). All shifts admissible.

u_q=(1/q)sum_(l=0)^(q-1)u(theta+2pi l/q), b=u-u_q, D_q=mean |b|, W_q=sum_(q not divides m) w_m. The nonzero-grid cosine mean is 1 if q|m, -1/(q-1) otherwise (1<=j<s<=q), by geometric summation. Hence
 B_q <= sqrt((s-1) q W_q/(q-1)). (5)
Invariant log energy is removed entirely from the angular term. Also
 q D_q/[2(q-1)] <= B_q <= s D_q/2. (6)
For lower, A(h) >= mean (u(theta+h)-u(theta))_+ = half mean absolute difference since signed mean zero. Averaging the signed difference over L!=0 gives q/(q-1)(u_q-u); convexity of abs gives lower. For upper, invariant u_q cancels, A(h)=mean max_j b(theta+jh) since mean b=0; max <=sum positive parts, whose mean is s D_q/2. No independence. Lower sharp q=s=2 with nonzero antipodally antisymmetric b. (6) holds for composite q too, without the determinant claim. Fourier extraction of the m-th coefficient of b gives |g_m|r^m/2<=D_q for q-nondivisible m. Large nonresonant modes cannot disappear from averaged angular cost. Use min of (5) and upper (6) in (4). No claim of domination over all angular laws or optimized H in #68.

## 4. Multi-modulus obstruction

Q finite subset of integer [N,2N], N>=2, B>=1 integer. W=sum w_m, W_low=sum_(m<=BN) w_m, W_high=W-W_low. For each m<=BN at most B q in Q divide m, because m/q are distinct integers in [1,B]. Sum nonnegative terms:
 sum_(q in Q)(W-W_q) <= B W_low+|Q| W_high. (7)
For W>0 and 0<=eta<1,
 #{q in Q: W_q<=eta W} <= (B W_low+|Q| W_high)/((1-eta)W). (8)
This obstructs many coherent moduli if low-spectrum log mass dominates. Same divisor count bounds alias incidence of gaps <=BN by B times number of those gaps; not small absolute alias counts for prefix dimension >>sqrt(N). If q>N and all prefix degrees <=N, no aliases. High-spectrum term is necessary: J an arbitrarily large multiple of lcm(Q) is preserved by every q.

## 5. Adversarial entire examples

Fix n>=1, M>=n, r>0, prime q>max(n,2). G0 finite Taylor log(1-z^n) through M. Choose J>M multiple of q; F_lambda=exp(G0+lambda(z/r)^J), lambda>0. Taylor multiplication gives exact prefix 1-z^n through M, zero-free entire, arbitrary blank window. s=2 prefix distinct mod q and B_q independent of lambda. In contrast the uniform full-period continuous A(h) for lambda cos(J theta) is 2lambda|sin(Jh/2)|/pi, whose mean is 4lambda/pi^2. Subadditivity A(G0+mode)>=A(mode)-A(-G0) gives a diverging continuous angular term. Both bounds have exactly the same C including actual Taylor energy, so cyclic RHS strictly smaller than the full-period continuous RHS by unbounded amount as lambda increases. Total RHS need not remain bounded. For finite Q take J multiple of lcm(Q); same locked construction has W-W_q>=lambda^2 for every q, showing necessity of high-spectrum term in (7).

Conversely G=lambda(z/r)^q gives F=e^G with all prefix degrees multiples of q. Perfect grid coherence but every gap aliases, all grid determinants vanish; (2) gives undiscounted psi(Hd), diverging as H->0. Angular coherence alone cannot guarantee separation. These are genuine entire examples, not Fabry counterexamples.

## 6. Certification and remaining gap

Exact regression counts in tool runtime: product=31533, gridMoment=2457, primeGap=555, l1=7560, incidence=28952. Checker uses primitive q-th roots in small prime fields q<=40, integer cyclic arrays for cleared L1 inequalities, divisor incidence. Finite tests not proof of analytic claim. Local Lean/Lake absent. Two finite scalar Lean candidates and named strict axiom audit, no successful new-head CI claimed. Prior #68 CI is not inherited.

Residual: for one fixed nonpolynomial F=P exp G with global zero upper density, force a valid choice r,k,s,q or other law with RHS(4)<T, including true E_k and coefficient product, or another rigidity mechanism. Neither first-s coefficient cost nor high-frequency common multiples eliminated by global sparsity here. No lower-density replacement, uniform return assumption, finite-jet promotion, publication or solved-status claim.
