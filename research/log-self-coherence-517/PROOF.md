# Signed logarithmic self-coherence: minimum-modulus-free band budget

2026-12-13. WRITTEN supporting inequality, not unrestricted resolution.

## Pinned specification and gap ledger

Canonical AGENTS main blob 0e9ed03d43828254182649b4f99e02c3832305dd; exact FormalConjectures/ErdosProblems/517.lean main blob 41f277cb76d31a525d257cbb79e27149207ec11a; own main 5cf834053745f20239324e5d5ca9f10b33d66ce3. Read Defs, GapRecurrence, SpectralGap, README, all PR titles and PR 72 proof at 323bf49e7617c2d88387300f29d4c2a2b771c71c. No external search or GRH premises.

Apex: strictly increasing n_k with n_k/k -> infinity, nonzero a_k and entire sum imply every complex fiber infinite. A finite fiber permits subtracting its value, removing the zero at zero and normalizing, preserving nonpolynomiality and zero upper support density. Factor its other finitely many zeros as normalized P and integrate the logarithmic derivative of the zero-free quotient to obtain F=P exp G, F(0)=P(0)=1, G(0)=0. Conversely such a nonpolynomial F of zero upper support density contradicts the apex at zero. This is a written reduction. With D_E=z d/dz, U=PF=P^2 exp G, H=D_E G, V=P D_E F-(D_E P)F, we have UH=V; U,V have support within A=S+{0,...,deg P}, where S is F's support and K_A(X)=o(X). PR 72's band inequality degenerates if the section U_d has a root on the circle. Rank: (1) global rigidity; (2) simultaneous localization of Taylor tail and logarithmic band; (3) replace section minimum by a signed same-function cubic statistic. This round proves (3) and its precise local obstruction, not (1) or (2).

## 1. Weighted Jensen with the full symbol

Fix r>0 greater than all moduli of zeros alpha of P, counted with multiplicity (no restriction for P=1). Let u_i=[z^i]U r^i, h_i=[z^i]H r^i. For N>=1, B=[N,2N], write B(w)=sum_{j=N}^{2N} h_j w^j. Assume E=sum_B |h_j|^2>0. Define

 C_l=sum_{j=N}^{2N-l} h_(j+l) conjugate(h_j)  (1<=l<=N),
 D_G= -Re sum_{l=1}^N (h_l/l) conjugate(C_l) / E,
 M=prod_alpha (r/|alpha|)^2,
 epsilon_P=2 sum_alpha -log(1-|alpha|/r).

Then, with normalized angular measure,

 ||U(rw) B(w)||_2^2 >= E M^2 exp(-2(D_G+epsilon_P)).             (1)

Proof. p=|B|^2/E has integral one; its Fourier coefficients at l are C_l/E, at -l their conjugates, and vanish for |l|>N. Since G(0)=0 and the weighted coefficient of G at l is h_l/l, the integral of p Re G(rw) equals -D_G exactly. Absolute convergence justifies coefficient extraction. Factoring P gives
 log|U(rw)|=log M+Re G(rw)+2 sum_alpha log|1-(alpha/r)w^(-1)|.
The last term is bounded below by -epsilon_P. More sharply one may replace D_G+epsilon_P in (1) by
 D_G+(2/E) Re sum_{l=1}^N (sum_alpha (conjugate(alpha)/r)^l) conjugate(C_l)/l,
by expanding log(1-z) for |z|<1 and extracting the finite Fourier coefficients. To prove the needed weighted Jensen step directly, put A0=integral p|U(rw)|^2>0 and integrate log(|U|^2/A0)<=|U|^2/A0-1 against p. This gives log A0>=2 integral p log|U|; multiplying the exponentiated inequality by E proves (1). U has no zeros on this circle, so logs are bounded. P=1 gives M=1 and epsilon_P=0. No lower bound on min|U_d| occurs; the lower estimate uses the full symbol.

## 2. Disjoint upper budget: only low-mode transport on forbidden rows

For 0<=d<=N, I=[N+d,2N], let
 L=sum_{i<=d}|u_i|, e=sum_{i>d}|u_i|, J0^2=sum_{0<=i<N}|h_i|^2,
 K=|A intersect I|, W=E/max_B |h_j|^2.
These quantities are finite by absolute Taylor convergence; L>=1.

Set c=u*h_B. On n in I outside A, (u*h)_n=0. Every omitted input of h_B must have index <N since n<=2N and i>=0. If n-i<N then i>d since n>=N+d. Thus
 c_n=-(u_{>d}*h_{<N})_n.
Their l2 norm is <=e J0 by the triangle inequality for translates. On the complement of these forbidden rows, u_{<=d}*h_B is supported on at most K+2d rows and each is bounded by L max_B|h|. The remaining u_{>d}*h_B has l2 norm <=e sqrt(E) on all rows, including the infinite tail past 2N+d. The inequality follows first for finite convolution and then by convergence in l2 since the tail l1 norm tends to zero. The row sets are disjoint. Parseval, obtained by integrating the absolutely convergent product series, gives

 ||U(rw)B(w)||_2^2 <= e^2 J0^2+(sqrt(K+2d)L max_B|h|+e sqrt(E))^2.    (2)

Together (1),(2), after division by E L^2, yield

 (M/L)^2 exp(-2(D_G+epsilon_P))
 <= (e/L)^2 J0^2/E+(sqrt((K+2d)/W)+e/L)^2.                          (3)

The exact signed statistic on the left involves h_l and the autocorrelation of the same band; its index cutoff is 2N. All Taylor tail inputs are actual. No independence, near-root lower bound, or finite-jet approximation is assumed.

For a hypothetical Fabry finite-fiber F, at any sequence r_j->infinity, N_j->infinity with d_j=o(N_j), W>=c N_j, e/L->0, eJ0/(L sqrt(E))->0 and L/M bounded, (3) forces D_G->+infinity since K=o(N) and epsilon_P->0. Explicitly, if RHS=R>0 then D_G>=log(M/L)-(log R)/2-epsilon_P. R=0 is impossible. This supplies a new, phase-sensitive necessary condition even at exact section roots. Neither existence of such bands nor bounded self-coherence has been proved.

## 3. Adversarial locked entire jets

For N>=2 choose r=1-1/(N+1)^2 and F_T(z)=exp(sum_{l=1}^T (-1)^(l+1)z^l/l), T>=2N+1 arbitrary. It is zero-free entire and agrees with 1+z through T by the log series. P=1,d=1,K=0, h_j=(-1)^(j+1)r^j for j<=2N. Here E=sum_{j=N}^{2N}r^(2j), W>= (N+1)r^(2N), and J0^2/E<= N/((N+1)r^(4N)). Exact extraction gives
 D_G=sum_{l=1}^N (r^(2l)/l) [sum_{j=N}^{2N-l}r^(2j)]/E,
 r^(6N)(H_N-N/(N+1)) <= D_G <= H_N,
where H_N=sum_{l=1}^N 1/l. The lower bound uses r^(4N) per numerator term, r^(2N) for r^(2l), E<=N+1; upper uses the numerator as a subsum of E. Bernoulli gives r^(6N)>=1-6N/(N+1)^2, and integral comparison gives D_G=log N+O(1).

At this fixed r<1 let A_T be the omitted tail of log(1+z). Its weighted l1 norm is <=r^(T+1)/((T+1)(1-r)). By convolution norm and the exponential series,
 ||F_T-(1+z)||_1(r) <= (1+r)(exp(||A_T||_1(r))-1).
Since the jets match, this is the tail e, which can be made <=N^(-2). Thus favorable W, tail, d/N, L/M and K/N hold, but D_G grows logarithmically. The old m=1-r=(N+1)^(-2); new full-symbol lower factor exp(-D_G)>=exp(-1)/N, an order-N gain. Yet this does not close (3). The functions vary and r approaches 1, not infinity; not a counterexample to the moving-radius same-function goal, and not a Fabry counterexample. It rules out uniform bounded self-coherence from local sparsity and favorable transport alone.

## 4. Verification and residual

Exact Gaussian-integer checker exercises forbidden-row identities, disjoint square budget with taxicab l1 upper bounds, signed cubic extraction, and rational binomial bounds. It does not verify analytic passages. Two Lean finite-core candidates for low-mode transport and scalar disjoint budget; local Lean/lake absent; strict exact-head CI and named transitive audit configured. No kernel certification until observed.

Next: bound the negative signed cubic coefficient correlation at moving radii using global upper support sparsity, or prove high self-coherence forces repair support of positive density at another scale. Need simultaneous W, relative tail and M/L control as well. No submission or solved-status change.

Executed checker counts: {"fixtures":600,"forbidden":1298,"lowTransport":4124,"square":1200,"cubic":6954,"binomial":20}.
