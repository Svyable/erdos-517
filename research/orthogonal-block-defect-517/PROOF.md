# Orthogonal block defect and cyclic second-moment transport

2026-12-20. WRITTEN supporting theorem and obstruction; unrestricted Erdős 517 remains open.

## Scan, exact specification and gap ledger

Canonical Svyable/formal-conjectures AGENTS.md main blob 19f84f57875843da5acdab4b03d264e073ba605c; exact FormalConjectures/ErdosProblems/517.lean main blob 41f277cb76d31a525d257cbb79e27149207ec11a; own main 7fc62508983f3710b4a150b4ac5e51ad5965a3ca. Read own README, latest own PRs, #145 signed-cluster proof at b1498afce8ed28105f18fee41108f61eb34b8a1b, and scoped own Mahler and orthogonality-related PR queries. No external literature search. The checked toolchain pin is Lean v4.35.0-rc2; neither Lean nor Lake is available here.

Exact apex: for every f : C -> C, n : N -> N with HasFabryGaps n, a : N -> C with every a(k) nonzero, and HasSum (a(k)*z^n(k)) (f z) for every z, every fiber {x : C | f x = z} is infinite. If a fiber is finite, F=f-z is transcendental entire with finitely many zeros and zero-upper-density Taylor support. Divide by its finite polynomial zero divisor P; the logarithmic derivative of the remaining zero-free entire function has an entire primitive G, so F=P exp G after a constant normalization. Conversely the enumeration of infinite zero-density Taylor support gives the Fabry condition; changing the constant coefficient does not affect density. This is the existing written reduction, not a new kernel-certified implication.

Backward frontier: (1) exclude one fixed F=P exp G of globally zero upper support density; (2) bound cumulative signed Jensen repairs on cofinal radii including actual tails; (3) in #145, control negative signed exterior-depth difference jointly with angular variance; (4) retain actual block-energy orthogonality on comparable shifted residue grids. This run proves a coupling for (3) and an averaged transport theorem for (4). It also falsifies a constant-coercivity upgrade for the full entire-function block comparison. Remaining (2) requires a same-function estimate, not a uniform finite-horizon assumption.

## Theorem 1: orthogonal block defect coupling at every radius

Fix r>0; absorb r^n into the coefficients and use normalized angular measure. Q is either a nonzero polynomial section or a nonzero entire function; B is a nonzero finite block of its actual coefficients, with k nonzero terms. T=Q-B. Write
    q = ||B||_2^2 / ||Q||_2^2 in (0,1],
    rho = mean |B|^4 / ||B||_2^4 in [1,k],
    E = mean log|Q/B| = J_Q-J_B,
    V = mean (log|Q/B|-E)^2.
All logarithms are defined almost everywhere; root factorization locally at the finitely many circle zeros yields square integrability. For any 0<t<1 put b=q(1-t)^2 and p0=max(b/k,b^2/rho). Then
    [log t-E]_+^2 <= V (1/p0-1).
In particular for t=1/2,
    [-E]_+ <= log 2 + sqrt(V(1/p0-1)).
If T is not identically zero, the signed cluster Jensen loss obeys
    [J_T-J_Q]_+ <= 2 log 2 + (1/2+sqrt(1/p0-1))*sqrt(V).
This replaces the separately unknown negative signed depth in #145 by a joint variance and actual coefficient-concentration charge. No enclosure or independence hypothesis, and Q may be the entire F rather than a finite surrogate. For a finite Q,B with common top degree and leading coefficient, E is exactly the signed difference of exterior root depths as in #145.

Proof: orthogonality of actual disjoint coefficients gives mean Q conjugate(B)=||B||_2^2 and ||Q||_2^2=||B||_2^2+||T||_2^2, also for the full entire function by uniform absolute Taylor convergence on the circle. Set dnu=|B|^2/||B||_2^2 dtheta and Z=Q/B outside the finite zero set. Then E_nu Z=1 and E_nu |Z|^2=1/q. If A={|Z|>=t}, the triangle inequality and Cauchy-Schwarz give
    1 <= t+sqrt(nu(A)/q), hence nu(A)>=b.
The Fourier support bound |B|^2<=k||B||_2^2 and Cauchy-Schwarz in angular measure give nu(A)<=k p and nu(A)^2<=rho p, where p=mean 1_A. Thus p>=p0. The range 1<=rho<=k follows from Cauchy-Schwarz and the same pointwise bound. One can sharpen p0 by using nu(A)<=p+sqrt((rho-1)p(1-p)), the centered second-moment identity. For Y=log|Z|-E with mean zero, if D=log t-E>0, A implies Y>=D. For a>=0, p(D+a)^2<=V+a^2; take a=V/D. This gives p<=V/(V+D^2), including V=0 (then D>0 is impossible). Combine with p>=p0. For the Jensen loss, pointwise log|T/Q|<=log(1+exp(-E-Y))<=log 2+[-E]_++[-Y]_+. Mean[-Y]_+=mean|Y|/2<=sqrt(V)/2. All right sides nonnegative. This proves the claims.

The exact additive-energy observable is
    rho = sum_s |sum_{i+j=s} b_i b_j|^2 / (sum_i |b_i|^2)^2
with b_i the scaled coefficients. This follows by expanding B^2 and angular orthogonality. In particular the signed defect imposes actual weighted additive-energy pressure: if D>0 and V>0, rho>=b^2(1+D^2/V). A support count alone cannot be substituted for rho by a uniform constant.

For a finite-zero entire Q=P exp G, write p_j and b_j^root for reflected root moments of P and B at r. If G(z)=sum g_j z^j, then
    V = (1/2) sum_{j>=1} |g_j r^j+(conj(b_j^root)-conj(p_j))/j|^2.
Indeed the centered log of P (or B) is minus Re sum reflected_moment_j exp(-ij theta)/j; the harmonic log of exp G contributes Re sum g_j r^j exp(ij theta). Square integrability and Fourier orthogonality prove the formula, including boundary roots by L2 contraction of the reflected moments. This ties the negative depth to the actual logarithmic symbol rather than a fitted finite jet.

## Theorem 2: comparable-modulus orthogonality transport

Take finite A,B with degrees at most D, nonzero norms, and support counts k_A,k_B. Define H(theta)=A(e^{i theta}) conjugate(B(e^{i theta})) / (||A||_2 ||B||_2), with Fourier coefficients h_l (|l|<=D). For integer M>=1 and common shift theta, put H_M(theta)=(1/M) sum_{j=0}^{M-1} H(theta+2pi j/M). For integer N>=1,
    (1/(N+1)) sum_{M=N}^{2N} mean |H_M-h_0|^2
      <= floor(D/N) min(k_A,k_B)/(N+1).
Proof: the geometric sum exactly kills all l not divisible by M. Parseval in the *common* shift gives mean |H_M-h_0|^2=sum_{l!=0,M|l}|h_l|^2. Each fixed nonzero l with |l|<=D has at most floor(D/N) such M, by the distinct positive quotients |l|/M. Finally sum|h_l|^2=mean |A B|^2/(||A||_2^2||B||_2^2)<=min(k_A,k_B) by the coefficient Cauchy-Schwarz sup bound. This proof uses no statistical independence between moduli, shifts, coefficients or samples. In particular when D<=cN and k_A,k_B=o(N), the mean square error is o(1). Apply also to A=A and B=B to transport both norms. A union bound gives an exceptional fraction at most the sum of the three mean-square bounds divided by any fixed error threshold squared. For A=Q and B actual block, h_0=sqrt(q).

For an actual entire Q, take its Taylor section A and tail R. The same shifted average of sampled |R|^2 has mean ||R||_2^2 for every M, by a change of variable. Markov and discrete Cauchy-Schwarz therefore transport the full tail whenever its relative L2 norm is small. This is a conditional tail estimate, not a claim that the required degree-comparable cutoffs always exist. In particular small alias error for inner products does not imply small alias error for logs or a bounded rho.

## Obstruction: concentration factor cannot be dropped in the entire block comparison

First an exact additive-energy control: for B=sum_{j=0}^{K-1} z^{u+jh}, rho=(2K^2+1)/(3K) because the convolution has triangular counts 1,2,...,K,...,2,1. Arbitrarily large h gives arbitrarily sparse degree prefixes without reducing rho.

There is also an actual entire-function obstruction to a universal constant C in [-E]_+ <= C(1+sqrt(V)) for the general full-function block comparison of Theorem 1, even q>=1/2. Fix K>=1, let t=L^4 with L an integer increasing to infinity, and define
    F(z)=exp(t sum_{j=1}^K z^j).
Write a_n>=0 for its Taylor coefficients. The p_n=a_n exp(-tK) form a probability law (absolute convergence at 1). Differentiate its generating function at 1: mean mu=t K(K+1)/2 and variance sigma^2=t K(K+1)(2K+1)/6 <= t K^3. This uses only differentiation of the entire series. Let W=L^3 K^3 and H=2 L^2 K^2. Define B to be the actual coefficients with |n-mu|<=W, n>=0. For fixed K and large L this interval has positive lower endpoint. By the elementary second-moment bound, probability outside the H-window is <=1/4, since H^2>=4sigma^2. Consequently
    sum p_n^2 >= 9/(16(2H+1)).
Outside the W-window, sum p_n^2 <= (sum outside p_n)^2 <= sigma^4/W^4 <= 1/(L^4 K^6). Thus q=||B||_2^2/||F||_2^2 ->1 for fixed K as L->infinity.

The W-window contains probability >=1/2, hence a coefficient at least exp(tK)/(2(2W+1)). Remove the initial monomial from B. The resulting polynomial degree is <=2W, and its largest coefficient is at most 2^(2W) times its Mahler measure: expand its linear factors and bound every root factor by max(1,|root|). Therefore
    -E=J_B-J_F >= tK-log(2(2W+1))-2W log 2
because J_F=0. The centered circle log of F has variance t^2 K/2 by Fourier orthogonality. For B the reflected root expansion gives variance <= (2W)^2, since every moment has absolute value <=2W and sum_{j>=1}1/j^2<=2 (integral comparison). A monomial has constant modulus on the unit circle. The triangle inequality in L2 now gives
    sqrt(V)<=t sqrt(K/2)+2W.
Since W/t=K^3/L->0 for fixed K, liminf (-E)/(1+sqrt(V))>=sqrt(2K). Let K increase to disprove the proposed constant. Dilation z->z^h preserves all these angular integrals and block energy fractions, while the actual support is contained in hN, giving arbitrarily long exact blank windows and arbitrarily small density (positive for each fixed h). This is a genuine entire family, not a finite-jet assertion, but NOT one globally density-zero function, and B need not be the last block of a finite Q. It disproves a constant bound for the full-function comparison, not every conceivable nested-polynomial-only bound.

## Certification and next flip

Companion check.cjs uses deterministic BigInt arithmetic: exact cross-correlation and comparable-modulus divisor counts; weighted orthogonal event and one-sided variance inequalities; exact triangular additive energy; explicit variance-window constants. Local tool-runtime replay printed ORTHOGONAL_BLOCK_EXACT_PASS 49252. These are finite regression checks, not proofs of the analytic steps. Dedicated exact-head Node CI configured; Lean/Lake not installed locally, no new Lean declaration, --wfail build or transitive axiom audit. Written proof only; no mathematical priority or full solution claimed.

Next exact gap: on cofinal radii of one fixed hypothetical F, find actual adaptive repair blocks with both controllable weighted additive concentration and small signed log variance, or derive a complementary quantitative cost when the concentration is large. The modulus theorem controls exceptional inner-product grids but cannot silently control the logarithmic singularities on those grids. No external search, GRH hypothesis, submission or third-party contact.
