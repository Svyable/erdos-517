# Local Jensen repair budget and exponentially long escape cascades

2026-12-12. WRITTEN supporting theorem and obstruction; neither is a resolution of unrestricted #517. Finite exact regression and Lean algebra candidates are separate from the analytic argument.

## Scan, specification and dependencies

Pinned research base 5cf834053745f20239324e5d5ca9f10b33d66ce3; canonical formal-conjectures main AGENTS.md blob 0e9ed03d43828254182649b4f99e02c3832305dd; unrestricted source FormalConjectures/ErdosProblems/517.lean blob 41f277cb76d31a525d257cbb79e27149207ec11a. Full target: strict increasing n_k with n_k/k→∞, a_k nonzero, entire series sum at each z, every complex fiber infinite. Backwards: finite fiber → F=P exp G (remove initial monomial and scalar) → prove a nonpolynomial normalized F has positive upper Taylor-support density. Last implication open.

Read own main README, Challenge, research/RANK-TRUNCATION-517.md, BOREL-RESIDUE-RIGIDITY.md, RECIPROCAL-REFLECTION-DEFECT.md, DYADIC-ANNULUS-WALL.md, mahler-fejer-root-escape/PROOF.md, barrier/block-decay notes, existing Mahler and Biernacki Lean sources, recent own PRs #38–50, and exact #50 proof. #50's previous sharpness wall permits isolated sparse sections. Main's dyadic wall permits arbitrarily long doubling cascades but holds the radius constant within each cascade. The local escape bound below is a refinement of the existing single-coefficient elimination estimate, not a new proof of that estimate. It retains the cost of only the actual supported repairs above a moving tag. The second construction tests whether genuine multiplicative radius escape can nevertheless happen through a long sparse interval. No external search or Borel/GRH theorem used.

Reuse the in-repository polynomial Mahler contraction: Erdos517/MahlerDerivativeSharp.lean (blob 25f220e7e3ce00dabbc07c5cfffbc4fc98d8b0d3), mahlerMeasure_derivative_le_sharp; Erdos517/Biernacki.lean, elimination_contraction; Erdos517/Mahler.lean (blob 0e66a07f49c4268661c96dc8bd820653d5b8116a), mahlerMeasure_ge_of_contraction. We derive the moving-tag inequality, entropy estimate, adaptive cutoff, and packet construction below. The new analytic theorem has not been replayed in Lean.

## 1. Local repair cost (written)

Normalize a_0=1. Write T_M(z)=sum_{j<=M} a_j z^j, S={j>0:a_j≠0}, k(t)=#(S∩[1,t]), and take an actual supported tag n≥1 with M≥n. Define

    R_n=|a_n|^(-1/n),
    C(n,M)=sum_{j in S, n<j<=M} log(j/(j-n)),
    delta(n,M)=max_{n<=t<=M, t integer} k(t)/t,
    J_M(r)=sum_{alpha:T_M(alpha)=0} log^+(r/|alpha|).

Roots have multiplicities. The root formula makes J_M(r)=log Mahler(T_M(r·)). No approximation to the entire function is used in this finite step.

For each current largest exponent j>n, replace Q by Q-zQ'/j. Reflection at degree j turns this into the derivative of the reversed polynomial divided by j, with a second reflection at degree j-1. Reflection at a bound on degree and multiplication by a monomial preserve Mahler measure. The repository's sharp derivative inequality therefore makes the operation Mahler-nonincreasing. It kills exactly the top support point and multiplies each surviving coefficient at exponent i by 1-i/j. After all actual support points above n have been eliminated, the final leading coefficient is a_n r^n prod_{j>n}(1-n/j). The measure is at least its absolute value by the root formula. Hence

    J_M(r) >= n log(r/R_n) - C(n,M).                        (1)

This holds at every positive r, including boundary roots. For D=0 and a section with no roots inside r, one can also get (1) with J_M=0 without Mahler contraction: reflection puts all roots in the closed reciprocal disk, differentiation preserves that disk by Gauss–Lucas (outside the disk, Re(z/(z-alpha))>0 for every root alpha, hence zQ'/Q≠0), and reflection back leaves all surviving roots outside r. The final product of root moduli gives the same coefficient inequality.

For any real B>1, split C at Bn. The near part has L<=B delta n terms (if M<Bn use k(M)). Ordered near exponents satisfy j_s>=n+s, so the product of their factors (j_s-n)/j_s is at least prod_{s=1}^L s/(n+s)=1/binom(n+L,L). Put

    f(x)=(1+x)log(1+x)-x log x (x>0), f(0)=0.

The binomial theorem with p=L/(n+L) gives binom(n+L,L) p^L(1-p)^n<=1; the L=0 case is exact. Thus the near part divided by n is <=f(L/n)<=f(B delta), since f'(x)=log(1+1/x)>0.

For j>Bn, integrating (1-u)^(-1) from 0 to n/j gives

    -log(1-n/j)/n <= 1/(j-n) <= B/((B-1)j).

Write A(t)=#(S∩(Bn,t]); for Bn<=t<=M it is <=delta t (integer prefix bound extends to real t by floor). If M>Bn, exact summation of 1/j=1/M+integral_j^M dt/t^2 gives

    sum_{j in S,Bn<j<=M} 1/j
      = A(M)/M + integral_{Bn}^M A(t)/t^2 dt
      <= delta (1+log(M/(Bn))).

If M<=Bn the far part is zero. Consequently, uniformly in M and n,

    C(n,M)/n <= f(B delta) + (B/(B-1)) delta (1+log(M/n)).

For 0<delta<1 choose B=1/sqrt(delta). The following explicit adaptive bound is the new budget:

    C(n,M)/n <= f(sqrt(delta)) + delta/(1-sqrt(delta)) (1+log(M/n)).  (2)

No replacement of upper density by a cofinal lower density is made; delta uses every intermediate cutoff. In particular, for bounded M/n and delta→0, J_M(lambda R_n) >= n(log lambda-o(1)) for every fixed lambda>1. This is a linear Jensen-depth obstruction, not merely the existence of an extra root.

## 2. Finite-zero correction and sharp lag

For any normalized entire F (including F=P exp G), choose d in (0,1) so sum_{j>=1}|a_j|d^j<1. All its Taylor sections have no roots on or inside d. If T_M has at most D roots strictly inside r>=d, then J_M(r)<=D log(r/d). For n>D define the corrected tagged radius

    rho_{n,D}=(d^(-D)/|a_n|)^(1/(n-D)).

By (1),

    (n-D) log(r/rho_{n,D}) <= C(n,M).

Combining with (2) gives, for any lambda>1 and r>=lambda rho_{n,D},

    delta log(M/n) >= (1-sqrt(delta))[(1-D/n)log lambda-f(sqrt(delta))]-delta.  (3)

For sequences n→∞, delta(n,M)→0 and fixed D, liminf delta log(M/n)>=log lambda. A hypothetical Fabry finite-fiber function must therefore take a supermultiplicative degree lag for every such root-escape event. For example, if delta is O(1/log n) the required M/n is at least a positive power of n. For bounded M/n this proves a positive density rebound under the stated radius-separation hypothesis. The hypothesis itself is not established from Fabry and finite fibers. For any fixed tag, finite-fiber convergence eventually supplies M with at most D roots inside a chosen radius avoiding the finite zero set, by uniform convergence and Rouche, but not a bound on M/n. This is the decisive remaining wall.

The leading coefficient 1 of log lambda in the limiting lag is optimal for finite data. Set w=(z/R)^n and T_{qn}=(1+w/q)^q for integer q>=1, with initial exact tag a_n=R^-n. The support above zero is {n,2n,...,qn}, so delta=1/n. Its roots all have modulus r=R q^(1/n). Telescoping gives prod_{k=2}^q (1-1/k)=1/q, C=log q, J_{qn}(r)=0, and

    delta log(M/n) = log(r/R_n).

Choose q=ceil(lambda^n), n→∞. Equality holds before taking the limit. Each polynomial jet through qn is an exact jet of a zero-free entire exp(truncated formal log T_{qn}); the germ log exists at zero and exponentiation preserves the jet. These are varying entire extensions (for n>1 first derivative zero), not one Fabry counterexample.

## 3. Single-function sparse escape cascades (written)

Fix lambda>1, integer L>lambda, arbitrarily large finite integers K_j>=0, and eps_j>0→0. There is ONE zero-free transcendental entire F with F(0)=F'(0)=1, intervals of integer cutoffs [n_j,B_j], and K_j+1 exact Taylor sections within each interval, such that:
* k(t)/t<=eps_j for every t in [n_j,B_j];
* the smallest root modulus increases by at least lambda at each successive section within that interval;
* all but at most m_j roots of each section lie in an annulus of logarithmic width log(32)/n_j, with m_j/n_j→0;
* every root of these sections escapes as j→∞;
* upper support density is 1, not 0.

The degree ratios between successive sections grow exponentially in n_j. Thus actual strict escape, rather than constant-radius doubling alone, is compatible with arbitrarily sparse finite intervals; it cannot be converted to a bounded-cutoff-lag hypothesis.

First, E_q(w)=sum_{l=0}^q w^l/l! for q>=1 has every root at q/16<|w|<2q. For |w|<=q/16 the relative tail of exp w is at most

    e^(q/16) (q/16)^(q+1)/(q+1)! * 16/15
      <= 3^q (3/16)^(q+1) * 16/15 < 1.

Here factorial k! >= (k/e)^k follows from integrating log t on [1,k], and e<3 follows from its series. The first inequality uses the geometric tail and |exp w|>=exp(-|w|). On |w|=2q the sum of lower terms divided by the leading term is <=sum_{h=1}^q (1/2)^h<1, so all q roots are inside by Rouche. Their product modulus is q!, giving smallest modulus <=(q!)^(1/q)<=q. For q=1 the single root has modulus exactly 1.

Start Q_0=z, B_0=1. At stage j, Q_{j-1} is a polynomial of degree <=B_{j-1} with its jet through B_{j-1} locked. Let H=exp Q_{j-1}; choose R=R_j>max(4j,2R_{j-1},2). Put K=K_j and choose eta=2^(-j-9). On the closed disk of radius 2 R L^K, choose a Taylor section of H of degree m>B_{j-1} approximating H with relative error <eta/2. Perturb zero coefficients in the new block B_{j-1}+1..m to tiny positive values so all are nonzero and the relative error is <eta. This uses the positive minimum of |H| on that disk, finitely many perturbations, and uniform Taylor convergence. Require (m-B_{j-1})/(m+1)>1-2^-j; choose m large before perturbation. Denote the resulting polynomial by A. Its constant is 1, its first derivative is 1, it matches the locked jet, and it has no roots on the disk.

Choose n>m with 2(m+1)/n<=eps_j, 2^(1-n)<=eta, and L/16^(1/n)>=lambda. Increase n further to ensure m/n<=1/j. Set w=(z/R)^n, q_i=L^(i n) for i=0,...,K, and T_i=A E_{q_i}(w). Because n>m, the shifted blocks of A do not overlap; all T_i are exact Taylor prefixes of T_K through d_i=n q_i+m. The support bound at every t in [n,d_K] is k(t)<= (m+1)(floor(t/n)+1)<=2(m+1)t/n. This counts actual coefficients, not power-sum support. Each T_i has n q_i lifted packet roots in

    R (q_i/16)^(1/n)<|z|<R (2q_i)^(1/n),

and its other m roots are those of A, outside 2 R L^K. Its smallest root modulus r_i is the packet minimum, with R L^i/16^(1/n)<r_i<=R L^i and r_0=R. Therefore r_i/r_{i-1}>=L/16^(1/n)>=lambda. The packet width bound and the outlier fraction follow directly. The exact degree ratios are (n L^(in)+m)/(n L^((i-1)n)+m), asymptotic to L^n uniformly in i>=1 as m/n→0; we make no bounded-ratio claim.

Let B_j=d_K. On |z|<=R/2, |E_{q_K}(w)-1|<=2^(1-n)<=eta, and |A/H-1|<eta. Hence |T_K/H-1|<3eta and the convergent log(1+u) gives a normalized logarithmic correction of sup norm <=6eta there. Its jet through B_{j-1} vanishes by exact prior agreement. Define Q_j as the Taylor truncation of Q_{j-1}+log(T_K/H) through B_j. By the Cauchy coefficient estimates and R/2>2j, sup_{|z|<=j}|Q_j-Q_{j-1}|<=12eta. The sum is finite on each fixed compact disk, hence the limit G is entire by the Cauchy integral formula. Every locked coefficient is preserved in the limit by that formula. Thus F=exp G realizes all the exact sections. Infinitely many inserted supported tags n_j (a_{n_j}=R_j^-n_j) make it transcendental; the normalized first jet stays 1. At the dense repair cutoffs m, support fraction >=(m-B_{j-1})/(m+1)→1, proving upper density one. At the sparse intervals the bound is exact and preserved. All roots escape as j increases because r_0=R_j→∞ and subsequent radii increase. This establishes the claimed infinite construction, but NOT an all-cutoff zero-density counterexample.

## 4. Verification and residual

Local Python and Python -O both passed: 4608 near masks, 2534 far summation certificates, 78 entropy bounds, 56 exact sharp packets, 24 nested jets, 40 radial estimates, empty-tail and perturbation checks. All arithmetic is rational/integer. Checker blob 18a7e124a8dcf3efe7d6c14b0fead43a10aea170. The first run found a Python empty-sum integer division bug in the log-jet checker (float instead of Fraction); repaired using an explicit Fraction zero, then reran both modes successfully. Tests are finite algebra and sufficient bounds, not verification of the analytic limits. Lean algebra candidates and strict named axiom audit are in this branch; local Lean/Lake absent. Dedicated exact-head CI must pass before merge. No change to source theorem or Palomar status. No claim of historical priority.

Bridge ledger: reflection and exact product transport are rederived from repository contraction; density envelope is deterministic, no independence. The finite-zero correction is explicit; entire compact convergence is proved for the adversary. No GRH assumptions, Borel independence or external claims. #50's exact-head Verify Lean proof and dedicated annular budget workflows were observed successful; this does not certify the new proof or the prior written analytic argument.

Residual, highest leverage: show that a single F=P exp G with zero upper Taylor support density has sufficiently fast root escape at some supported tag (e.g. delta(n,M) log(M/n)<log lambda while T_M has at most D roots inside lambda rho_{n,D}), or derive a coupled inequality on the actual intervening repair coefficients that contradicts (3). The cascade shows that sparse finite intervals alone, even with arbitrarily many strict multiplicative escapes, do not force the required degree lag upper bound. Full unrestricted #517 remains open.
