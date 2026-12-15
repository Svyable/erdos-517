# Moving prime coherence with exact locked Taylor and log jets

2026-12-15. **WRITTEN obstruction to a local-to-global shortcut, not a Fabry counterexample.** Exact finite arithmetic regression; no Lean certification or novelty claim.

## Scan, specification, backward ledger

Read canonical Svyable/formal-conjectures AGENTS.md on main (blob 19f84f57875843da5acdab4b03d264e073ba605c) before research. Source FormalConjectures/ErdosProblems/517.lean blob 41f277cb76d31a525d257cbb79e27149207ec11a; own Erdos517/Defs.lean blob 63197edf79ccb63958dc8e5515a92b76c4de302f; main 63694ece9ec11d2afb2df712e711b5bdfb64c859. Own root AGENTS.md returned 404. Read README, NOTES, 100 recent PR titles through #127, relevant #48/#63/#74/#125/#126 summaries and #127 proof at 69743e0faf0f311da9eebbfbd2763198a9a6cbde. Both #127 exact-head workflows passed. The earlier arithmetic CI does not certify its written analytic application.

Apex unchanged: StrictMono n, n_k/k -> infinity, all a_k nonzero and HasSum (a_k z^(n_k)) (f z) for every complex z imply every complex fiber is infinite. The written target is that every nonpolynomial F=P exp G, with P a nonzero polynomial and G entire, has positive upper Taylor-support density. To connect: subtract the finite-fiber value, divide out its finitely many zeros with multiplicity, and integrate the entire logarithmic derivative of the quotient. The original power series converges normally on smaller disks by bounded summands on a larger disk and n_k>=k. Enumerating infinite Taylor support in increasing order gives the converse; changing the constant alters at most one support index. No new kernel replay of this translation.

Backward ledger: (1) positive upper support density of the SAME F, not lower density; (2) #126 centered curvature / displacement bounds give actual good-lane charges; (3) #127 aggregates raw lane counts with an exact CRT variance obstruction, forced toward subcomparable denominators when eta tends to zero; (4) the claimed escape via fixed periodicity from persistent moving-divisor coherence needs a bridge. Selected target: determine whether exact nested log / inverse-root sums plus genuine cofinal joint active harmonic and raw lane incidence force a fixed divisor or disallow sparse prefixes. This is an obstruction to that proposed bridge without the ALL-cutoff sparsity or the analytic good-lane premise. Unlike #125's single dominant harmonic and #48's inverse-root moment masks, the construction imposes an entire comparable band of exactly equal active log amplitudes AND actual shared-divisor Taylor witness sets of #127 on the same prefix.

## 1. Exact mixed jet prescription with analytic smallness

For a power series u write ||u||_s=sum |u_n| s^n. Absolute convolution gives ||uv||_s<=||u||_s||v||_s; truncating or projecting onto any coefficient subset is contractive. All infinite series below are summed in this norm, so also converge uniformly on the closed disk. If ||v||_s<1, sum the geometric inverse and log(1+v)=sum_{k>=1} (-1)^(k+1)v^k/k; the exponential of the latter equals 1+v by the formal derivative identity and constant term, hence also analytically. These facts use absolutely convergent products.

Let G0 be any polynomial with G0(0)=0 and let R>=1, epsilon>0, L_old>=deg G0. Set E=exp G0. We will construct a polynomial G1 with constant zero, agreeing with G0 in degrees <=L_old, ||G1-G0||_R<epsilon, and a long prescribed Taylor jet of exp G1. In the applications L_old is one less than the previous locked prefix length.

Choose a polynomial T of degree at most L, L>=L_old, matching E through L_old and with EVERY coefficient in (L_old,L] nonzero. Choose L arbitrarily large: the norm tail of E at 2R tends to zero, and each zero coefficient in that finite block may be replaced by an arbitrarily small nonzero number. T(0)=1. Make ||T-E||_(2R) so small that the following holds uniformly for every additional polynomial eta of sufficiently small ||eta||_(2R) and zero constant:
    
    B=T+eta,
    ||log B-G0||_(2R)<epsilon/2,
    ||B^(-1)||_(2R)<=K, ||log B||_(2R)<=H.

Here log B means G0+log(1+exp(-G0)(B-E)), not an independently chosen branch. For example require ||exp(-G0)(B-E)||_(2R)<min(1/2,epsilon/8). The log perturbation is bounded by twice that norm, the inverse by 2||exp(-G0)||_(2R), and H=||G0||_(2R)+epsilon/2 is valid. K,H are fixed before d,N below. Require eta supported above L.

Fix a sufficiently small rho>0 with rho K<1/2,

    rho K^2/(1-rho K)<=1/4,
    rho K/(1-rho K)<epsilon/2.

Choose a prime d>L+1, arbitrarily large (there are arbitrarily large primes, by taking a prime factor of 1 plus a product of all primes below any proposed bound). Put

    P=d^2, A=d^3, r=2R, N=60 P A,
    J={P,P+d,...,2P}.

Here P denotes a modulus scale, not the polynomial divisor in the apex. Let eta have nonzero coefficients at EVERY positive multiple of d below N except J; take all its coefficients small enough to meet the preceding norm bounds. It has no coefficient at any other degree. Since d>L, this does not touch T. Let Pi be coefficient projection onto J, and let v have coefficients v_p=A r^(-p) at p in J and zero elsewhere. Then

    ||v||_R <= (d+1)A 2^(-P),
    ||Pi log B||_R <= H 2^(-P).

Choose d large enough that their sum is at most rho/2 and K 2^(-d)<=1/4. These choices do not depend on N or the number of eta coefficients because their TOTAL norm is chosen small. In particular they can be made before eta is specified.

Seek a polynomial x supported on J with ||x||_R<=rho such that

    Pi log(B+x)=v.

Define the finite-dimensional map on that ball by

    U(x)=v-Pi log B-Pi(log(1+x/B)-x).

If x,y are supported on J, then their differences of indices are multiples of d. The constant coefficient of B^(-1) is 1. Hence

    ||Pi((x-y)(B^(-1)-1))||_R
       <= ||x-y||_R sum_(k>=d) |(B^(-1))_k| R^k
       <= K 2^(-d)||x-y||_R.

This is the key reflection / arithmetic transport: cross-frequency linear leakage pays an exponentially small norm on the smaller disk, uniformly in the number of prescribed harmonics. The nonlinear log remainder is Lipschitz with constant at most rho K^2/(1-rho K). Indeed u=x/B, w=y/B have norms <=rho K, and u^k-w^k=sum_(i=0)^(k-1) u^i(u-w)w^(k-1-i); sum the bounds for k>=2 after dividing by k. Thus U has Lipschitz constant <=1/2; ||U(0)||<=rho/2, so U maps the closed ball into itself. Iterating from zero yields a Cauchy sequence by the geometric bound on successive differences, and its limit x is fixed. This proves the exact equation, not an approximate finite fit. Also the log perturbation norm is at most rho K/(1-rho K)<epsilon/2.

Set G1=trunc_(<N) [log B+log(1+x/B)]. Since deg G0<N,

    ||G1-G0||_R < epsilon,
    exp G1 = B+x mod z^N,
    (G1)_p=A r^(-p) for every p in J.

The exponential identity follows by expanding the discarded log terms, whose orders are >=N. As B+x agrees with E through L_old, the log coefficients agree with G0 there. This also follows directly from the triangular recurrence n a_n=sum_(k=1)^n k g_k a_(n-k), a_0=1, for exp G, obtained by formal differentiation. In particular the solution for x is triangular and rational if the data are rational: each prescribed g_p determines the unique a_p from earlier terms. No external analytic interpolation theorem is used.

The actual locked prefix of exp G1 now has all coefficients in (L_old,L] nonzero, NO coefficient above L and below N outside the multiples of d, and EVERY positive multiple of d below N nonzero except possibly the d+1 indices in J. We do not assert that the selected Taylor coefficients are nonzero; only their log values are fixed. This distinction is important.

## 2. Pass to one entire function, not a sequence of unrelated finite controls

Start with G0=z, locked through degree 1. At stage j apply the preceding lemma with R_j integer tending to infinity (e.g. j+1), epsilon_j=2^(-j), L_old=N_(j-1)-1 (initial N_0=2), choose L_j>=2^j N_(j-1), then choose increasing primes d_j>L_j+1 meeting all displayed estimates. Write P_j,A_j,r_j,N_j for the resulting values. The log G_j is a polynomial of degree <N_j, with constant zero and first coefficient 1, so the lemma applies repeatedly. Later stages preserve the complete log jet through N_j-1, and therefore also the complete Taylor jet of its exponential there.

The norm estimates imply uniform Cauchy convergence on every compact disk (for all sufficiently late stages its radius is <=R_j and sum epsilon_j converges). Equivalently the stabilized coefficient series for G is absolutely summable at every fixed radius by the same norm bound; hence G is entire and exp G is entire and zero-free. This also proves all locked Taylor and log identities hold for the SAME F=exp G, not just for polynomial sections. F(0)=F'(0)=1. Thus if F(zeta z)=F(z) for any root of unity, differentiation at 0 gives zeta=1; likewise a relation F(zeta z)=c F(z) has c=1 by the constant term. The support admits no fixed nontrivial residue lattice. Since G has nonzero coefficients at the increasing prescribed bands, it is not a polynomial. There are infinitely many nonzero Taylor coefficients. Every residue class modulo every fixed modulus is occupied infinitely often because the dense recovery blocks have lengths tending to infinity.

Let S_F(N) count supported indices in [0,N). At the sparse locked cutoffs

    S_F(N_j)/N_j <= 1/d_j+(L_j+1)/N_j <= 1/d_j+d_j/N_j ->0.

At the recovery cutoffs L_j+1,

    S_F(L_j+1)/(L_j+1) >= (L_j-N_(j-1)+1)/(L_j+1) ->1.

Thus the lower density is zero but the UPPER density is one. This is deliberately NOT a Fabry counterexample.

## 3. Exact #127 witness configuration on the actual locked prefix

At the same physical radius r_j, every p in J_j has exactly the common active log amplitude |g_p| r_j^p=A_j>=P_j. For p in J_j let R_p be all residues modulo p divisible by d_j. Use the #127 definitions q_p=|R_p|/p=1/d_j, lambda_p=1/(d_j+1). Every lane a in R_p has at least floor(N_j/p)-(d_j+1)>=30 A_j-(d_j+1)>A_j/40 supported Taylor indices in [0,N_j), because only J_j can create holes among lattice positions. (The constant is nonzero.) Thus these are raw actual Taylor lane witnesses at the common prefix N_j=4P_j(15 A_j), the same numerical cutoff as #127 with L0=1 and integer A_j. This verifies the RAW witness conclusion, not the centered curvature or displacement hypothesis that #126 uses to derive it.

Exactly

    w(n)=d_j 1_(d_j|n), M=(d_j+1)/d_j,
    B=(d_j-1)/(d_j+1), V=d_j-1,
    beta >= 1 - d_j(d_j+1)/N_j ->1.

These follow by direct periodic counting; the beta bound uses at least N_j/d_j-(d_j+1) actual supported multiples. Also eta=delta(1+4P_j^2/N_j)->0 at these cutoffs. Orthogonality on residues modulo d_j gives w_hat(h/d_j)=1 for h=0,...,d_j-1, and zero at other characters on the common period. Since d_j is prime, all nonconstant reduced denominators are exactly d_j, so

    V_(d_j)=d_j-1, and V_d=0 for d>=2, d!=d_j.

In particular every bounded collection of fixed denominators carries exactly zero energy for all sufficiently late j, even though the total diverges. This proves a genuine moving-prime, same-entire-function obstruction to replacing the low-denominator conclusion of #127 by fixed periodicity, using only raw witnesses, exact log bands, and cofinal sparse prefixes. It is not an obstruction to an argument exploiting ALL sufficiently large cutoffs or analytic curvature of the residual lanes; those premises are not asserted. The joint harmonic amplitudes are exact, but no dominance over the rest of G is asserted.

## 4. Actual nested power sums and log-derivative constraints are not bypassed

For the final F let T_m be its ordinary Taylor section through degree m. Constant term is 1. Factor it as product_(i=1)^deg T_m (1-alpha_i z), with repeated inverse roots allowed, or the empty product if constant. Expanding the log at zero gives for each k<=m

    sum_i alpha_i^k = -k g_k.

This is independent of m once m>=k, because T_m and F agree modulo z^(m+1). For k beyond m the equality to g_k is NOT asserted. The section log derivative is the sum of the rational functions -alpha_i/(1-alpha_i z); expanding gives the power-sum sequence and the corresponding Hankel matrices as sums of rank-one geometric outer products, so their rank is at most the actual section degree. Newton's recurrence from T_m' = (log T_m)' T_m holds exactly. For every fixed R, the sections converge uniformly to the nonzero F on |z|<=R; the positive minimum of |F| there implies that all sufficiently late sections are nonzero there. Thus their inverse roots escape to zero uniformly in modulus. This construction respects these constraints of the genuine entire problem, not merely a collection of unrelated log jets.

## 5. Certification and residual

Exact finite check uses factorial-normalized jets a'_n=n!a_n, g'_n=n!g_n at one physical radius. The recurrence is a'_n=sum_(k=1)^n binom(n-1,k-1)g'_k a'_(n-k), a'_0=1. Independently compute section Newton sums s'_n=(n-1)!sum alpha^n from s'_n=-a'_n-sum_(k=1)^(n-1) binom(n-1,k)a'_k s'_(n-k), and compare s'_n=-g'_n. Verify nested lock, scaled prescriptions, lane counts and sample scalar majorants. Executed in the tool JS runtime: 1,407 prescriptions, 1,407 exponential replays, 2,899 nested section moment checks, 34,437 lane counts, 117 witness-budget checks, 69 scalar majorants; additional uncounted assertions on prescribed amplitudes. Reproduce with node research/moving-prime-coherence-locked-jets-517/check.js. The finite check does not establish the infinite construction; the preceding written norm proof supplies the passage to the limit. Local Lean/Lake unavailable; no Lean declaration, warning-fatal proof check, axiom audit or independent kernel replay for this result. This is a written obstruction, not a certified reduction of the apex.

Next flip: the missing bridge must exploit GLOBAL zero upper density or the actual centered curvature/displacement bounds for the raw witnesses (or another genuinely analytic cross-cutoff constraint). It cannot follow from the cofinal raw CRT witness inequalities, exact active-band log amplitudes, nested section power sums, and log-derivative constraints alone, even if every fixed residue is eventually occupied and all inverse roots escape. No external literature search, GRH assumption, external submission, third-party contact, merge, or solved-status change.
