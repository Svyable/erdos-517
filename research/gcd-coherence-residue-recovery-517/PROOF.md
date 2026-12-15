# Joint residue recovery and shared-divisor Fourier coherence

2026-12-15. **WRITTEN finite theorem with an exact arithmetic regression; written analytic application to the existing centered-residue inequality. Unrestricted Erdős 517 remains open.** No claim of novelty or kernel certification.

## Scan and exact target

Canonical Svyable/formal-conjectures AGENTS.md on main read first (blob 19f84f57875843da5acdab4b03d264e073ba605c). Pinned source FormalConjectures/ErdosProblems/517.lean blob 41f277cb76d31a525d257cbb79e27149207ec11a; own Erdos517/Defs.lean blob 63197edf79ccb63958dc8e5515a92b76c4de302f, own main 63694ece9ec11d2afb2df712e711b5bdfb64c859. Own root AGENTS.md returned 404. Read README, NOTES, recent PR inventory through #126 and the residue, curvature, recurrence and Hankel inventories; read #126 proof at e347882b8b75a6462faa074a5faaf836eb3e8e76 in full. Both workflows at that exact head passed. This is not analytic certification of #126.

Apex: StrictMono n, n_k/k -> infinity, every a_k nonzero, and HasSum (a_k z^(n_k)) (f z) for every complex z imply every complex fiber is infinite. The written reduction is to exclude nonpolynomial F=P exp G (P nonzero polynomial, G entire) with global zero upper Taylor-support density. Subtract a finite-fiber value, factor its finitely many zeros with multiplicities, and integrate the entire logarithmic derivative of the zero-free quotient; exponentiation recovers it up to a constant. Normal convergence of the original series on a smaller disk follows from bounded summands on a larger disk and n_k>=k. The inverse translation enumerates the infinite support in increasing order; changing the constant affects at most one index. No new Lean verification of the translation.

Backward gaps before attack:
1. Force positive upper support density of the SAME entire F, or construct a genuine counterexample.
2. #126: at a given harmonic p with amplitude A_p, each occupied residual lane of small centered curvature and center O(A_p) pays at least A_p/40 actual supported indices. Its single-modulus conclusion requires a positive fraction of good lanes at one modulus.
3. Selected gap: can weak good-lane marginals from many different active p be combined at ONE actual prefix without independence? Need exact CRT intersection and reduced-frequency coherence, not summing counts with uncontrolled multiplicity.
4. Residual: obtain enough good lanes jointly and control shared-divisor Fourier coherence under global upper sparsity, or exploit its forced divergence via the analytic log / nested power-sum constraints.

This attack uses character orthogonality, shared second moments, and arithmetic transport only; no GRH theorem or outside research.

## 1. Finite joint witness theorem

Let P>=1 be an integer (here P denotes a modulus scale, not the polynomial divisor). Choose distinct moduli p in [P,2P]. For each choose a nonempty set R_p of residue classes, Q_p=|R_p|, and set

    q_p=Q_p/p,  f_p(n)=1_{n mod p in R_p}/q_p.

Take nonnegative weights lambda_p with sum 1, and w=sum lambda_p f_p. Let L be the lcm of the chosen moduli and E_per the uniform average over [0,L). Then E_per w=1. For S any subset of [0,N), N a positive integer, let delta=|S|/N and

    beta=(1/N) sum_(n in S) w(n),
    V=E_per (w-1)^2.

The finite witness inequality is

    beta^2 <= delta (1+4 P^2/N) (1+V).                 (1)

No requirement on |S|, no random residues or moduli, and no analytic premise is used.

For p,q let g=gcd(p,q) and C_p(b)=#{a in R_p:a=b mod g}. Each compatible pair of residues (a,b) determines exactly one class modulo lcm(p,q). Indeed the equation a+pu=b+qv is solvable iff g divides b-a, by Bezout, and its solution class is unique modulo pq/g. Hence

    E_per f_p f_q = g/(Q_p Q_q) sum_(b mod g) C_p(b) C_q(b).    (2)

Each class modulo lcm(p,q) has at most N/lcm(p,q)+1 representatives in [0,N). The coefficients of w^2 as a sum of these pair indicators are all nonnegative. Thus the interval second moment is at most (1+4P^2/N) E_per w^2. Cauchy-Schwarz on S proves (1). This also covers finite cutoffs that are not multiples of L, including N<L. No assumption that p and q are coprime.

## 2. Exact frequency localization

Define

    B=sum_p lambda_p^2 (1/q_p-1).

Expand f_p on the finite cyclic group of order p; the coefficient at h/p is (1/Q_p) sum_(a in R_p) exp(-2pi i h a/p). The geometric sum proves exact orthogonality on [0,L), so the squared norm of the nonconstant coefficients of f_p is 1/q_p-1. Regroup all characters by their unique reduced fraction h/d in (0,1), gcd(h,d)=1. Write

    V_d=sum_(1<=h<d, gcd(h,d)=1)
              |sum_(p:d|p) lambda_p fhat_p(h p/d)|^2
    V=sum_(2<=d<=2P) V_d.

For every integer D>=2,

    sum_(d>=D) V_d <= (1+floor(P/D)) B.                 (3)

For each reduced frequency, Cauchy-Schwarz costs only the number of moduli divisible by d; an interval of length P contains at most 1+floor(P/d) multiples. Sum over the unique reduced fractions and use Parseval on each p. This includes the diagonal contribution, and does not posit independent or incoherent phases. In particular for pairwise coprime moduli, V=B exactly, since no nonconstant character can occur in two different moduli.

Combining (1) and (3), for delta>0,

    sum_(2<=d<D) V_d >= beta^2/[delta(1+4P^2/N)]
                         -1-(1+floor(P/D))B.           (4)

This locates the necessary coherence, not just the failure of a mean-square estimate. The left side is a positive Fourier energy of shared divisors; it need not be concentrated in a single d.

A convenient weight choice is lambda_p=q_p/M where M=sum q_p. Then B=(M-sum q_p^2)/M^2<=1/M. Thus if M is bounded below, all divergence of V must come from cross-modulus coherence, not the single-modulus variance budget. Set eta=delta(1+4P^2/N). If beta is bounded below by b>0, eta->0, and B is bounded, then for every fixed epsilon>0 the sum over 2<=d<ceil(epsilon P) must diverge as P->infinity. More quantitatively use D=max(2,ceil(8P B eta/b^2)); (4) gives at least 7 b^2/(8 eta)-1-B, since P B/D<=b^2/(8 eta). For B=0 the same inequality is valid (the high-frequency energy is zero). If D=2 the left side is empty and the premises themselves are inconsistent for small eta. Under the stated asymptotic hypotheses D/P->0, so the forced energy lies at subcomparable denominators. No conclusion that a fixed divisor must carry it.

## 3. Application to actual harmonic windows (written)

Use #126's written centered-annular estimate, not a new analytic axiom or an assumption of the conjecture. Its proof is available at the immutable revision above: normalize a lane by its integer secant center, bound the log-modulus mean deficit by strip Poisson transport, compare opposed arcs of exp(c z^p), control both entire tails by Parseval at radii exp(+-pi), and apply the finite exponential recurrence on the actual Laurent truncation. The resulting inequality is log(512) k_a >= (A_p-72 C_a-C0)_+, with K_p=ceil(12 A_p), C0=log(96pi)/2. For A_p>=16, C_a<=A_p/144 it gives k_a>=A_p/40 (since C0<4 and log512<9). This application inherits the written, not kernel-certified, status of that analytic proof.

At ONE physical radius r, let selected harmonics p in [P,2P] have amplitudes A<=A_p=|c_p|r^p<=2A with A>=16. For each p factor F(rz)=exp(c_p r^p z^p) B_p(z) and take the exact residue lanes of B_p. Let R_p consist of any nonempty collection of occupied lanes having integer center ell_a<=L0 A_p and curvature C_a<=A_p/144, for a common fixed L0>=0. Omit moduli with no such lane. Each lane supplies at least A_p/40 actual coefficients of F whose indices are below p(floor(L0 A_p)+ceil(12 A_p)+1).

Use the common prefix length

    N=4P ceil((L0+14) A).

Indeed p<=2P, A_p<=2A, and floor(L0 A_p)+ceil(12 A_p)+1<=(L0+14) A_p. If S is the actual Taylor support in [0,N), every p has sum_(n in S) f_p(n)>=p A/40, regardless of how tiny the original lane amplitudes are. Therefore beta>=P A/(40N)>=1/[160(L0+15)]. Neither the harmonic windows nor their residue classes need be disjoint.

Equations (1)-(4) now apply to the SAME prefix of the SAME F. Along cofinal such configurations, if A>=P, zero upper support density gives eta->0; more generally eta->0 is enough without A>=P. Consequently either M is not bounded below along the configurations, or coherent low-denominator Fourier energy diverges. In particular if selected moduli are pairwise coprime and M>=m0>0, then

    delta >= [160(L0+15)]^(-2) /
               [(1+4P^2/N)(1+1/m0)].

This can use many weak lanes rather than a fixed fraction at any single p. For arbitrary moduli the exact replacement for coprimality is a bounded V, equivalently a bounded weighted compatibility expression (2). This is a sufficient quantitative criterion, not an extraction of these hypotheses from global upper sparsity.

## 4. Sharp obstruction and genuine entire controls

A bounded diagonal budget, even with total mass bounded below, cannot control shared-divisor coherence. Fix integer d>=2, P=d^2, choose p=P,P+d,...,2P and all R_p={0,d,...,p-d}. Then q_p=1/d, M=(d+1)/d, lambda_p=1/(d+1), B=(d-1)/(d+1)<1, and every f_p=d 1_{d|n}. Thus w=d 1_{d|n}, V=d-1; all nonconstant energy is on denominators dividing d. For N a multiple of d take S={n<N:d|n}. Then beta=1, delta=1/d and the underlying Cauchy inequality is exact. This refutes a density floor from total good-lane mass and bounded diagonal variance alone at the abstract witness level.

The same actual support and active modulus family occur for the genuine zero-free entire function

    F_d(z)=exp(z^d + A sum_(p=P,P+d,...,2P) z^p)

at r=1: all coefficients are nonnegative and the exp(z^d) factor makes precisely the multiples of d nonzero. All selected log amplitudes equal A and the raw lane support counts on a common long prefix exceed A/40. The curvature conditions of section 3 are NOT asserted for this family. Each fixed F_d has positive density 1/d, not Fabry gaps. Varying d is not a single counterexample. This tests the proposed marginal-count shortcut on actual entire functions with arbitrarily long initial blank windows.

The concentrated model exp(A z^p) has one good lane, ell=C=0, coefficient-square ratio A^2/(j+1)^2 and density 1/p. Its total mass for the single selected harmonic is only 1/p; it explains why a single active frequency and a good lane cannot meet the aggregate mass condition. #126's late-lane example also remains a valid obstruction to extraction of the centers. No finite jet is treated as proof of infinite support control.

## 5. Certification and residual

The exact checker independently evaluates CRT pair counts, finite-interval inequalities, and primitive-denominator energies via integer conditional averages and divisor subtraction, rather than floating complex exponentials. The latter is justified because averaging over a residue class modulo d projects exactly onto characters of denominator dividing d; the geometric sum proves this identity. Executed counts: 2,074 CRT pairs, 864 finite-interval inequalities, 3,806 spectral checks, 1,728 Cauchy comparisons, and 69 lattice-control assertions. Additional mean, pair-expansion and Parseval assertions ran. Reproduce with node research/gcd-coherence-residue-recovery-517/check.js. This is exact finite regression, not a proof of the unrestricted analytic statement. No Lean declaration, warning-fatal proof build, axiom audit or independent kernel replay for this theorem. Existing analytic theorem #126 is written only.

Next flip (highest leverage): at genuine cofinal active harmonic scales, prove enough occupied low-curvature, bounded-center residue lanes jointly while bounding the low-denominator Fourier energy in (4), or show that the necessarily diverging shared-divisor coherence forces an actual fixed periodicity or recovery density by the exact nested-truncation/logarithmic-derivative equations. A moving shared divisor need not produce a fixed periodicity; this must be proved, not assumed. Sparse active logarithms may also evade the mass premise. No external literature, novelty claim, GRH premise, solved-status change, submission or merge.
