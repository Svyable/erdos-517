# Convex gap-path repair budget for the actual entire series

2026-12-19 (Chicago). **WRITTEN supporting theorem; unrestricted #517 remains open.**

## Scan, spec, gap ledger

Canonical AGENTS.md main blob 19f84f57875843da5acdab4b03d264e073ba605c; exact FC 517.lean main blob 41f277cb76d31a525d257cbb79e27149207ec11a. Main base 7fc62508983f3710b4a150b4ac5e51ad5965a3ca. Read own README, latest PR inventory, #133 full note and scoped own PR searches for repair, Wronskian, Mahler, cluster, commutator and paths. #133 head 7489ed320b3712328d3baf89807baa26176cd29c: both exact-head workflows completed successfully, not analytic certification. No outside research or GRH premise.

Exact apex: for HasFabryGaps n, all a_k nonzero and HasSum (a_k z^(n_k)) (f z) for every complex z, every fiber of f is infinite. A finite fiber gives F=f-w=P exp G by dividing out its finite zeros with multiplicity, integrating the entire logarithmic derivative of the zero-free quotient, and absorbing a constant. Subtracting a value or removing an initial monomial preserves zero upper Taylor support density and nonpolynomiality. Conversely a nonpolynomial finite-zero entire series with zero upper support density enumerates a Fabry sequence and falsifies the apex at zero.

Ranked gaps: (1) exclude a fixed globally upper-sparse F=P exp G; (2) charge nonlocal coefficient repair across the rapid degree jumps not controlled by #132-133 median movement; (3) quantify which actual gaps a logarithmic-derivative recurrence must traverse, without treating coefficient cancellations as independent. This note discharges (3) as a necessary inequality, not (2). The path argument differs from #46's fixed-section backwards recurrence and #51's Mahler elimination: it uses the actual entire log symbol, all actual support gaps, and an independently optimized convex decay cost per gap.

## Theorem

Remove the initial monomial if necessary so P(0) != 0. Write F=sum a_n z^n, H=zG', D=z d/dz. Fix r>0 and integer C>=0. Put b_n=|a_n|r^n, L=sum_(n<=C)b_n, k=#{n<=C:a_n!=0}, n_0=max(supp F intersect [0,C]); enumerate the successive actual support above C as n_1,n_2,... . Set

    V_j = (|P_j| + |[z^j](P H)|/(C+1)) r^j / |P_0|, j>=1.
    K(t)=sup_(j>=1) V_j exp(t j), t>=0; K=K(0).
    c(x)=sup_(t>=0) {t x-log(K(t)/K)}, x>=0.
    B_i=sum_(s=1..i)c(n_s-n_(s-1)).

K(t) is finite for every finite t by Cauchy on a strictly larger circle for the entire PH. K>0 unless P and G are constant, excluded here. Infinite c is allowed, with exp(-infinity)=0. Then

    b_(n_i) <= L K (1+K)^(i-1) exp(-B_i).                  (1)

In particular if the actual band n_j,...,n_I has energy at least eta>0 times E_low=sum_(n<=C)b_n^2, then

    2 B_j <= 2(I-1)log(1+K)
             + log(k K^2 (I-j+1)/eta).                     (2)

This charges the cumulative gaps of the SAME actual support before the energy-bearing band. Each gap can use a different optimizing radius. There is no common-radius requirement for c, no assumed independence and no lower-density substitution.

## Proof

Exact entire identity P D F=(D P+P H)F gives at degree n>=1

    n P_0 a_n = sum_(j=1..n) [(2j-n)P_j+(PH)_j] a_(n-j).

The sign and the factor 2j-n matter; since 1<=j<=n, |2j-n|<=n. For n>C, therefore,

    b_n <= sum_(m<n, a_m!=0) V_(n-m)b_m.                  (3)

All coefficient sums here are finite, from the true entire identity, not a polynomial log surrogate. The finite zeros are retained exactly in P.

The function c is a supremum of affine nondecreasing functions, is nonnegative (t=0), convex, and c(0)=0 since K(t)>=K. For x,y>=0 finite convexity gives c(x)<=x/(x+y)c(x+y) and c(y)<=y/(x+y)c(x+y), so c(x+y)>=c(x)+c(y); the infinite case is immediate in the extended order. Also V_j<=K exp(-c(j)) directly from each t inequality.

Expand (3) recursively until a supported index m<=C is reached. Every path is strictly increasing from m to n_i with internal vertices an arbitrary subset of n_1,...,n_(i-1); no infinite expansion or cycles. Each path edge spans a consecutive collection of actual support gaps. Superadditivity and monotonicity imply the sum of its edge costs is at least B_i: the first edge starts at m<=n_0 and the path covers every gap from n_0 to n_i exactly once. A path with l internal vertices has l+1 edge factors, bounded by K^(l+1) exp(-B_i). Sum over subsets and prefix start weights to get L K(1+K)^(i-1) exp(-B_i). If any gap cost is infinite then all such paths have a zero edge weight and the same result holds. This proves (1). Since B_i is nondecreasing, sum squared bounds over i=j,...,I, use L^2<=k E_low and cancel E_low>0 to obtain (2).

A useful explicit alternative needs no optimization: for any d>=0 and q>=1 choose K_dq=sup_j V_j q^max(0,j-d). The same proof with c(x)=log(q) max(0,x-d) proves (1)-(2) with these replacements. This charges all excess gap lengths, not only the longest gap. Taking several convex costs and their pointwise maximum is valid if the same K bounds V_j exp(c(j)) for each; their supremum is convex and nondecreasing.

## Adversaries and scope

For F=exp(beta z^p), beta!=0, P=1, V_j vanishes except at p. Then K(t)=K exp(pt), c(x)=0 for x<=p and infinity for x>p. Every gap is exactly p, so the budget correctly cannot force a repair charge despite arbitrarily small positive support density 1/p. This is a family, not one globally density-zero entire function.

For F_H=exp(sum_(j=1..H)(-1)^(j+1)z^j/j), H>=2, the fixed jet is 1+z through H, followed by a nonzero coefficient (-1)^(H+1)/(H+1) at H+1. The gap length H is real, but the log derivative contains coefficients of magnitude one through H. At r=1 and C=1 the exact optimized cost c(H) is zero since the highest frequency attains K(t) for all t. Therefore arbitrary finite blank windows alone do not force a positive charge. The function is zero-free entire, not a counterexample to the unrestricted problem.

The next exact gap is to extract, for one globally sparse candidate, energy-bearing bands whose cumulative optimized cost beats the right side of (2). Upper sparsity implies average gaps diverge, but the actual symbol may move to high frequencies at the same time, making c vanish on those gaps. Neither global sparsity alone nor #132's polylogarithmic bandwidth shows the needed domination, and #133 already obstructs radial-movement-only extraction. Do not replace c by a fixed positive cost without proving this joint inequality. This is a nonlocal repair instrument, not a certified reduction or a resolution.

## Replay

python3 check.py: 45,355 exact rational assertions passed locally, including signed P, mixed signed polynomial logs, lattice and zero-coefficient fixtures, finite-root recurrence and hinge path inequality. These tests are finite controls, not analytic proof. Lean/Lake not in local PATH; no new Lean declaration, transitive axiom audit or kernel certification. Existing main toolchain v4.35.0-rc2. No external submission, priority claim or merge.
