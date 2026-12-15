# Geometric repair-block budget from exact logarithmic linearization

**WRITTEN unconditional necessary inequality, exact rational regression, finite Lean candidate. Not a resolution of unrestricted Erdős #517.**

## Scan, specification and missing-lemma ledger

Read Svyable/formal-conjectures AGENTS.md on main, blob 0e9ed03d43828254182649b4f99e02c3832305dd, and exact unrestricted statement FormalConjectures/ErdosProblems/517.lean, blob 41f277cb76d31a525d257cbb79e27149207ec11a. Own base main 5cf834053745f20239324e5d5ca9f10b33d66ce3; own Challenge.lean blob a8f5f31c4ca8ac8cf3e0569374ecec127e31af83 is the restricted variant. Full target: strictly increasing n, n_k/k -> infinity, every a_k != 0, HasSum at every complex z => every complex fiber infinite. Equivalently, rule out zero upper Taylor-support density for every nonpolynomial P exp G, where P is a nonzero polynomial and G entire. Indeed a finite fiber permits factoring its zeros with multiplicity; the zero-free quotient has an entire logarithm by integrating its logarithmic derivative on C. Removing any initial monomial and scaling by a nonzero constant preserve zero density and give P(0)=1, G(0)=0. Conversely such a nonpolynomial entire function of zero upper support density has a finite zero fiber and its support enumerated increasingly has Fabry gaps. No lower density substitution.

Read main RECIPROCAL-REFLECTION-DEFECT.md, DYADIC-ANNULUS-WALL.md, BOREL-RESIDUE-RIGIDITY.md, ADJACENT-GAP-DENSITY.md, coefficient-tail-obstruction/PROOF.md, RANK-TRUNCATION-517.md, and open PR descriptions through #45. Read #45 proof at 426c3f569784f018ccb8d36ad5596bd3cd4a8edd. Closest lanes: #44 blank-window filtered witness, #45 filtered product perturbation and single-repair cancellation, main thin-annulus and dyadic wall. None of those descriptions states the geometric repair-block inequality below. No global literature or novelty search. In particular no Borel independence, GRH hypothesis, external claimed proof or unmerged theorem is an input here.

Backwards dependency skeleton:
- apex <- finite-fiber factorization and zero upper density rigidity;
- rigidity <- contradiction to a quantitative budget on actual nonzero repair coefficients across the full sequence of cutoffs;
- this cycle: exact linearization on one doubling window -> backward recurrence for a fixed section's logarithmic defect -> exponentially weighted cost of disjoint blank repair blocks;
- missing: uniform control as section degree, leading coefficient, initial defect and weighted radius vary. Fabry gaps alone do not force a long blank interval relative to degree. Need either finer width than the current degree sum or a cross-window propagation with shared constants. These are OPEN, not premises silently assumed.

## Theorem (written): geometric block budget

Normalize F=P exp G, P(0)=1, G(0)=0. Write G=sum_{m>=1} g_m z^m. Let T=sum_{i=0}^d t_i z^i be an exact degree-d Taylor section of F, with t_d != 0 and d>D=deg P>=0. Suppose F agrees with T through M>=d (M=d is permitted and needs no prior gap). All subsequent coefficients may be arbitrary, including nonzero repairs. Set

    w=d+D, L=2d+D+1,
    A=PT, B=P z T', h=T log(T/P)=sum b_m z^m.

The logarithm is the unique analytic germ with value zero at the origin. All arrays have exact coefficients; A_w != 0 and B_w=d A_w. Choose a real radius R>=1 such that

    2L sum_{i=0}^{w-1} (|A_i|+|B_i|) R^i <= |A_w| R^w.       (1)

Such a radius always exists: for example R>=max(1, 2L sum_{i<w}(|A_i|+|B_i|)/|A_w|) suffices because R^{i-w}<=1/R. Define

    beta=max_{d+1<=i<=d+w} |b_i| R^i,
    LT=sum_{i=0}^d |t_i| R^i,
    E=sum_{m=M+1-d}^{2M+1} |g_m|^2 R^(2m),
    J=floor((M+1)/w),
    K=# {m : M<m<=2M+1, [z^m]F != 0}.

Then beta>0 and

    4^max(0,J-K) <= 1 + 3 LT^2 E / beta^2.                    (2)

Equivalently, K>=J-log_4(1+3 LT^2 E/beta^2). More precisely, if I_j=[M+1+jw,M+(j+1)w] for 0<=j<J and Z is the set of j for which every repair coefficient in I_j vanishes, then

    beta^2 sum_{j in Z} 4^j <= LT^2 E.                         (3)

Thus empty late blocks cost exponentially more at the single radius R; no independence or repeated counting of a repair coefficient is used. The bound accounts for arbitrary fixed P and even common roots of T and P.

## Proof

1. **Linearize once, with exact cutoff.** Near zero F/T=1+(F-T)/T. The correction has order at least M+1. Its logarithm is equal to (F-T)/T modulo z^(2M+2), since every higher power has order >=2M+2. By normalization the same logarithm is G-log(T/P). Multiplying by T and taking coefficients gives

       [z^m]F = u_m - b_m,  u_m=[z^m](T G),    M<m<=2M+1.   (4)

   This is an exact formal-jet identity, not an approximation or a claim about values on |z|=R. No assumption that the logarithmic germ extends to that circle.

2. **Nonzero seed and backwards recurrence.** Differentiate h:

       PT z h' - P z T' h = P T z T' - T^2 z P'.

   The right side has degree <=2d+D. Consequently for m>=L,

       sum_{i=0}^w ((m-i) A_i - B_i) b_(m-i) = 0.              (5)

   Since A_0=1 and B_0=0, the coefficient of b_m is m. The coefficient of b_(m-w) is (m-2d-D) A_w, nonzero for m>=L. If beta=0, all b_{d+1},...,b_{d+w} vanish; (5), starting at m=d+w+1=L, propagates zero forward indefinitely. Thus h would be a polynomial. But then h/T is rational, with derivative T'/T-P'/P. A derivative of a rational function has zero residue at every finite pole (differentiate its Laurent expansion: the coefficient of (z-alpha)^(-1) is zero). The latter rational function has residue equal to the difference of multiplicities at each zero of T or P. Since d>D, some difference is nonzero. This contradicts rational identity of the derivatives, which follows from equality as germs. Hence beta>0.

3. **Reverse transport and amplification.** At m>=L, m-i>=0 for i<=w and m/(m-2d-D)<=L (maximum at m=L). Put x_j=|b_j|R^j. Taking absolute values of (5), solving for its oldest coefficient, and using (1) gives

       x_(m-w) <= (1/2) max_{m-w<j<=m} x_j.                   (6)

   For any start s>=d+1, put m=s+w. Then x_s <= half the maximum on [s+1,s+w]. Therefore the maximum over [s,s+w-1] cannot exceed that over [s+1,s+w]. In particular any width-w block starting at M+1 has maximum at least beta. Stronger: for two consecutive disjoint width-w blocks, let H be the maximum of the second. Work backwards from the last index of the first block to its first index. For each index in the first block, every following index within distance w belongs to the second block or is already bounded by H/2 in the first block. By (6) that index is also <=H/2. Thus each block maximum is at most half the next. Applying this repeatedly to I_j proves max_{i in I_j} x_i >= 2^j beta. This is a deterministic reverse recurrence, including zero coefficients; no angular or radial root matching.

4. **Energy counting.** If j is an empty repair block, (4) says u_i=b_i for every i in I_j. Hence the energy in that block is at least 4^j beta^2. The blocks are disjoint. For each m in the repair window, weighted Cauchy--Schwarz gives

       |u_m|^2 R^(2m)
       <= LT sum_{i=0}^d |t_i| R^i |g_(m-i)|^2 R^(2(m-i)).

   Summing over m, for each fixed i the translated indices lie in the displayed interval for E, so the sum is <=LT^2 E. This proves (3). Every nonempty block consumes at least one distinct supported index, so |Z|>=max(0,J-K). A set of e distinct nonnegative integers, ordered increasingly, has its j-th element >=j (zero-based); consequently sum_{j in Z}4^j >=(4^e-1)/3. This proves (2).

All estimates are finite sums. The only infinite-function input is the analytic germ identity at zero. For an entire G and any *fixed* R, the tail E tends to zero as M increases: Cauchy's formula at any larger radius S>R gives |g_m|R^m <=max_{|z|=S}|G(z)|(R/S)^m. This is not a uniform-in-section limit. With a moving section T, R, beta and LT vary, and in the typical case M=d, J can be 0 or 1. No contradiction with density zero follows. This explicitly leaves the moving-section uniformity and width problems open.

## Exact adversarial boundaries

- For T=1-z^d, P=1, choose G=[log T]_{<=M}, F=exp G. Once m>M+d, u_m=0. Throughout the linearized window the support of F there is exactly the multiples of d: indeed for m=jd with j>=2, b_m=-1/j+1/(j-1)=1/(j(j-1)), and b_m=0 otherwise. Thus the required width d is genuinely sharp in scale on this family. It has varying initial exponent d and is not a Fabry counterexample.
- For G=[log(T/P)]_{<=2M+1}, F=P exp G agrees with T throughout the repair window; K=0, and the energy expense in (2) necessarily grows at least geometrically in J. Arbitrarily long blank windows are compatible with entire G by varying G.
- The cutoff 2M+1 is sharp: take T=1-z, U=T+z^(M+1), P=1 and G=[log U]_{<=2M+2}. The coefficient at 2M+2 of T(log U-log T) is -1/2 while the repair coefficient at that index is zero, from the second logarithmic power. Thus (4) must not be applied at 2M+2 without a quadratic correction.
- Dropping the degree separation without replacing it by T/P nonconstant is false: T=P gives h=0, beta=0.

## Reproduction and certification

Run python3 research/geometric-repair-blocks/check.py and python3 -O research/geometric-repair-blocks/check.py. Actual local output in both modes: PASS 96 exact jets, 354 complete blocks, 193 empty blocks, 56 binomial-width checks, 12 sharp cutoff checks, T=P null. Rational fixture choices include nonconstant P, shared roots, repeated roots, complex-free signed rational coefficients, imposed sparse repairs, and exact blank repairs; each uses independent log and exp coefficient recurrences. The analytic proof allows arbitrary complex coefficients. Git blob of tested script: 0bc0757db6ae17c7b51b8fcabf7d98e8d83dc112.

The Lean candidate isolates the geometric empty-set cardinality price. Pinned Lean toolchain v4.35.0-rc2 (own main lean-toolchain blob acc704ffe6eefbbe8ec09452a276202748aac923). No local Lean/Lake executable; no exit-zero kernel result or axiom audit claimed. Exact-head CI configured for this candidate and both Python modes. The analytic recurrence, complex norms, and whole-function implication are written, not Lean-certified. No merge, public submission, or priority claim.

**Next flip:** quantify the reverse contraction radius and normalized beta/LT across actual nested sections at common/adaptively transported radii; or replace width w with a sparse-structure budget which accumulates across all degree cutoffs without treating cofinal blank windows as Fabry. Retain the exact nonlinear terms when moving beyond 2M+1.
