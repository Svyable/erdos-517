# Finite-fiber Laurent reflection and robust cross-cut repair

2026-12-19 (Chicago). WRITTEN supporting theorem; unrestricted #517 remains open.

## Specification and scan

Canonical AGENTS.md on Svyable/formal-conjectures main: blob 19f84f57875843da5acdab4b03d264e073ba605c. Exact FormalConjectures/ErdosProblems/517.lean on main: blob 41f277cb76d31a525d257cbb79e27149207ec11a. Research base 7fc62508983f3710b4a150b4ac5e51ad5965a3ca. Read main README, current own PR inventory, scoped own Laurent recurrence PR search, and #135 note at e19ec76cead81739b652e2d36cd5e5d131ce70cc. Both exact-head #135 workflows completed successfully; that does not certify its written analytic theorem. No outside research or GRH premise.

Apex: for every HasFabryGaps n, every a with a_k != 0, every f satisfying HasSum (a_k z^(n_k)) (f z) at each z in C, and every w in C, {z:f(z)=w} is infinite. A finite fiber would yield a nonpolynomial entire F=f-w with zero upper Taylor support density and finitely many zeros. Divide by the polynomial of these zeros (with multiplicities); the quotient is entire and nonvanishing, so its logarithmic derivative is entire. Integrating its Taylor series and adjusting the constant yields F=P exp G, G entire. Conversely, enumerating the nonzero coefficients of any such F would give a counterexample at w=0, since zero upper density implies n_k/k -> infinity. Removing or adding a constant does not affect the support density limit.

Backward obligations in leverage order: (1) rule out a single globally zero-upper-density finite-fiber F; (2) extract cofinal energy-bearing cuts with small joint symbol injection and overlap; (3) retain the finite polynomial factor without a polynomial contribution growing as r^deg P in the internal budget. This note discharges (3) in a precise perturbative/dichotomy form. It does not discharge (2). The determinant estimate is independently derived below, not assumed as an external proof shortcut.

## Laurent reflection

Write F=sum a_n z^n=P exp G, P nonzero of degree d, roots alpha_1,...,alpha_d counted with multiplicity, R=max |alpha_i| (R=0 if d=0). H=zG'=sum_(j>=1) h_j z^j. Put b_j=sum_i alpha_i^j for j>=1. At every r>R the logarithmic derivative on the circle has an absolutely convergent Laurent representation:

    DF/F = H + d + sum_(j>=1) b_j z^(-j),   D=z d/dz.

Indeed z/(z-alpha)=1+sum_(j>=1) alpha^j z^(-j). Multiply by F and extract coefficient n using orthogonality on the circle. All sums converge absolutely there (entire Taylor series and finite geometric expansions). Thus for each n>=0,

    (n-d) a_n = sum_(j=1..n) h_j a_(n-j) + sum_(j>=1) b_j a_(n+j).   (1)

There is no assumption P(0)!=0. The polynomial correction is now a backwards shift with geometrically decaying radial weights, rather than a potentially large forward shift. The exact backward tail has a second representation for every nonzero root alpha:

    sum_(j>=1) alpha^j a_(n+j) = -sum_(k=0..n) alpha^(k-n) a_k.     (2)

This follows by F(alpha)=0 and absolute convergence. Roots equal to zero contribute nothing to the backward term, but do count in d. Identity (2) permits exact rational checking of the infinite tail in polynomial-log fixtures without substituting a finite Taylor section for F.

## Robust actual infinite-tail theorem

Fix r>R and integer C>=d, with a nonempty supported prefix S0=S intersect [0,C] and nonempty tail S1=S intersect (C,infty), S={n:a_n!=0}. Set n0=max S0 and enumerate S1 as n1<n2<...; the same proof covers finite nonempty tails. Let g=n1-n0. Let c be a finite nonnegative, nondecreasing convex function with c(0)=0 and c(t)<=A t for some fixed finite A (hinge costs are examples). Put b(n_i)=sum_(l=1..i) c(n_l-n_(l-1)), w_n=exp(b(n)) on S1 and w_n=1 on S0. Define x_v=a_v r^v on S0 and y_n=w_n a_n r^n on S1. Both are square summable: b(n)<=A(n-n0), and F is entire. Define E0=||x||^2>0, eta=sum_(n in S1)|a_n|^2 r^(2n)/E0.

The exact equation on the supported tail is

    y = Lx + Ty + Ry,                                              (3)

where in (3) R denotes the reverse-shift operator (not the root-radius scalar), and

    L_(n,v)=w_n h_(n-v) r^(n-v)/(n-d), v in S0;
    T_(n,v)= (w_n/w_v) h_(n-v) r^(n-v)/(n-d), v<n in S1;
    R_(n,v)= (w_n/w_v) b_(v-n) r^(-(v-n))/(n-d), v>n in S1;

other entries zero. To avoid notational ambiguity below call the reverse-shift operator V and the maximum root modulus R. All n in S1 exceed d. In particular no reverse-shift term in a tail equation can enter from the prefix.

Set W_j=|h_j|^2 r^(2j) exp(2c(j)), U=sum W_j (finite since H entire and c grows at most linearly), k_C=|S0|, and delta_C=sup_(integer t>=C) |S intersect [0,t]|/(t+1). Define

    X = (C+1-d)^(-2) sum_(j>=g) min(j,k_C) W_j,
    Y = U sum_(n in S1) (n-d)^(-2)
      <= ( (C+1)/(C+1-d) )^2 3 delta_C U/(C+1),
    epsilon = (C+1-d)^(-1) sum_i |alpha_i|/(r-|alpha_i|).

Use psi(B) as the unique nonnegative root of psi+exp(-psi)-1=B, with psi(0)=0. Then the unconditional necessary inequality is

    sqrt(X) >= [exp(-psi(Y)/2)-epsilon]_+ exp(c(g)) sqrt(eta).      (4)

The sharper inequality replaces sqrt(X) by ||Lx||/||x||, Y by ||T||_HS^2, epsilon by any actual operator norm upper bound for V, and exp(c(g)) sqrt(eta) by ||y||/||x||. In particular at an actual half-energy radius (eta=1), either

    epsilon exp(psi(Y)/2) > 1/2,                                  (5a)

or

    X >= (1/4) exp(2c(g)-psi(Y)).                                  (5b)

If r>=2R and r>0, epsilon<=d/(C+1-d); for d>0 the first alternative implies

    Y > 2 log((C+1-d)/(2d))-1                                    (6)

because psi(Y)<=Y+1. When d=0 the first alternative is impossible and (4) gives exactly the zero-free estimate of #135. If all roots are zero, epsilon also vanishes. The dependence on the fixed finite zero divisor is thus explicit; no uncontrolled polynomial radial factor appears. For a nonpolynomial F, genuine half-energy radii eventually exceed 2R: at any fixed radius the energy tail tends to zero as C grows; the tail/prefix ratio is strictly increasing in radius (compare each tail exponent to each prefix exponent) and tends to infinity as r grows, since one tail term outruns the finite prefix. Continuity follows from locally uniform absolute convergence. This is an actual entire median, not a finite-jet median.

### Proof of bounds and passage to infinity

Convexity with c(0)=0 gives c(s)+c(t)<=c(s+t), by comparing each value with its chord to s+t. Hence for a forward edge the weight ratio is at most exp(c(n-v)), including prefix edges by monotonicity and the actual gap path. Squaring and summing gives ||L||_HS^2<=X: a shift j crosses the cut at most min(j,k_C) times and no shift j<g crosses. Similarly ||T||_HS^2<=Y, since each n has at most one predecessor of a given shift. For the displayed simpler Y bound use (n-d)^(-2)<=( (C+1)/(C+1-d) )^2/n^2 and integrate 1/n^2=int_n^infty 2 t^(-3) dt; the support count up to t is <=delta_C(t+1). This gives sum_(n>C,n in S) n^(-2)<=delta_C(2/(C+1)+1/(C+1)^2). These are exact upper-density, not lower-density, bounds.

For a backward edge the weight ratio is at most one. The operator for a fixed shift j, restricted to the actual supported tail, has norm at most |b_j|r^(-j)/(C+1-d): after extracting this bound it is a partial shift followed by a diagonal contraction. Sum these norms by the triangle inequality and the geometric series, obtaining ||V||<=epsilon. The absolute norm series converges. This proof makes no independence assumption.

Let T_D be the restriction to the supported indices <=D. Its strict triangularity gives det(I-T_D)=1 and trace((I-T_D)^*(I-T_D))=m+||T_D||_HS^2 with m the number of indices. If s is the smallest Gram eigenvalue, 0<s<=1. For m>=2 the other eigenvalues have product 1/s and their arithmetic mean is (m+||T_D||_HS^2-s)/(m-1). AM-GM and log(1+t)<=t imply -log s<=||T_D||_HS^2+1-s. Thus s>=exp(-psi(Y)), since t+exp(-t)-1 is increasing for t>=0. The m=1 case is direct. It follows that

    exp(-psi(Y)/2) ||y_D|| <= ||(I-T_D)y_D||
                             = ||(Lx+Vy)_D||.

The equality follows from the true infinite equation (3) and strict forward triangularity. In particular the reverse term uses the ENTIRE y even at finite D: it is not silently truncated. Let D grow; the norms converge by square summability. The triangle inequality and ||V||<=epsilon give

    (exp(-psi(Y)/2)-epsilon) ||y|| <= ||Lx|| <= sqrt(X)||x||.

When the left coefficient is negative, replace it by zero using nonnegativity of the right side. Finally ||y||>=exp(c(g)) sqrt(eta)||x|| by the nondecreasing gauge. This proves (4); (5)-(6) are algebraic consequences.

## Adversarial controls and boundaries

* For F=z^d exp(beta z^p) with beta>0, the reverse correction is identically zero. The denominator n-d on the lattice is exactly kp, so the one-row injection can again be order one at beta r^p=k. No estimate uniform in p or beta follows from small positive density 1/p alone.
* Fix M>=2 and set P=1-z/2, G=sum_(j=1..M) [(-1)^(j+1)+2^(-j)] z^j/j. This is a true entire F=P exp G with one simple zero at 2, F(0)=F'(0)=1, and a_n=0 for 2<=n<=M. Indeed the formal Taylor series of log((1+z)/(1-z/2)) agrees with G through degree M. The first omitted logarithm coefficient is nonzero, so a_(M+1)=-[(-1)^(M+2)+2^(-(M+1))]/(M+1) !=0. This tests arbitrarily long locked blank windows even with a fixed nonzero root and first jet. It does not assert zero upper density or small Y along those windows.
* The error epsilon is genuinely radial, tending to zero for fixed P as r grows, but the factor exp(psi(Y)/2) is potentially enormous. Do not drop it. In particular (6) merely gives a growing internal-budget alternative, not a contradiction under global sparsity. The proof does not establish that either alternative is impossible, even for P=1.

## Verification and remaining target

Exact BigInt rational checker check.js executed in the tool runtime: 12,356 assertions on 32 polynomial-log fixtures, including repeated, negative and zero roots; exact reflected coefficient identities through degree 24; actual finite support-gauged forward incidence budgets and reverse row/column budgets; and fixed-root locked blank fixtures M=2..30. The finite reverse matrix tests are only tests of the norm bound, not substitutes for the infinite equation. Replay: node research/finite-fiber-laurent-repair-517/check.js. Local Lean and Lake were not on PATH. No new Lean declaration, warning-free analytic build or axiom audit exists for this note. Exact-head arithmetic CI is configured, with result to be checked. No priority claim, external submission or literature search.

Next flip: for one fixed globally upper-sparse F=P exp G, extract cofinal actual half-energy cuts where (5a) fails and (5b) fails, or a stronger actual-incidence contradiction; alternatively construct a globally sparse repair. The finite zero divisor now incurs a controlled backwards error and a precise alternative, but the growth of the genuine entire logarithmic symbol remains the decisive missing estimate. This is a written supporting theorem, not a certified reduction of the full conjecture or a resolution.
