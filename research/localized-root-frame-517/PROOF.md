# Localized radial root-sampling from angular support geometry

2026-12-12. WRITTEN supporting theorem; exact finite regression; Lean candidates. No unrestricted resolution, historical priority, or kernel certification of the analytic argument.

## Scan and pinned specification

Read canonical Svyable/formal-conjectures main AGENTS.md blob 0e9ed03d43828254182649b4f99e02c3832305dd, unrestricted problem blob 41f277cb76d31a525d257cbb79e27149207ec11a and HasGaps.lean blob 9e417ea87f7cc04b88e7e509d35db0f19eba90fb. Own main 5cf834053745f20239324e5d5ca9f10b33d66ce3, Lean v4.35.0-rc2. Exact target: for strictly increasing natural n_k with n_k/k -> infinity, all a_k nonzero and HasSum at every complex z, every complex value has infinite fiber. Failure gives a nonpolynomial entire F=P exp G with finitely many zeros: subtract the value, factor the zeros with multiplicity, remove an initial monomial and normalize the constant, then integrate the entire logarithmic derivative of the zero-free factor. Thus P(0)=1 and G(0)=0. All these operations preserve zero upper Taylor-support density (the initial monomial shifts indices by a fixed integer). Counting at consecutive supported degrees shows equivalence to Fabry gaps; conversely a nonpolynomial such F with zero upper support density falsifies #517 at zero. Exclusion of all such F remains open.

Reviewed own open PR inventory through #54. PR #54 (head f66ccdb36b206df4bb9ff6892efc9ea069adf337) directly samples the omitted tail F-T_n at roots of T_n, using top-gap power sums to get a Poisson contraction. It requires r>max root modulus and an actual top gap; a single far outlier can make the useful radius inaccessible. PR #43 (head 39d2a5ccd9aaac91383cff567f64272ff25c8fce) derives angular sector counts and uses them for maximal Fourier defects in radial order; it does not prove a localized polynomial evaluation frame. This attack bridges its angular counting to the root-sample transport of #54, using a self-contained centered maximal estimate. No new external mathematical claim or GRH hypothesis is used. PR #54's exact-head dedicated CI 49019206573 passed four named scalar audits (standard three axioms only); the patched #53 exact-head dedicated CI 49019253085 passed both scalar audits. Neither is a kernel proof of the unrestricted theorem.

Ranked gap: (1) eliminate the dependence on the outermost section root and a special preceding blank window in root sampling; (2) control the logarithmic-tail energy and F-tail on a common moving inner radius for a fixed F; (3) force a contradiction rather than another isolated necessary condition. This note closes (1) with an absolute constant for blocks of length comparable to n/k and subsets containing a fixed fraction of the roots. It does not close (2) or (3).

## 1. Elementary angular count

Let T be a complex degree-n polynomial, n>=1, constant coefficient nonzero, k nonzero coefficients. Count roots with multiplicity. For every closed angular arc of length beta<2pi, the number of roots with arguments in that arc is at most n beta/(2pi)+k.

Proof (rederived from own #43): choose bounding rays avoiding roots, and small and large circular arcs. Along any such ray, rotate the image of T by a generic constant unit phase so its imaginary part is a nonzero real polynomial with at most k terms. A real polynomial with k nonzero terms has at most k-1 distinct positive roots: divide by its lowest monomial, then apply Rolle induction to the derivative, which has at most k-1 terms. Thus a net argument change of T on a ray greater than k pi in absolute value would cross at least k distinct levels spaced pi apart, impossible. The inner circular arc has argument change tending to zero as radius tends to zero; the outer arc has argument change tending to n beta as radius tends to infinity, by leading-term domination. Factoring T into linear terms, the total boundary winding is 2pi times the number of enclosed roots (each factor z-alpha has winding one or zero according as alpha is inside or outside). The two ray errors have sum of absolute values <=2 k pi. This proves the bound for root-free bounding rays. Slight enlargement followed by a limit gives the closed-arc statement, including multiplicities.

## 2. A self-contained radial maximal estimate

Use the circle parametrized by s in R/Z with normalized measure. For a nonnegative integrable function f let Mf(s) be the supremum of its averages over centered arcs containing s (including the whole circle). For lambda>0,

    measure{Mf>lambda} <= (3/lambda) integral f.                (1)

To see this, the set is open since each fixed positive-length moving arc average is continuous (absolute continuity of the integral). If the whole-circle average is >lambda the estimate is immediate. Otherwise take a compact subset of the set, cover it by finitely many open centered arcs with average >lambda, greedily select a longest remaining arc and discard all arcs intersecting it. The selected arcs are disjoint; every discarded arc is contained in the concentric triple enlargement of the selected arc it intersects, by the triangle inequality for circle distance and the length order. Enlargements covering the entire circle cause no problem. Thus the compact set has measure at most three times the sum of the lengths of selected arcs, at most (3/lambda) integral f. Exhaust the open set by compact subsets. This proves (1).

Apply (1) to g=f 1_{f>lambda/2}; the removed part has maximal average at most lambda/2. Hence
    measure{Mf>lambda} <= (6/lambda) integral_{f>lambda/2} f.
Using the nonnegative layer identity X^2=integral_0^X 2lambda dlambda and Tonelli gives
    integral (Mf)^2 <= 12 integral f(s) integral_0^(2f(s)) dlambda ds
                       = 24 integral f^2.                     (2)
This is proved here, not imported as a maximal theorem.

For an analytic polynomial p of degree <=H, let
    U(s)=sup_{0<=rho<=1}|p(rho exp(2pi i s))|,
    W(s)=sup_{0<=rho<=1}|2pi i rho exp(2pi i s) p'(rho exp(2pi i s))|.
The Poisson kernel at radius rho<1 is a nonnegative probability density, even and decreasing in circular distance from its center. Its moment identity for nonnegative powers follows by multiplying two geometric series. It reproduces p, so |p(rho exp(2pi i s))| is bounded by the Poisson average of its boundary modulus f(s). That average is <=Mf(s): by the layer identity for the kernel, its superlevel sets are centered arcs, and their integrals of f are bounded by their lengths times Mf(s). The kernel integrates to one. At rho=1 the same inequality follows by continuity of f and shrinking arcs. Apply (2) to p and to the angular derivative polynomial 2pi i z p'(z). Fourier orthogonality on the circle gives, for e=sum_{j=0}^H |c_j|^2,
    integral U^2 <=24e,
    integral W^2 <=24(2pi H)^2 e.                             (3)
All suprema are continuous functions of s, since the underlying functions are continuous on a compact parameter set. No independence or probabilistic premise.

## 3. Localized sampling frame

Let I be ANY nonempty subset of the multiset of roots of T, of cardinality d, all lying in |alpha|<=R, where R>0. Other roots may have arbitrarily large modulus. Put x_i=alpha_i/R. For an integer H>=0 put B=8(H+1), and partition the circle into B arcs of length 1/B (using a half-open convention at boundaries).

On each interval J, for any s,s0 in J and any fixed rho<=1, the fundamental theorem of calculus yields
    |p(rho exp(2pi i s))| <= U(s0)+integral_J W.
Square using (u+v)^2<=2u^2+2v^2, then use integral Cauchy-Schwarz on W. Average over s0 in J to obtain
    sup_{s in J, rho<=1}|p(rho exp(2pi i s))|^2
      <= 2B integral_J U^2 + (2/B) integral_J W^2.
The same bound holds for the closure by continuity. Each bin contains at most n/B+k selected roots by the angular count. Multiply each cell bound by its root count, replace that count by n/B+k, and sum. By (3), since 2pi H<=B,
    sum_{i in I}|p(x_i)|^2
      <= (n/B+k)(2B*24e+(2/B)*24 B^2 e)
      = 96(n+kB)e.                                           (4)

Equivalently the mean over I is at most C e, where
    C=96(n+8k(H+1))/d.
This bound needs neither a top gap nor an outermost-root radius. It applies to arbitrary subsets, including repeated roots, any radial cutoff, and arbitrary complex polynomial coefficients.

If k/n ->0 along sections, choose H+1=floor(n/(8k)) once n>=8k. Then H+1 -> infinity, kB<=n and C<=192 n/d. In particular for d>=eta n with fixed eta>0 this is a uniform constant 192/eta. This is the actual upper-density regime, not merely a cofinal sparse cutoff conclusion. For smaller subsets the factor n/d remains explicit.

## 4. Entire tail transport at an inner quantile

Let T=T_n be an exact Taylor section of F=P exp G, degree n, constant 1 and k supported terms. Choose I as above avoiding zeros of P. Fix ANY r>R (not necessarily larger than other roots), t=R/r. For support S in nonnegative integers partition greedily into blocks of diameter at most H, starting at b_l, and set K(S)=sum_l t^(2b_l). A polynomial block sum_{j=0}^H a_(b+j) alpha_i^(b+j) equals x_i^b t^b times a polynomial of degree <=H with coefficients a_(b+j) r^(b+j)t^j. Apply (4) and |x_i|<=1. The triangle inequality for the normalized finite sample norm and Cauchy-Schwarz over blocks give

    mean_I |sum_{m in S} a_m alpha_i^m|^2
       <= C K(S) sum_{m in S} |a_m|^2 r^(2m).                 (5)

If S nonempty with first exponent J, K(S)<=t^(2J)/(1-t^(2(H+1))) because block starts are separated by at least H+1. For an infinite series with the indicated energy finite, Cauchy-Schwarz against the geometric series yields absolute uniform convergence on |z|<=R, and the block sum bound justifies the limit of (5). In particular it applies to the actual entire F and G, without assuming any bound on omitted infinite coefficients from finite jets.

Write mu_m=mean_I x_i^m, P_I=exp(mean_I log|P(alpha_i)|),
    L_I=Re sum_{m=1}^n g_m R^m mu_m,
    E_F=sum_{m>n}|a_m|^2 r^(2m),
    E_G=sum_{m>n}|g_m|^2 r^(2m),
    K_F=K({m>n:a_m!=0}),
    B_I=sum_{m>n}|mu_m|^2 t^(2m).
The finite logarithmic jet is exact: for m<=n, m g_m=sum beta_j^(-m)-sum alpha_i^(-m), where the first sum runs over all roots of P, the second over all n roots of T, with multiplicities. This follows by the formal log expansion of F=P exp G and T_n(0)=1, since their Taylor jets agree through n. The alpha sum in this identity uses the full section, not just the selected I.

For each consecutive block [b,b+H], apply (4) to the polynomial with coefficients conjugate(mu_(b+j)) and use |x_i^b|<=1 and Cauchy-Schwarz for the sample mean. This gives sum_{j=0}^H |mu_(b+j)|^2 <= C (the zero sum is trivial; otherwise divide by it). Consequently
    B_I <= C t^(2(n+1))/(1-t^(2(H+1))).                       (6)
One may restrict the sum and capacity to the actual high support of G for a sharper bound.

At the selected roots, F-T=F exactly and P is nonzero. The geometric mean of |F| is <= its RMS. The real part of the omitted G series in the log geometric mean is bounded below by -sqrt(B_I E_G) by Cauchy-Schwarz. Apply (5) to F-T to get

    P_I exp(L_I) <= sqrt(C K_F E_F) exp(sqrt(B_I E_G)).        (7)

All quantities refer to the same inner radius r, even when arbitrary other section roots lie outside that circle. In particular with
    A=log P_I+L_I-(1/2)log(C K_F E_F),
whenever A>0 necessarily B_I E_G>=A^2. The chosen subset ensures F is nonzero at its roots, so K_F E_F>0. If the next supported degree is J, (7) implies
    J log(r/R) <= (1/2)log(C E_F)-log P_I-L_I
                  -(1/2)log(1-t^(2(H+1)))+sqrt(B_I E_G).
This is a written reduction of the radius-selection obstruction, not a solution to the full conjecture. At a fixed fraction root quantile H can be chosen from the average gap n/k even if the immediately preceding gap is 1.

## 5. Sharp-order controls and limits

The n term in (4) is needed for constant p and all n roots. The kH scale is necessary: T=(1-z^p)^m has n=pm and k=m+1; at the m copies of root 1 use p_H(z)=1+...+z^H. Its sample square sum divided by its coefficient energy is at least m(H+1), even if summing over all roots. The same argument for T=1-z^n and I={1} shows subset mean cannot be bounded by an absolute constant for H comparable to n when d=1. This does not claim the constant 96 is optimal.

Outer radius is genuinely decoupled from the data: T=(1-z^p)^m(1-(z/L)^(p+1)) with L arbitrarily large has an inner packet of pm roots at radius 1, and p+1 outer roots at radius L. Choose R=1 and r=3/2 independently of L. It has at most 2(m+1) supported coefficients. It can be realized as an exact sparse jet of a zero-free entire function by exponentiating any finite truncation of log T at degree M>=deg T. This preserves all blank coefficients from deg T+1 to M, but does not assert zero density at all higher cutoffs. For a family with p=m->infinity, k/n->0, inner fraction ->1, and H chosen as above ->infinity, the frame is uniform while the required outer radius in #54 can tend arbitrarily far away. This is a test of the improvement, not a global counterexample.

The same finite-jet Lagrange interpolation obstruction from #54 still applies: for distinct roots alpha, interpolate Q(alpha)=-c/alpha^(M+1), and exp([log T]_{<=M}+z^(M+1)Q(z)) preserves the jet and multiplies all sample values by exp(-c). Thus one cannot drop the true high logarithmic energy in (7), even after localizing to a large inner subset. No uniform return bound from qualitative residues or lower-density substitution is used.

## 6. Verification and residual

The exact BigInt checker uses finite cyclic-window maximal inequalities, piecewise-linear cell integrals with rational vertices, cyclic-packet orthogonality, outer-root omission, actual block capacity, dual moments and sharp-order controls. Executed its runChecks function in the tool runtime before committing its source (serialized from the same function); output {"maximal":3279,"weak":13116,"truncation":13116,"cell":1458,"frame":2790,"capacity":2790,"dual":2790,"sharp":512,"negative":29}. CI runs the exact committed JS and candidate Lean algebraic aggregation at its pinned head. Local lean/lake absent (command -v checks); no new Lean certificate or transitive axiom audit claimed yet. The continuous angular count, maximal inequality, radial evaluation and infinite passage are written proofs.

Remaining decisive gap: for a fixed hypothetical Fabry F, find a common sequence n,R,r,I and H from the local count such that positive A in (7) exceeds sqrt(B_I E_G), using actual support and high tails. This can now be attempted at inner root quantiles even with arbitrarily distant outer outliers, and without waiting for a special top gap. No such violation has been proved. A different all-scale analytic contradiction is also admissible. No public submission or external research; no solved-status change.
