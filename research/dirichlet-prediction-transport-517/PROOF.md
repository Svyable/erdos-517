# Dirichlet-stable prediction recovery and actual-support moment masks

**WRITTEN supporting theorem and obstruction; unrestricted Erdős 517 remains open.**

## 1. Specification, scan and selected gap

Read canonical Svyable/formal-conjectures AGENTS.md on main (blob 0e9ed03d43828254182649b4f99e02c3832305dd) and exact FormalConjectures/ErdosProblems/517.lean (blob 41f277cb76d31a525d257cbb79e27149207ec11a). Scanned own PR inventory #13–112, with #112 the most recent at the second scan before branch creation. Read full #112 at 5083d81a3274db90fa9952a6317e5311613bbfa7, #110 at 828903ea5374945a38778c72a7358014d1ca1ad6 and #108 at 11bc84e5cab59b4ba37cc9c8e149b0518a81389d. Both #112 exact-head workflows succeeded: dedicated 49364680573 and ordinary Lean 49364680317. These do not certify its analytic theorem. No external search, outside mathematical claim or GRH premise.

Apex: strictly increasing natural exponents n_k with n_k/k -> infinity, all coefficients a_k nonzero, and HasSum (a_k z^(n_k)) (f z) for every complex z imply every complex fiber is infinite. Existing written equivalent target: exclude nonpolynomial F=P exp G with P a nonzero polynomial, G entire, and actual Taylor support of zero upper density. Subtract a finite-fiber value, remove the finite zero divisor with multiplicities, and integrate the zero-free quotient's logarithmic derivative; local normal convergence of the original series follows by bounding terms at a larger radius and using n_k>=k. Conversely enumerate the infinite support of such an F. No new kernel certification of this equivalence.

Backward ledger: (A) global zero upper density forces finite-fiber contradiction; (B) simultaneous prediction and actual-tail recovery at radii retaining contradictory log-energy or moment pressure; (C) sufficient prediction recovery with high-frequency log tails that may be small on the chosen circle but huge on the outward circle, plus a necessary moment test tied to the actual Taylor-support mask. #112 controls the entire outward logarithmic derivative, not the energy of a small discarded log-frequency tail. Select (C) and replace the outward bound by a Dirichlet-energy stability estimate. Also replace approximate predictor-root moments by an exact positive measure given by the actual shifted-column projection. The desired global extraction (B) remains a separate open gap.

## 2. Positive determinant measure, with the actual shift projection

Let H(w)=sum_(n>=1) h_n w^n be analytic past the closed unit disk, O=exp H, Q(H)=sum_(n>=1) n|h_n|². Let D_J(H) be the Gram determinant of O,wO,...,w^(J-1)O in normalized circle L², D_0=1, and A_J(H)=Q(H)-log D_J(H).

We use the written prediction determinant identity of #103/#104 (full proof at 60a907f3a503e4b42578faca12305bf0b4965825, section 2). Under exactly these analytic hypotheses, D_J<=exp Q and log D_J increases to Q. That proof constructs the reciprocal Hilbert-Schmidt prediction graph, passes to the trace-norm determinant limit and differentiates the positive trace-class commutator path of the analytic logarithm. No new external determinant theorem is assumed; the dependency remains written, not Lean-certified. The results below need only the upper bound D_J<=exp Q, not the convergence for their inequalities.

For J>=1 set z_l=exp(i theta_l). Expanding the two determinants in the squared Vandermonde and integrating term by term gives

    D_J(H) = (1/J!) integral |det[z_l^j]_(l=1..J,j=0..J-1)|²
                        prod_l exp(2 Re H(z_l)) prod_l dtheta_l/(2 pi).

Indeed each of the J! terms from one determinant yields the same signed Gram determinant after relabeling integration variables. All integrands are continuous on a compact torus. Divide the positive integrand by J! D_J(H) to obtain a probability law. At J=0 use a deterministic empty list. Define

    X_n=sum_l z_l^n, M_n=E_H X_n.

For analytic V with V(0)=0, the exact ratio is

    D_J(H+V)/D_J(H)=E_H exp(2 Re sum_l V(z_l)).              (1)

In particular log D_J is convex along every real affine line (Hölder, or the second derivative is a nonnegative variance). The first derivative in the direction V is 2 Re sum_n v_n M_n. All series converge absolutely at the circle since H,V are analytic past it.

There is a second expression using the actual Taylor coefficients. Let f have the same circle modulus as O, with f analytic past the circle (for finite fibers take the geometric-mean-normalized F at physical r). Let Pi_J be the orthogonal projection in H² onto f times the polynomials of degree <J. Choose an orthonormal basis phi_l of that finite-dimensional space and put R(theta)=sum_l |phi_l(e^(i theta))|². Its integral is J. To identify M_n, differentiate the Gram determinant for f times exp(t w^n) at t=0. The derivative log det G is tr(G^(-1) G'), obtained by differentiating the finite determinant at the identity after multiplying by G^(-1). Pass to an orthonormal basis for the original Gram, so this trace is 2 Re integral e^(in theta) R(theta). Repeat with i w^n to recover the imaginary part. Equation (1) then implies

    M_n=integral e^(in theta) R(theta) dtheta/(2 pi)
       =sum_(k>=0) (Pi_J)_(k,k+n).                          (2)

The last identity follows from Parseval on the finite basis and Cauchy-Schwarz for coefficient sequences. It is absolute convergence: |Pi_(i,j)|<=sqrt(Pi_(i,i) Pi_(j,j)) and sum_i Pi_(i,i)=J. Thus M_n are moments of an exact positive angular measure of mass J, without locating predictor roots or assuming independence of angles or Taylor coefficients. They depend only on the actual f Gram.

## 3. Dirichlet dual defect and stability (new)

Write ||V||_D²=Q(V). For any polynomial V without constant term, Jensen applied to (1) yields

    log D_J(H+V)>=log D_J(H)+2 Re sum v_n M_n.

On the other hand log D_J(H+V)<=Q(H+V) by the existing determinant bound. Subtract and expand the square to obtain for every such V

    0<=A_J(H)+2 Re sum v_n(n conj(h_n)-M_n)+sum n|v_n|².

Minimize the right hand side independently over v_1,...,v_N (take v_n=conj(M_n-n conj(h_n))/n and zero above N). Let N increase to infinity. This proves the exact positive moment deficit bound

    sum_(n>=1) |n conj(h_n)-M_n|²/n <= A_J(H).               (3)

The series is bounded by monotone convergence, not an assumption about a finite jet. In particular M_n form a square-summable sequence with weight 1/n. Equation (3) is also valid for J=0, then it is equality.

For arbitrary analytic V without constant term, the same Jensen lower tangent and Cauchy-Schwarz using (3) imply

    A_J(H+V)<=A_J(H)+2 sqrt(A_J(H)) ||V||_D+||V||_D².

Exchange H and H+V (both analytic past the circle) and take square roots. The result is the two-sided, cutoff-independent transport inequality

    |sqrt(A_J(H+V))-sqrt(A_J(H))| <= ||V||_D.                (4)

This is a new sufficient and necessary stability criterion for the entire prediction deficit, with constant one. It is sharp at J=0. The use of the global quadratic envelope Q is important: applying a coefficient bound just to an individual finite predictor would not prove (4).

There is also a positive second-moment test for the actual determinant measure, obtained directly from (1) and the same upper envelope. For real t and polynomial V put Z=Re sum v_n(X_n-n conj(h_n)). Then

    E_H exp(2t Z)<=exp(A_J(H)+t² Q(V)).                     (5)

Both signs hold, so E cosh(2tZ) has the same bound. Using cosh x>=1+x²/2 gives

    E_H Z² <= (exp(A_J(H)+t² Q(V))-1)/(2t²)  (t>0).

If Q(V)>0, exponential Markov optimized at t=u/Q(V) gives Pr(|Z|>=u)<=2 exp(A_J(H)-u²/Q(V)) for u>0 (cap by one). These are joint linear-statistic bounds for an auxiliary determinant law with its actual correlated weights, not an independence premise. They do not assert concentration of the original Taylor coefficients.

For every nonnegative trigonometric polynomial T=1+2 Re sum t_n z^n, (2) gives J+2 Re sum t_n M_n>=0. Put kappa=-2 Re sum t_n n conj(h_n). Equation (3) yields the new necessary cutoff bound

    kappa <= J+2 sqrt(A_J(H) sum n |t_n|²).                 (6)

For a two-frequency witness T=1+Re(e^(i phi) z^p) (choose phase opposite to conj(h_p)), this gives

    p|h_p| <= J+sqrt(p A_J(H)).

Compared with #110's cubic estimate max(4 epsilon,(256 p² epsilon)^(1/3)) at fixed bounded deficit epsilon, this error is O(sqrt(p)) rather than O(p^(2/3)). No claim of a uniform numerical improvement over every witness and all epsilon is made. The exact moment measure also supports multiple-frequency tests, with a quadratic instead of absolute-sum witness norm.

### Sharper inward energy and negative-derivative constraints

Equation (3) also improves the inward point witnesses of #110. At |w|=x<1, write DH(w)=sum n h_n w^n. Replace n h_n by conj(M_n), using (3) and Cauchy-Schwarz. The error is bounded by sqrt(A_J) sqrt(sum n x^(2n))=sqrt(A_J) x/(1-x²). The replacement is the integral of w conj(z)/(1-w conj(z)) against the nonnegative measure R(theta)dtheta/(2 pi) of mass J. Its real part lies between -J x/(1+x) and J x/(1-x): the real part of u/(1-u) on |u|=x is increasing in Re u, with these two scalar extrema. Thus

    (1-x)/x max_(|w|=x) Re DH(w) <= J+sqrt(A_J)/(1+x),
    (1+x)/x max_(|w|=x) (-Re DH(w)) <= J+sqrt(A_J)/(1-x).     (6a)

In particular for the actual zero-free F, Parseval gives mu_F(xr), its Taylor energy mean, as the |F|²-weighted mean of Re(zF'/F) on |z|=xr, hence

    (1-x)/x mu_F(xr) <= J+sqrt(A_J(H_r))/(1+x).
    mu_F(r/2) <= J+(2/3) sqrt(A_J(H_r)).                    (6b)

This strengthens #110's fixed-tolerance inward energy budget without its cubic correction. For finite nonempty P and R=xr>rho, replace mu_F(R) by mu_F(R)-m-m rho/(R-rho)-m rho R/(r²-rho R) on the left: zP'/P=m+sum alpha_i/(z-alpha_i), and the reflected outer log derivative has correction bounded by m rho R/(r²-rho R) by its geometric series. This accounts for all finite roots, including zero, exactly as in #110. No claim that cofinal sparse-gap radii automatically satisfy the resulting necessary cutoff.

## 4. Finite-root transport and frequency-selective sufficient recovery

For F=P exp G at r>rho=max modulus of its roots, with m=deg P, s_n=sum alpha_i^n, define the exterior logarithm H_r as before:

    h_n(r)=g_n r^n-conj(s_n)/(n r^n).

Its exponential has the boundary modulus of the actual normalized F, so A_J(H_r) is exactly the prediction deficit for F. In particular the projection in (2) is that of the actual shifted Taylor columns, even if dividing by P would destroy support sparsity. Equation (4) also gives

    |sqrt(A_J(H_r))-sqrt(A_J(H_R))|
       <= sqrt(sum n|h_n(r)-h_n(R)|²)

at any two exterior physical radii r,R. There is no uniform outward derivative penalty in this estimate. For the finite-root contribution alone, the Dirichlet norm is at most m sqrt(-log(1-(rho/r)²)), by the geometric/log series. Hence the prediction deficit of exp(G(rw)-G(0)) differs in square-root scale by at most this explicit vanishing error, uniformly in J. This does not replace the actual support in any mask.

Let H_<=N be its Taylor polynomial through N, and T_N=sum_(n>N) n|h_n|². Then

    max(0,sqrt(A_J(H_<=N))-sqrt(T_N)) <= sqrt(A_J(H))
       <= sqrt(A_J(H_<=N))+sqrt(T_N).                        (7)

Thus to get A_J(H)<=epsilon it suffices to choose N with T_N<=epsilon/4 and apply #112's analytic quantile cutoff only to H_<=N with tolerance epsilon/4. This eliminates the need to bound the entire outward logarithmic derivative if the discarded Dirichlet tail is small on the target circle. Explicitly with a=b=1/N for N>=1, the outward threshold of the truncation is bounded by

    K_N <= 2 e³ sum_(n<=N) n |h_n|
        <= 2 e³ sqrt(Q(H_<=N) N(N+1)/2).

The sufficient slack of #112 (equation (6) at its pinned head) is then a function of N, Q(H_<=N) and epsilon; it is O(N(1+sqrt(Q(H_<=N))+log(N+1)+log^+(1/epsilon))) for epsilon bounded above. This follows from B=-log(1-exp(-1/N))=O(1+log N), C=4B(K_N+2N/e), 1-exp(-1/N)>=1/(2N), and log^+(1+sqrt Q)<=1+sqrt Q. Increasing a real cutoff to the next integer and requiring J>K_N handles equality. The polynomial is entire, so its outward-circle analyticity hypothesis is automatic. The actual full logarithm still has to satisfy the analyticity and tail bound at the target circle.

The low log moments are exact stabilized reciprocal-root power sums of nested Taylor sections with the finite-zero correction as in #110 section 4. For a rigorous upper certificate of T_N, if ||D H||_(|w|=s)<=L for some s>1 within the analytic domain, Cauchy's formula gives

    T_N <= L² s^(-2(N+1))/((N+1)(1-s^(-2))).

Indeed n|h_n|<=L s^(-n). A smaller-tail certified estimate by any other means is equally admissible. A finite Taylor jet without an analytic bound is NOT a certificate of T_N. This is a usable finite-to-infinite frequency truncation, not a claim that Fabry sparsity automatically bounds N.

## 5. Actual sparse-gap moment mask (new)

Let U={i>=0: some actual supported degree of f lies in [i-J+1,i]} be the support union of the J shifted columns. Rows outside U have Pi entries zero. Cut rows after N0>=0 and put eta=sum_(i>N0) Pi_(i,i), the normalized removed-row trace of #108. Its exact removed-row log determinant loss ell satisfies eta<=ell: eigenvalues tau_i of the normalized tail Gram lie in [0,1], and ell=-sum log(1-tau_i)>=sum tau_i (infinite if a tau_i=1).

Define the mask B of positive frequencies n not in the positive differences of U intersect [0,N0]. For n in B, every potentially nonzero term Pi_(i,i+n) has i+n>N0. Hence by the projection Cauchy-Schwarz bound,

    |M_n| <= sum_(i>=0,i+n>N0) sqrt(Pi_(i,i) Pi_(i+n,i+n))
           <= sqrt(J eta).                                  (8)

In particular all n>N0 are in B, and actual prefix holes can add frequencies below N0. Combining (3) and (8) proves the simultaneous masked necessary pressure

    A_J(H_r) >= sum_(n in B) ((n|h_n(r)|-sqrt(J eta))_+)²/n. (9)

Use the finite root normalization of section 4 to compute h_n, not a fictitious sparse outer support. For every finite B0 subset B, a convenient consequence of triangle inequality in weighted l² is

    sqrt(sum_(n in B0) n |h_n(r)|²)
       <= sqrt(A_J(H_r))+sqrt(J eta sum_(n in B0) 1/n).      (10)

For n in [L,2L] above N0, the reciprocal sum is <=2 (L>=1). The actual cofinal sparse-gap construction of #108 gives eta<=ell as small as desired for prescribed J_l before selecting radii. Therefore any proposed simultaneous-recovery sequence there must also have vanishing Dirichlet energy on EACH masked comparable band if A_J->0 and J eta->0. In contrast to the degree capacity test, this is a direct constraint on actual logarithmic energy and actual shift-support differences. It holds for nonempty finite zero divisors without changing the support. The upper density of S alone does not imply that its shifted prefix has many missing differences; for example the sparse union of binary even/odd digit sets and their negatives can have extensive additive overlap. No uniform missing-difference proportion is needed for (9), and no such proportion is asserted. We only use n>N0 automatically, or verify additional differences exactly.

## 6. Adversarial tests

(a) Frequency-sensitive strict separation. Fix integer d>=1, A>0, and let H_p(w)=A w^d+w^(pd)/p for integers p>=2. The genuine zero-free entire exp H_p has support precisely multiples of d by positivity, initial blank window of length d-1, and upper density 1/d. Its extra log energy is d/p. For fixed epsilon>0 choose a fixed J with A_J(A w^d)<epsilon/4 using the written prediction limit. Then (7) gives A_J(H_p)<=epsilon for all sufficiently large p. At any fixed outward factor R>1, the full negative derivative threshold K(R) diverges: the nonnegative angular density K(R)+2 Re D H_p(R exp(i theta)) has mass K(R), so the modulus of its pd-th Fourier coefficient d R^(pd) is <=K(R). Even optimizing #112's sufficient test cannot keep J bounded as p grows: that test requires J>K and a(J-K)>=log 2, hence a>=log 2/J and R=exp(2a+b)>=exp(2 log 2/J), impossible with K<J for fixed J. This is a strict improvement for an entire family, not merely a different estimate of the same outward K. Arbitrarily long exact initial blank windows are available by choosing d large, and the low mode can be made highly concentrated by choosing A large (successive squared Taylor weights of exp(A w^d) have ratio A²/(k+1)²). For each fixed d,A the new log perturbation goes to zero uniformly on the unit circle and hence preserves this circle energy concentration up to a vanishing relative error. No globally Fabry-sparse finite-fiber example is produced.

(b) Non-negligible tail cannot be discarded. For H=A w^p with A>0 fixed, Q=p A², and J<p, the shifted columns are orthogonal (distinct residues mod p). At the cut N0=J-1 the retained Gram is identity and eta=J(1-1/E), E=sum A^(2k)/(k!)². In particular n=p is masked. If J=o(p), (9) forces A_J>=p A²-o(p), even though the initial gap length tends to infinity. This is a zero-free entire family; it rules out replacing the high log tail certificate by the length of the blank Taylor window.

(c) The exact single entire sparse-horizon control of #105/#108 has upper density one by deliberate dense recovery. Its locked prefix of degree <=L_j through p_j-1, observation J_j=p_j/3 and L_j=o(p_j) give the automatic mask p_j>N0=L_j+J_j-1. The existing h_(p_j)->1/4 at its observation circles yields (9) there with its actual eta. If eta=o(p_j), the bound is at least p_j(1/16-o(1)). This statement is conditional on that tail trace size; no new assertion that every such circle has eta=o(p_j) is made. It is consistent with the previous small-actual-tail but divergent-prediction examples. The new frequency-tail bound does not bypass that obstruction.

## 7. Verification and precise remaining obligation

Finite exact rational replay uses real polynomial outer functions with all reciprocal roots inside the unit disk, actual shifted Gram projections, exact low logarithmic moments and the rational determinant ratio exp(-A_J). It checks convexity's midpoint determinant comparison, the moment deficit bound against rational upper logarithm certificates, positivity of the support-mask bound via squared Cauchy-Schwarz, and the exact finite-root determinant normalization. Executed exact replay: 216 fixtures, 216 reflected Gram normalizations, 216 projection traces, 6,030 projection idempotence comparisons, 990 diagonal bounds, 2,592 moment-prefix bounds (2,558 additionally below a rational lower certificate for the logarithm), 13,194 mask Cauchy comparisons, 1,422 masked-pressure bounds and 216 midpoint determinant comparisons. These are regression tests, not independent proof of the analytic determinant envelope. Local lean/lake are unavailable (command -v checked), no Lean declarations changed, no new transitive axiom audit. New dedicated exact-head arithmetic CI follows previous pinned checkout. No external research, GRH assumption, submission, third-party contact, priority claim or merge.

Residual: prove that global zero upper Taylor-support density plus F=P exp G forces either (i) small high log-frequency Dirichlet tail with a compatible low-frequency quantile cutoff AND an incompatible actual gap-growth test, or (ii) a masked comparable band of nonvanishing log energy at cofinal small-loss/small-deficit radii. Neither extraction follows just from qualitative occupancy, local sparse horizons or (3)-(10). The written result separates high-frequency outward growth from genuine on-circle prediction recovery, and supplies a second independent actual-support necessary test; unrestricted #517 remains open.
