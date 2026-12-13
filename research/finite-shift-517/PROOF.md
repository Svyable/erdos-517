# Finite-shift determinant transport and radial variation budget

2026-12-13. WRITTEN supporting inequality. Unrestricted Erdős 517 remains open.

## Scan, specification, and backwards gaps

Canonical AGENTS.md main blob 0e9ed03d43828254182649b4f99e02c3832305dd, exact 517.lean blob 41f277cb76d31a525d257cbb79e27149207ec11a, HasGaps.lean blob 9e417ea87f7cc04b88e7e509d35db0f19eba90fb. Own main 5cf834053745f20239324e5d5ca9f10b33d66ce3, Lean v4.35.0-rc2. The exact apex is: strictly increasing n_k with n_k/k -> infinity, all a_k nonzero and HasSum at every complex point, imply every complex fiber infinite. A finite fiber gives nonpolynomial F=P exp G after subtraction, removal of initial monomial, normalization and factorization of finitely many zeros. The quotient has an entire logarithm by integration of its entire logarithmic derivative. Normalize P(0)=F(0)=1, G(0)=0. Finite shifts and finite coefficient changes preserve zero upper Taylor-support density, equivalent to Fabry gaps by counting between consecutive supported exponents. Conversely a nonpolynomial such F with zero upper density falsifies the apex at zero. This normalization is written, not a new Lean reduction.

Read open PRs through #66, its full proof, and main BOREL-RESIDUE-RIGIDITY.md. Existing exact nested-root power-sum, log-derivative and Borel classifications are not assumed to give uniform return bounds. #66 uses oversampling to reduce variance to k/s but charges an enlarged derivative Wronskian twice, with factorial and worst-case local growth costs. Dedicated CI 49077627284 at 1a868556a4136c1528f880a070e40ca35ee8c427 passed its checker and printed standard axioms, but failed warning-as-error for the sequential tactic lint. Patched that separate branch only at 308cdd033d0ac53045b70608651326412363c98a; new CI not assumed passed.

Ranked residual: (1) contradict global zero upper support density for a fixed F=P exp G; (2) simultaneously bound actual Taylor energy and determinant cost relative to harmonic growth; (3) replace derivative penalty by a radius-adaptive nonderivative determinant retaining exact exponent geometry and mean, rather than pointwise, logarithmic increments. This iteration addresses (3), independently rederiving the inputs from #66. No use of GRH or external independence theorem.

## 1. Same-law oversampling inputs

Write the first s supported degrees 0=n_1<...<n_s, with 1<=k<=s. Let the s rotation nodes omega_i range over the torus under normalized Haar product measure. X_(i,j)=omega_i^(n_j) for j<=k. Give the ordered tuple density D/(s)_k where D=det(X*X) and (s)_k=s(s-1)...(s-k+1). Cauchy-Binet by determinant expansion and orthogonality gives integral D=(s)_k. It also expresses this law as a uniform mixture over k-row subsets, with those k nodes density |det X_I|^2/k!, others unweighted. Almost surely X has rank k by nonzero polynomial determinant and absolute continuity.

Let w=e_1^* (X*X)^(-1) X*. Then sum w_i=1, and H(z)=sum w_i F(omega_i z) agrees with 1 through n_k. For m>n_k let v_i=omega_i^m and c_m=w v. To rederive the variance: set b=(X*X)^(-1)X*v and e=v-Xb. Let B be Gram of last k-1 columns (empty determinant 1), W replace first column by v, Z append v. Orthogonal projection gives
    det(W*W)=D|b_1|²+det(B)||e||²,
    det(Z*Z)=D||e||²,  D<=s det(B).
The first follows by projecting v off the last k-1 columns; its remaining components b_1 times projected first column and e are orthogonal. Thus D|c_m|²<=det(W*W)-det(Z*Z)/s. At singular samples the augmented determinant vanishes and the replacement determinant is nonnegative. Integrating and expanding minors by orthogonality gives replacement mass (s)_k and augmented mass (s)_(k+1) (zero for s=k). Divide to get E|c_m|²<=k/s. Therefore for R<S, E=sum_(m>n_k)|a_m|² S^(2m), B=(R/S)^(2(n_k+1))/(1-(R/S)^2), nonnegative summation, Cauchy-Schwarz and concavity give
    E_law log^+ M_H(R) <= log(1+sqrt(k B E/s)).                 (1)
The entire tail is genuine; no finite jet bound substituted.

Put D_s=det[omega_i^(n_j)]_(i,j<=s). It is nonzero almost surely (a nonzero polynomial on the torus has zero set of measure zero, by one-variable induction). Under the SAME law,
    E_law log|D_s| >= (log k!)/2.                              (2)
Proof: take first k nodes under square determinant density by permutation symmetry and the minor mixture. Integrate the last s-k nodes sequentially. The circle mean of log modulus of a polynomial is at least log modulus of its leading coefficient, by factoring its roots and the identity mean log|e^(it)-a|=log max(1,|a|). This identity follows by the geometric log series for |a|!=1 and integrability of log|sin(t/2)| on the boundary (or radial limit). The leading coefficient in omega_s is, up to sign, the determinant on first s-1 nodes and exponents. Iterate. At k nodes let p=|D_k|²/k!, integral p=1. Then integral p log|D_k|=(log k!+integral p log p)/2 >=log(k!)/2 by x log x>=x-1. Log determinants are bounded above by log(s!), and the lower bound just obtained makes negative parts integrable via Tonelli. This proves (2), without assuming independence under the weighted law.

## 2. Exact geometric-shift determinant

Choose r>0, h>0, R=r exp((s-1)h) and S>R. Let x=exp h. Define a matrix of ENTIRE functions of z,
    A_(j,i)(z)=F(omega_i x^j z) exp(-G(omega_i z)),
    0<=j<s, 1<=i<=s.
Its determinant D_h(z) has first nonzero degree W=sum_j n_j and coefficient, up to sign,
    L_h D_s,  L_h=(prod_j a_(n_j)) prod_(i<j)(x^(n_j)-x^(n_i)). (3)
Indeed expand the unfactored evaluation determinant by Cauchy-Binet over finite Taylor truncations. Repeated exponents give zero, and the unique smallest sum of s distinct supported exponents is W. The row matrix at that tuple is [x^(j n_i)], an ordinary Vandermonde in x^n_i, with determinant equal to the displayed product by factoring the alternating polynomial or successive column elimination. The rotation matrix has determinant D_s up to transpose. The exponential column factor has constant 1. Every coefficient stabilizes under truncation, or follows directly by absolute convergence on compact disks. No derivative Wronskian or factorial loss is used.

At radius r,
    mean log|D_h| >= log|L_h|+log|D_s|+W log r.                 (4)
To justify (4), divide by z^W, factor its finitely many zeros in the closed disk (the quotient is not identically zero), and apply the harmonic mean property to the log modulus of the nonvanishing factor; root factors have the circle mean just proved. Boundary zeros are integrable. All assertions concern almost every rotation tuple.

## 3. Mean radial variation and the new pressure bound

Set B_P=max(1,M_P(R)), T(r)=mean (Re G(re^(it)))_+ and
    V(r,R)=integral_(log r)^(log R) mean (Re(e^u e^(it) G'(e^u e^(it))))_+ du.
Define for each column i and |z|=r
    m_i(z)=max_(0<=j<s) Re(G(omega_i x^j z)-G(omega_i z)) >=0,
    C_i(z)=sqrt(s) B_P exp(m_i(z)).
Its Euclidean norm is <=C_i. For H as in section 1, A(z) times the vector with entries w_i exp(G(omega_i z)) equals [H(x^j z)]_j. Choose one i with |w_i|>=1/s, which exists since sum w_i=1; this choice is fixed for a rotation tuple and independent of z. Away from determinant zeros, Cramer and Hadamard give
    |w_i| exp(Re G(omega_i z)) |D_h(z)|
       <= sqrt(s) M_H(R) prod_(l!=i) C_l(z)
       <= max(1,M_H(R)) prod_l C_l(z).
The Hadamard estimate follows by orthogonalizing the column vectors, multiplying their projected lengths; linear dependence gives zero. Also |D_h|<=prod C_l. Thus
    (Re G(omega_i z))_+ <= log s+log^+ M_H(R)+sum_l log C_l(z)-log|D_h(z)|.
The right side is nonnegative by the latter determinant bound. This uses ONE common column majorant, not two separate determinant penalties.

By the fundamental theorem of calculus along each ray, m_i is at most the integral from log r to log R of the positive part of the radial derivative of Re G on that ray. Its angular mean is <=V, independently of rotation i. Therefore averaging first in z angle and using (4), then averaging the SAME rotation law using (1)-(2), gives the new master bound:
    T(r) <= log(1+sqrt(k B E/s)) + log s + (s/2)log s
            + s log B_P + s V(r,R)
            - sum_(j<=s) log(|a_(n_j)| r^(n_j))
            - sum_(i<j) log(exp(h n_j)-exp(h n_i))
            - (log k!)/2.                                    (5)
The full exponent separation is retained. The determinant has no factorial or derivative norm in its lower coefficient. There is no assumption of small log increments, and each h>0 is admissible if S>R. No probabilistic independence or approximation of log values was used. For s=1 the products are empty, R=r and V=0; the inequality remains valid.

Explicit outer-radius control of V: set t_0=r/S, t_1=R/S. For u(t,theta)=Re G(S t e^(i theta)), Fourier expansion gives u(t)=P_t*u(1) with normalized angular convolution, P_t=Re[(1+t e^(i theta))/(1-t e^(i theta))]. Differentiate for t<1; |dP_t/dt|<=2/|1-t e^(i theta)|². Geometric orthogonality gives its mean <=2/(1-t²). The mean of u(1) is zero, hence its L1 norm is 2T(S); the derivative has zero mean too. By convolution triangle inequality,
    mean (d u/dt)_+ <= 2 T(S)/(1-t²).
Integrate from t_0 to t_1, noting positive radial derivative times d log radius is positive t-derivative times dt, to obtain
    V(r,R) <= T(S) log(((1+t_1)(1-t_0))/((1-t_1)(1+t_0))).     (6)
This is a direct first-moment transport of radial variation, independent of the number of sample shifts. All differentiations are on compact subdisks of the entire G and have uniform series convergence; Tonelli applies to the nonnegative absolute integrands. The upper bound is optional: (5) retains actual variation.

## 4. Strict improvement regime over the previous published-in-repo bound

Compare #66 equation (7) for the same k,s>=2, r>=1, outer radii R_o<S and true energy E, with delta=min((R_o-r)/2, 1/(1+16 T(R_o)R_o/(R_o-r)^2)). Take h=log(1+delta/r)/(s-1), so the new evaluation radius is R=r+delta<=R_o. By |g_m| R_o^m<=4T(R_o) from Fourier and mean zero, sum the derivative series for |z|<=r+delta to get sup |G'|<=16 T(R_o) R_o/(R_o-r)^2. Hence V<=delta sup |G'|<=1. The new B and B_P are no larger than the old ones. Set d=s(s-1)/2. By exp(y)-1>=y and h>=delta/((s-1)(r+delta)),
    prod_(i<j)(exp(h n_j)-exp(h n_i)) >= h^d prod_(i<j)(n_j-n_i).
In fact each gap contains an additional exact factor exp(h n_i)*(exp(h(n_j-n_i))-1)/(h(n_j-n_i)) >=1.

Expressing #66's old 2 log C_s - log L_s - v_s log r with the same coefficient term -sum log(|a|r^n), subtract our upper bound on the corresponding terms. Old RHS minus new RHS is at least
    d log(1/((s-1)delta(1+delta/r)))
    + 2 log(s!) - (s/2)log s + s(1+log B_P_old)
    + 2 sum_(j=0)^(s-1) log(j!).
All terms except the first are nonnegative (s!>=s^(s/2) by pairing j with s+1-j). In particular if delta<=1/(2(s-1)), r>=1, the first is strictly positive since (s-1)delta(1+delta/r)<=3/4. Thus the new bound is STRICTLY stronger in this regime, for the same original entire function, k,s,r,R_o,S. For fixed s>=2 and delta tending to zero the saved leading cost is at least d log(1/delta)-O_s(1). This comparison is to the actual previous bound, not to a hypothetical already optimized single-penalty derivative bound. It does not by itself prove a contradiction, and there is no claim of uniform improvement for every parameter choice.

## 5. Adversarial locked-jet wall

No uniform radial-variation control V(r,R)=O(T(r)+1) for a fixed R/r>1 is possible over zero-free entire functions with fixed finite low jets and arbitrarily long blank windows. Fix T_n(z)=1-z^n, n>=1, lock through M>=n by H_0=[log T_n]_(<=M). Fix r>0 and R>r. For J>M take G_J=H_0+c_J z^J, c_J=epsilon r^(-J) with fixed epsilon>0. Then F_J=exp G_J is entire and zero-free and has exactly the prescribed jet through M by formal power-series composition. T_{G_J}(r)<=T_{H_0}(r)+epsilon/pi, since mean (cos J theta)_+=1/pi. On R the reverse triangle bound for positive parts yields T_{G_J}(R)>=epsilon (R/r)^J/pi-T_{-H_0}(R). Finally T_{G_J}(R)-T_{G_J}(r)<=V_J(r,R) by the fundamental theorem and (a+b)_+<=a_++b_+. Thus V_J grows without bound while T_{G_J}(r) stays bounded. This is a family, not one globally sparse function or a Fabry counterexample. It demonstrates why (6) or genuine radial information cannot be dropped, even after exact finite-jet locking. For a single monomial G=c z^J with c>0, V(r,R)=T(R)-T(r) exactly, so positive radial variation itself is not merely a crude artifact.

## 6. Verification and next gap

Exact serialized checker executed in the tool runtime: {"shiftVandermonde":108,"leadingJet":78,"exponentGap":2646,"cramerHadamard":2304,"negativeControl":30}. It checks integer exponential Vandermonde products, actual truncated evaluation determinants including their first coefficient and singular controls, geometric gap inequalities, and exact Cramer/Hadamard inequalities for integer matrices. Integer rotation variables in the determinant algebra tests are not asserted to be unit-circle samples; the analytic proof supplies that condition. Tests are finite regression, not the proof of (5)-(6). Lean/Lake not installed locally. The new Lean candidate is a finite scalar power-gap theorem and its shifted version; dedicated strict CI and named transitive axiom audit are provided, not claimed passed.

The decisive residual is still to extract k,s,r,h,S for one fixed hypothetical globally zero-density F with RHS(5)<T(r). The enlarged-prefix coefficient product is still present; the shift product may compensate it but no uniform implication is proved. The exact local geometric determinant and radial-variation charge provide a different optimization from derivative Wronskians. No claim of full proof, formalized analytic reduction, priority, external search or submission.
