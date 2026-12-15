# Oversampled prefix rotation: residual variance and joint determinant budget

2026-12-13. WRITTEN supporting theorem, not an unconditional resolution of #517.

## Scope, scan, dependency ledger

Canonical AGENTS.md main blob 0e9ed03d43828254182649b4f99e02c3832305dd; unrestricted 517.lean blob 41f277cb76d31a525d257cbb79e27149207ec11a; HasGaps.lean blob 9e417ea87f7cc04b88e7e509d35db0f19eba90fb. Own main 5cf834053745f20239324e5d5ca9f10b33d66ce3. The exact target is: strictly increasing n_k, n_k/k -> infinity, all a_k nonzero, HasSum at every complex z, imply every complex fiber infinite. Subtract a finite-fiber value, remove its initial monomial/scalar, factor remaining finitely many zeros, integrate the entire logarithmic derivative of the zero-free quotient. This gives transcendental F=P exp G with F(0)=P(0)=1, G(0)=0 and support of zero upper density (equivalent to the original Fabry condition by counting between consecutive nonzero exponents). Conversely such a function falsifies the target at zero. This normalization is written and not newly kernel-certified.

Scanned open PRs through #65; read its full proof. Dedicated exact-head #65 CI 49072584457 and baseline 49072584251 at d6878adc9ec734788b785f8f7775ca6a6850fd8f both succeeded. The square prefix filter there has unit worst-case variance on frequencies rejected by the exact residue projection. This note removes the unit-variance wall by oversampling and derives a joint determinant budget for continuous rotations, at the explicit price of using a larger prefix Wronskian. No external independence claim or GRH premise is used. Ranked gaps: (1) contradict global sparsity for a fixed F; (2) control adaptive radius, genuine tail energy and enlarged-prefix determinant penalty simultaneously; (3) reduce the square-filter variance without losing control of the determinant penalty. We address (3); (1)-(2) are open.

## 1. Finite Fourier oversampling

Let q>N, prefix exponents 0=n_1<...<n_k<=N, V_(a,j)=omega_q^(a n_j), and k<=s<=q with k<q. For every s-element subset J of rows write X=V_J, A=X*X, D=det A. Give J probability D/Z with Z=binom(q-k,s-k) q^k; singular samples have probability zero. Here * is conjugate transpose. Cauchy-Binet follows by expanding the determinant and canceling repeated row indices, so sum_J D=Z (each k-row minor occurs in binom(q-k,s-k) samples, and V*V=q I). Write e_1 for the constant column coordinate and define the filter weights w=e_1^* A^(-1) X*. For a population vector v define c_J=e_1^* A^(-1) X* v_J. In particular the filter evaluates to 1 on the constant column, zero on other prefix columns.

For v orthogonal to ALL columns of V, set beta=||v||^2/q. On nonsingular J let b=A^(-1)X*v_J and e=v_J-Xb, so X*e=0. Let B be the Gram of the last k-1 columns (empty Gram determinant 1); let W replace the first column of X by v_J; let Z_J append v_J to X. Put a=det(Z_J*Z_J), d=det(W*W), and c=det(X*W). Orthogonal projection or block elimination yields

    c=D b_1,
    a=D ||e||^2,
    d=D |b_1|^2+det(B)||e||^2.                         (1)

To see the last identity, remove from v_J its projection onto the last k-1 columns. Its remaining vector is b_1 times the first column projected off those columns, plus e; these two vectors are orthogonal. Multiply squared norm by det B. The same argument gives D=det B times the squared norm of the projected first column, hence D<=s det B because the original first column has s unit entries. Thus

    D |c_J|^2 <= d-a/s.                                (2)

On singular samples a=0 and d>=0. Sum (2) over nonsingular samples, bounding by the sum over all samples. Cauchy-Binet on the replacement and augmented population frames gives

    sum_J d=Z beta,
    sum_J a=binom(q-k-1,s-k-1) q^(k+1) beta,

where a binomial with negative lower index is zero. In the second identity the augmented columns are orthogonal, with norms squared q,...,q,q beta; it also covers v=0. The mixed determinant expansion gives sum_J c=0, including singular samples since det(X*W)=0 if rank X<k. Therefore

    E c_J=0,
    E |c_J|^2 <= beta * k(q-s)/(s(q-k)).               (3)

Indeed divide (2) by Z and use the binomial ratio (s-k)/(q-k). No independence is assumed for the selected rows. For k=1 this is equality: there are no singular samples, D=s, det B=1 and (2) is exact. For s=q the filter is exact. For k=q only s=q is possible, and the filter is exact without the displayed ratio.

For a Fourier population v_a=omega_q^(a m), the output is identically 1 if m=0 modulo q and zero if m coincides with a nonconstant prefix residue. Otherwise beta=1 and (3) applies. More generally (3) holds for any linear combination of rejected Fourier residues, with beta the sum of squared folded coefficients by orthogonality. This is an operator variance estimate, not just separate coefficient bounds. In particular, with F entire, coefficients a_m, and E=sum_(m>N)|a_m|^2 S^(2m), the expected repair energy of the oversampled filter H_J is at most

    E_alias + theta (E-E_alias),  theta=k(q-s)/(s(q-k)),

where E_alias sums the actual terms m>N divisible by q. Terms in nonconstant prefix residues contribute zero; dropping them only enlarges the bound. The exact residue mean remains the same as in #65; by triangle inequality and Cauchy-Schwarz, the estimate controls the expected logarithm of the maximum of H_J on any smaller circle just as in #65. This finite result by itself does not bound the determinant of an s-rotation Wronskian. In particular if one uses a finite q and extended prefix exponents repeat modulo q, that Wronskian can be singular.

## 2. Continuous rotations: no alias, same sample for both budgets

Use independent integration variables z_1,...,z_s on the unit circle with normalized Haar product measure (only the BASE integration measure is a product; the determinant-weighted law is not independent). Let X_(i,j)=z_i^(n_j), where n_1,...,n_k are the actual first k supported degrees, n_1=0. Give the ordered tuple density det(X*X)/(s)_k where (s)_k=s(s-1)...(s-k+1). This is a probability: expand each k-minor and integrate using circle orthogonality, yielding k! per minor. Equivalently choose a uniform k-index subset I, give those k nodes density |det X_I|^2/k!, and integrate other nodes uniformly. All identities below are expectations for the SAME law.

For any positive exponent m outside the prefix, the replacement and augmented columns are orthogonal as functions on the circle. Exactly the same local determinant identity (1) applies. Integrated replacement mass is (s)_k, augmented mass is (s)_(k+1); when s=k the latter is zero. Mixed determinant expectation vanishes. Therefore

    E c(m)=0,  E |c(m)|^2 <= k/s.                     (4)

For m>0 in the prefix c(m)=0 identically, c(0)=1. The density and weights are invariant under simultaneous rotation of all sample nodes except that c(m) is multiplied by the rotation to the m-th power. Hence cross moments E[c(m) conjugate(c(l))] vanish for m!=l. For any square-summable coefficient sequence on degrees outside the prefix this gives a diagonal mean-square bound by k/s times coefficient energy (first finite truncations, then L2 limit). For entire F, H(z)=sum_i w_i F(z_i z) is defined almost surely, its Taylor coefficients are a_m c(m), and the expected energy E_H(S)=sum_(m>n_k)|a_m c(m)|^2 S^(2m) satisfies E E_H<=k E/s by nonnegative summation. For fixed R<S, B=(R/S)^(2(n_k+1))/(1-(R/S)^2), Cauchy-Schwarz gives M_H(R)<=1+sqrt(B E_H), and concavity gives

    E log^+ M_H(R)<=log(1+sqrt(B k E/s)).               (5)

All infinite series bounds use the true entire tail, not a finite truncation estimate.

For the Wronskian use the first s actual supported exponents n_1<...<n_s (s finite; F nonpolynomial), not first returns. Let D_s=det[z_i^(n_j)]_(1<=i,j<=s). It is nonzero almost everywhere: the determinant is a polynomial, nonzero by distinct exponent monomials in its expansion; a nonzero polynomial on a torus has zero set of measure zero by induction in variables and the finite number of roots in one variable. The weighted law is absolutely continuous with bounded density. Moreover

    E log |D_s| >= (log k!)/2.                         (6)

Proof: by the mixture representation and permutation symmetry of |D_s|, take the first k nodes under square determinant density, remaining nodes uniform. For fixed first s-1 nodes, the determinant as polynomial in z_s has leading coefficient equal up to sign to the determinant of their first s-1 exponents. For almost every such tuple this coefficient is nonzero. The circle average of log modulus of a polynomial is at least the log modulus of its leading coefficient: factor into linear factors and integrate log|e^(it)-alpha|, whose mean is log max(1,|alpha|) by the geometric logarithm series (at modulus 1 use integrability of log|sin(t/2)| and radial limits or direct integration). Repeated integration in the last s-k variables gives a lower bound log |D_k|. To justify integration, log determinants are bounded above by log(s!) by determinant expansion; apply Tonelli to the nonnegative difference from that bound. The successive lower bounds and the finite base integral show no negative infinite term survives. At the base, put p=|D_k|^2/k!, whose mean under unweighted product measure is 1. Then E_weighted log |D_k| = (log k! + integral p log p)/2 >= log(k!)/2 by x log x >= x-1, including x=0 by continuity. Thus (6) bounds the determinant penalty under exactly the same oversampling distribution used for (5). It requires no lower bound on individual minors or a first-return degree.

## 3. Joint Wronskian pressure, explicit cost of the improvement

For normalized F=P exp G define T(r)=mean (Re G(re^(it)))_+. For 1<=r<R<S, Delta=R-r, put B_P=max(1,M_P(R)), delta=min(Delta/2,1/(1+16 T(R) R/Delta^2)), and

    C_s=s! (e B_P)^s prod_(h=0)^(s-1) h! delta^(-h),
    v_s=sum_(j=1)^s n_j - s(s-1)/2,
    L_s=prod_(j=1)^s |a_(n_j)| prod_(i<j)(n_j-n_i).

For almost every tuple the Wronskian of the s rotations, after factoring exp G(z_i z) from column i, has initial term of order v_s and modulus L_s |D_s|: change the constant rotation basis using the inverse prefix matrix, then factor the leading monomials and falling-factorial Vandermonde. This reproduces #65's algebra for continuous nodes. For clarity, the Cauchy derivative bounds follow from |g_m| R^m<=4T(R) by Fourier orthogonality and mean Re G=0, then summing the derivative series inside r+Delta/2. On a delta disk the exponent variation is <=1, so the factored rotation derivatives have modulus <= e B_P h! delta^(-h). The H replacement column has derivative bound max(1,M_H(R)) h! delta^(-h). Expansion bounds the determinant and the replacement determinant by C_s and C_s max(1,M_H(R)). Since sum_i w_i=1, some |w_i|>=1/s. Solve the derivative equations by Cramer for that column, then average positive logarithms; the determinant's mean log modulus is >=log L_s + log|D_s|+v_s log r by factoring its zeros inside the circle and the same circle logarithm identity. A circle through zeros is handled by taking interior limiting radii. Hence

    T(r) <= log^+ M_H(R)+2 log C_s+log s
            -log L_s - v_s log r -log|D_s|.

Take expectations using (5) and (6) to obtain the joint inequality

    T(r) <= log(1+sqrt(B E k/s)) + 2 log C_s + log s
            -log L_s - v_s log r - (log k!)/2.         (7)

Here E is the genuine tail energy at S after the FIRST k exponents, and the determinant costs use the FIRST s exponents. The variance reduction k/s is real but not free: increasing s also increases the derivative budget and can introduce extremely small additional coefficients into L_s. For s=k, (7) recovers the square-filter estimate with no aliases. For k=1 the continuous filter is the ordinary average of s independent uniform rotations and (4) is equality on every positive degree, so a universal o(k/s) claim for this family is false. The finite k=1 equality also proves the factor in (3) cannot be uniformly reduced over all k.

Adversarial entire tests: take arbitrary a!=0, T=1+a z^m and F=exp([log T]_(<=M)) for M>=m. Formal Taylor composition locks the chosen coefficient and every blank degree through M, and F is zero-free entire. For k=1 and S tending to zero, the true energy is concentrated in the coefficient at m; the continuous expected repair energy is exactly E/s (by (4) equality for all degrees). The finite q version likewise asymptotically attains (3) when q does not divide m. This is a finite-jet adversary, not a globally sparse entire counterexample. Neither arbitrary blank windows nor phase cancellation give an extra universal variance gain. The reduction from unit variance to k/s is thus a controlled tradeoff, not an all-scale density conclusion.

## 4. Residual target and verification

Find k<=s, radii 1<=r<R<S for a single fixed normalized counterexample with zero upper density such that the right side of (7) is strictly below T(r), or derive a stronger inequality with smaller extended-prefix cost. The variance penalty is now explicit and jointly controlled with the determinant; no uniform first-return estimate is needed. It is not established that global sparsity forces favorable s/k, E, and L_s at the same radii. In particular the continuous filter is not the exact moving-modulus residue pressure in #63, and (7) does not justify substituting one for the other.

Exact finite checker executed in the tool runtime: {"normalization":2852,"mean":2852,"residual":2852,"variance":2852,"localIdentity":71751,"sharpK1":82,"zeroFull":585}. Integer Hadamard frames q=2,4,8 with all constant-containing prefixes, all oversample sizes, individual rejected columns and selected nontrivial orthogonal combinations test the algebra independent of numerical complex rounding. These frames are not claimed to be arbitrary Fourier rotations. Tests include singular samples, determinant identities, mixed means, augmented sums, the variance bound and sharp k=1/full-sample controls. Local lean/lake absent. Lean candidates are scalar residual and variance-factor algebra only; dedicated CI replays checker and audits named declarations under the pinned repository toolchain. Written analytic proof is not kernel-certified. No external search, priority claim, submission or solved-status change.
