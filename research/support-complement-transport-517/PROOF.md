# Support-complement transport for logarithmic frequency patterns

2026-12-13. WRITTEN supporting theorem and obstruction; not an unrestricted proof.

## Scan / exact spec / gap ledger
Canonical AGENTS.md main blob 0e9ed03d43828254182649b4f99e02c3832305dd; exact FormalConjectures/ErdosProblems/517.lean main blob 41f277cb76d31a525d257cbb79e27149207ec11a. Own main 5cf834053745f20239324e5d5ca9f10b33d66ce3. Read own recent PR inventory and #70 proof at 0706597f673fc93e8a0494c3ae34ba96405aba57; both runs 49099564119 and 49099564031 reported success for that head. Scoped PR searches for support complement / logarithmic derivative projection / leverage returned no matches. This is not a novelty claim outside own repo. No external search.
Apex: HasFabryGaps n, all a_k !=0, HasSum(a_k z^n_k) everywhere => every fiber infinite. Backwards: a finite fiber yields a nonpolynomial entire F=P exp G, normalized F(0)=P(0)=1, G(0)=0, support S with |S cap [0,N]|=o(N), by finite edits/shifts and factoring finitely many zeros and integrating the zero-free quotient's log derivative. Conversely such an F gives a counterexample at zero. This is the existing written reduction, not newly kernel-certified.
Ranked gaps: (1) global rigidity; (2) couple high log mode patterns to Taylor sparsity on the same scale, without angular-law or determinant costs; (3) uniform control of cancellation by the other logarithmic modes. This round establishes a deterministic quantitative (2) transport and exposes (3). No GRH theorem or hypothesis crosses.

## 1. Exact finite support-complement transport
Let D=z d/dz, U=P F, V=P DF-(DP)F, H=DG. Then V=U H identically by the product rule. Both U,V have support contained in A=S+{0,...,deg P}, so K_A(X)=o(X). Work at any radius r>0 using coefficients u_i=[z^i]U r^i, h_m=m g_m r^m, etc. No comparison between radii.

Fix N>=1, M>=0, Q subset [N,2N], and a finite distinct offset pattern B subset [0,M], of size t. For each b in B let v_b=(u_(i-b))_(i=0..M), with u_j=0 for j<0. Let L be their span in C^(M+1), dimension ell<=t (indeed ell=t by triangularity and u_0=1). Let K=|A cap [N,2N+M]|. For q in Q let P_q be the diagonal coordinate projection selecting i with q+i in A. Define tau_q as the trace of P_q compressed to L. For an orthonormal basis e_1,...,e_ell of L,

 tau_q = sum_j sum_(i:q+i in A) |e_j(i)|^2.

For each fixed i, q -> q+i is injective and there are at most K selected q. Summing gives

 sum_(q in Q) tau_q <= ell K.                 (1)

For any w=sum_j x_j e_j, Cauchy-Schwarz at each coordinate gives ||P_q w||^2 <= tau_q ||w||^2. Therefore for any epsilon in (0,1), except at most ell K/epsilon shifts (strictly fewer if nonempty and using tau_q>epsilon),

 ||(1-P_q) w||^2 >= (1-epsilon)||w||^2  for EVERY w in L.   (2)

This is simultaneous in all complex coefficients of the pattern, including coefficients chosen after q. No independence, assumptions on spacing, minimum coefficient, upper energy, or tail cutoff approximation. If M<=C N and t fixed, the bad count is o(N) under global zero upper density, uniformly in r, B and Q. If t grows, the actual condition is t K=o(N); not implied by Fabry alone. The conclusion is a count relative to the full band, not to an arbitrarily small Q.

## 2. Actual logarithmic cancellation cost
For each q let H_q(z)=sum_(b in B) (q+b)g_(q+b) z^(q+b), and R_q=U(H-H_q). The coefficient vector of U H_q at degrees q..q+M, weighted by r^(q+i), is exactly w_q=sum_b h_(q+b) v_b. Since V is supported on A, the coefficients of R_q outside A in this same window equal -w_q there. Thus for all good q,

 sum_(i=0..M) |[z^(q+i)]R_q|^2 r^(2(q+i))
   >= (1-epsilon) ||sum_b h_(q+b) v_b||^2.      (3)

One can restrict the left sum to q+i outside A without changing the proof. This is a lower bound on the TRUE remainder product, not a bound on the bare log remainder, and needs no unknown Taylor coefficients past the output cutoff 2N+M. All contributions to (3) are exact; it is valid for infinite-order G.

In particular B={0,d}, d<=M, a=||v_0||^2, c=||v_d||^2, b=<v_0,v_d> (linear in first argument). The right norm squared is
 a|h_q|^2+c|h_(q+d)|^2+2 Re(h_q conj(h_(q+d)) b).
It is at least (a-|b|^2/c)|h_q|^2 >= |u_0|^2 |h_q|^2: the shift v_d vanishes at coordinate zero. The exact quadratic form also retains destructive phases. The full trace identity in this case is tr(G^{-1}G_q), where G and G_q are the ordinary and masked Gram matrices, respectively; G positive definite. For real fixtures this equals (c a_q+a c_q-2 b b_q)/(ac-b^2).

Consequently a frequency pattern whose other logarithmic modes cannot pay a fraction 1-epsilon of its own convolution energy in the SAME window must occur at one of at most t K/epsilon exceptional shifts. This rules out a positive proportion of such isolated patterns in a band for one hypothetical Fabry finite-fiber function, with fixed t and M=O(N). It is not a claim that the actual dominant patterns are distributed among good shifts.

## 3. Sharp walls and entire adversaries
The trace factor ell cannot be removed in general: U=1, B={0,1}, Q=[10,20], M=2 and mask A={15,16,17} give total trace 2K (each selected index receives both coordinate charges). This is a finite linear-algebra sharpness fixture, not the actual support of U.

More importantly (3) cannot be turned into a contradiction by throwing away other log modes. For any cutoff L>=2 take the genuine zero-free entire F=exp([log(1+z)]_<=L), P=1. Through L, U=1+z, V=z, H has coefficients (-1)^(m+1) for 1<=m<=L. For B={0,1}, q>=2, M>=2, q+M<=L, every output coordinate is outside A in the window (actual F coefficients vanish there); the two-mode convolution has weighted coefficients h_q,0,-h_q r^2 at q,q+1,q+2. The other modes cancel them exactly since V=z through L. Its energy is r^(2q)(1+r^4), arbitrarily large at r>1. This is valid for arbitrarily long locked blank windows, not a Fabry counterexample and not a statement about a single fixed sparse entire function as L varies. No qualitative occupancy or finite-jet inference to infinite sparsity.

## 4. Evidence and residual
Exact BigInt regression: {"fixtures":600,"projections":8308,"good":5499,"locked":1320,"sharp":6}. Replay node check.js. It tests rank-two trace aggregation, exceptional counts, PSD of retained half-energy for all real/complex pattern coefficients (real symmetric PSD fixtures), and exact locked convolution cancellations; finite checks do not prove the general theorem. Lean candidate only weighted finite incidence and scalar rank-two Cauchy inequality. Local lean/lake unavailable; dedicated CI must verify exact head with warnings as errors and transitive axiom audit. No analytic theorem is kernel-certified here.
Residual: prove from global zero upper density and the full identity V=UH that enough true high-frequency patterns violate (3), or a new bound preventing the remainder's cancellation on most good shifts. A single sparse pattern may sit in the exceptional set; the other modes can cancel fully in finite jets. Neither obstacle has been removed. Unrestricted #517 remains open. No public submission.
