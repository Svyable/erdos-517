# Logarithmic sampling: phase-averaged transport for every sparse section

**WRITTEN unconditional finite analytic theorem.** Not a proof of unrestricted #517, not a counterexample to it. No external search or outside proof dependency. Canonical AGENTS.md main blob 0e9ed03d43828254182649b4f99e02c3832305dd read; full target FormalConjectures/ErdosProblems/517.lean blob 41f277cb76d31a525d257cbb79e27149207ec11a. Research base 5cf834053745f20239324e5d5ca9f10b33d66ce3. Pinned Lean toolchain v4.35.0-rc2.

## Specification and gap ledger

The full problem asks whether every entire sum with strictly increasing exponents n_j, nonzero coefficients and n_j/j -> infinity has infinite fiber at each value w. Failure gives F=f-w=P exp G, P a polynomial and G entire, with nonpolynomial F and zero upper Taylor-support density. The factorization follows by dividing out the finitely many zeros and integrating the logarithmic derivative of the resulting zero-free entire function. Subtracting w changes only the constant coefficient. The converse is immediate for a nonpolynomial P exp G of zero upper support density (enumerate the nonzero coefficients). The full rigidity conclusion is still open.

Backwards: finite fiber -> nested polynomial sections and escaping root moments -> use every-scale sparsity to obstruct analytic repair of G -> contradiction. The chosen subproblem is logarithmic roots-of-unity transport, not an assumption of independence or GRH. Previous #41 at a3196af controls quadratic sampling uniformly in radius and phase, and gives a pointwise logarithmic falsifier at phase zero. #13 at bace86b gives reflected moment energy but does not bound the phase-averaged log error by Taylor sparsity. #38 at a662c86 treats weighted quadratic energy, #18 at 5b4f362 treats adjacent annuli. Main DYADIC-ANNULUS-WALL and RECIPROCAL-REFLECTION-DEFECT explain why cofinal sparse windows do not imply full zero density. BOREL-RESIDUE-RIGIDITY is qualitative residue occupancy, not a bound on return times; none of its external analytic claims is used. This attack proves a new bound for log sampling including circles through roots.

## Theorem

Let T be any nonzero complex polynomial of degree at most N >= 1 with k nonzero coefficients. Let Q = {q integer : N/2 < q <= N}, and define
```
J(r) = (1/2pi) integral log|T(r exp(i theta))| dtheta
L_q(r,theta) = (1/q) sum_{l=0}^{q-1} log|T(r exp(i(theta+2pi l/q)))|
V_q(r) = (1/2pi) integral |L_q(r,theta)-J(r)|^2 dtheta .
```
All integrals are Lebesgue integrals on a circle. At sampled roots the logarithm is infinite negative, on a finite phase set of measure zero; this does not affect the L2 identities.

For every integer H >= 1 and every r>0,
```
sum_{q in Q} V_q(r) <= 24(k+1) sum_{h=1}^H 1/h + 2 |Q|/H.
```
Consequently
```
sup_{r>0} (1/|Q|) sum_{q in Q} V_q(r)
  <= 48 (k+1)/N (1+log H) + 2/H.
```
For k=o(N), take H=max(1,floor(N/(k+1))). The right side tends to zero. This holds for any choice of the common radius after seeing T, including adaptive doubling cutoffs of the exact sections of one F. For any delta>0, the relative product measure of modulus-phase pairs with log error >delta is at most the displayed average divided by delta^2, by integration of the square over the bad set. No probabilistic independence assumption.

Important quantifier: supremum of the averaged variance, not the average of the individual supremum over radius for each q. The bound is not uniform in phase, and it does not bound a logarithm evaluated at an adaptively chosen bad phase.

## Proof, step 1: sparse angular root count

Remove any initial monomial z^m (does not change L_q-J); let d<=N be the remaining degree, with nonzero constant and leading coefficients. Constant polynomials have zero defect. Count all d nonzero roots with multiplicity. Every closed angular sector of width b in (0,2pi) contains at most d b/(2pi)+k roots.

To see this, first choose two bounding rays avoiding roots. On either ray, the variation of a continuous argument of T along positive radii has absolute net change at most k*pi. In fact, rotate the image by a phase so the imaginary part is not identically zero and has nonzero values at the two finite endpoints. This imaginary part on the ray is a real polynomial with at most k nonzero monomials. Such a polynomial has at most k-1 distinct positive zeros: divide by its smallest power of the variable, differentiate (at most k-1 terms), and apply Rolle inductively. Each crossing of a real-axis level of the unwrapped argument requires such a zero; net argument change greater than k*pi would entail at least k crossings. This bounds the net argument change, not the total variation.

Take the sector boundary between circles of small and large radii, traversed positively. The large arc contributes d*b+o(1), since the leading monomial dominates uniformly on the circle; the small arc contributes o(1), since the constant term dominates. The two straight radial boundaries contribute at most 2k*pi in absolute value. The change in argument is 2pi times the enclosed root count: factor T into linear factors, each of which winds once for a root inside and zero times for a root outside. Send small radius to zero and large radius to infinity. Finally enlarge the sector by arbitrarily small amounts to rays avoiding roots, proving the bound including endpoint roots. The same upper bound holds for every subset of the roots.

## Step 2: exact Fejer energy of every root subset

Write the arguments of the roots as phi_i. For any subset I of the multiset and integer M>=N, put A_j(I)=sum_{i in I} exp(i j phi_i). The Fejer kernel
```
K_{2M}(x) = |sum_{v=0}^{2M-1} exp(i v x)|^2/(2M)
          = sum_{|j|<2M}(1-|j|/(2M)) exp(i j x)
```
is nonnegative. Expanding the square proves the coefficient formula by counting pairs of indices, so
```
sum_{j=1}^M |A_j(I)|^2 <= sum_{i,l in I} K_{2M}(phi_i-phi_l).
```
Indeed the positive and negative frequency terms together have coefficient at least one for j<=M; the other terms are nonnegative squared magnitudes.

Fix i. On either side of phi_i partition angular distances in [0,pi] into bins of width pi/M (include any endpoint using closed arcs). By step 1 each bin contains at most k+d/(2M)<=k+1 roots. The bin at distance <pi/M has kernel at most 2M by the triangle inequality. In bin j>=1, the finite geometric sum gives K <= 1/(2M sin^2(x/2)) <= M/(2j^2), since sin(x/2)>=|x|/pi for |x|<=pi. Including both sides, the sum over l is at most
```
2(k+1) [2M + (M/2) sum_{j>=1} 1/j^2] <= 6 M (k+1).
```
Here sum 1/j^2<=2 by comparison to the integral of x^-2 from 1 to infinity. Multiplying by |I|<=N gives
```
sum_{j=1}^M |A_j(I)|^2 <= 6 M N (k+1).
```
No assumption about spacing, multiplicity, or independence beyond the sparse polynomial's sector count.

## Step 3: radial damping without a lost independence assumption

For each nonzero root alpha_i and common sampling radius r put u_i=|log(r/|alpha_i|)|, rho_i=exp(-u_i). The logarithmic Fourier moments are
```
B_j(r) = sum_i rho_i^j exp(i j phi_i).
```
For j>=1, use the exact identity exp(-j u_i)=integral_{u_i}^infinity j exp(-j t) dt, hence
```
B_j(r) = integral_0^infinity j exp(-j t) A_j(I_t) dt,
I_t={i:u_i<=t}.
```
The density j exp(-j t) integrates to one. Expanding the integral of |A_j-B_j|^2 proves the weighted square inequality |B_j|^2 <= integral j exp(-jt)|A_j(I_t)|^2 dt; it is an algebraic variance argument, not probabilistic independence. For M/2<j<=M, the density is bounded by M exp(-M t/2), whose integral is 2. The same subset I_t works for all j because the radius r is common. Apply step 2 pointwise in t and sum the finitely many frequencies:
```
sum_{M/2<j<=M} |B_j(r)|^2 <= 12 M N(k+1).
```
This is valid for every r, including r equal to root radii (u_i=0). This layer-cake step is the decisive transport bridge: it is not legitimate to apply the unweighted estimate directly to a different coefficient vector for every j.

## Step 4: exact log Fourier identity and alias variance

For a root alpha with argument phi and nonzero modulus, its logarithmic contribution on the r-circle is log max(r,|alpha|)+log|1-rho exp(i(theta-phi))|. For rho<1, expand the logarithm by integrating the geometric series and take real parts. For rho=1 the same cosine series holds in L2: partial sums have square-summable orthogonal coefficients, so are Cauchy in L2; the Abel sums converge in L2 to the same limit by dominated convergence of the squared coefficient series, and pointwise to the logarithm away from the root phase. Thus the logarithm has precisely those coefficients and mean zero for each root correction. Add the finite number of roots, plus the constant log modulus of the leading coefficient and the monomial contribution. The normalized discrete phase filter preserves exactly the frequencies divisible by q, by the finite geometric sum (and extends to L2 by the triangle inequality under the finitely many shifts). Consequently
```
V_q(r)= (1/2) sum_{h>=1} |B_(hq)(r)|^2/(hq)^2.
```
This is an equality, not a Taylor-tail approximation and not a statement about point samples at root phases.

For a fixed h take M=hN in step 3. The distinct frequencies hq lie in (M/2,M]. Thus
```
(1/2) sum_{q in Q} |B_(hq)|^2/(hq)^2
  <= (2/M^2) 12 M N(k+1) = 24(k+1)/h .
```
The residual h>H at each q is at most (N^2/(2q^2)) sum_{h>H} h^-2 <= 2/H, since |B_j|<=d<=N and q>N/2. Sum this with the first H bounds. Divide by |Q|=ceil(N/2) and compare the harmonic sum to 1+log H. This proves the theorem.

## Adversarial controls and proof boundary

For T=1-z^N at r=1, the exact moments are B_j=N when N divides j and zero otherwise. For g=gcd(q,N), the variance is g^2/(2q^2) sum_{l>=1} 1/l^2. The infinite point defect at theta=0 from #41 survives; no contradiction with L2 phase genericity. This is a genuine zero-free section, of exp(-z^N). For the dense T=(1-z)^N at r=1, B_j=N for every j and V_q>=1/2 at every q<=N; no density-free vanishing bound. Repeated roots are included in the sector count. Existing arbitrarily long blank-window and thin-annulus constructions are also consistent, since generic phase transport at sparse cutoffs is precisely what the theorem predicts.

For a hypothetical counterexample F=P exp G, apply the theorem to every exact nonzero Taylor section. k=o(N), so the estimate holds at all large degrees, not just a subsequence. At fixed radii where the sections converge with no zero on the circle, logarithms converge uniformly by the positive minimum and uniform Taylor convergence. At moving radii no such approximation is claimed; a relative-tail estimate or exact moment bridge would have to be proved. No statement about lower support density. There is no passage from finite log sampling to an entire-function contradiction in this note.

What remains: a quantitative **nested** small-value or Hankel defect that forces nonvanishing phase/modulus-averaged logarithmic error at some synchronized moving scales for a finite-fiber entire function, or an alternative way to turn generic phase transport and the stabilized low logarithmic moments into an obstruction to indefinite sparse repair. This cannot be inferred from qualitative residue occupancy or single-circle sampling, and is not yet proved. The result closes a logarithmic transport estimate, not the main analytic rigidity gate.

## Verification

Exact rational tests in check.py: 45 products of binomials with rational radii, signs, repeated roots, and cancellation of polynomial coefficients; 1,800 radial-frequency blocks; exact angular bin counts, dense wall, binomial alias amplitudes, tail and Jensen controls. Ran normal and optimized Python successfully. The local checker blob is a076a28bd7f2cb8e0248c2fbc0fab0e28e656d93. The tests are finite regression only. The standalone Lean candidate certifies only finite weighted variance algebra if it passes; local Lean/Lake unavailable, so no kernel certification or axiom-audit success asserted. Exact-head CI required. No historical priority, submission, solved-status change, external contact or merge.
