# Nested exact repair-defect obstruction

**WRITTEN obstruction, not a resolution of unrestricted Erdős 517.** 2026-12-13.

## Scan and pinned target
Canonical Svyable/formal-conjectures AGENTS.md main blob 0e9ed03d43828254182649b4f99e02c3832305dd; exact FormalConjectures/ErdosProblems/517.lean main blob 41f277cb76d31a525d257cbb79e27149207ec11a; research base 5cf834053745f20239324e5d5ca9f10b33d66ce3. Read all PR titles through #75, latest PR metadata, #75 files and repository README/toolchain. First principles only, no external literature or GRH assumptions.

Apex: for strictly increasing n with n_k/k -> infinity, nonzero a_k and HasSum (a_k z^(n_k)) (f z) for every complex z, every complex fiber is infinite. Existing written reduction: finite fiber -> normalize F=P exp G with F(0)=1, G(0)=0, nonpolynomial and upper support density zero. This reduction has not been re-certified here.

Backward gap ledger: (1) global positive upper support density of nonpolynomial P exp G; (2) force actual repair costs across all scales of one fixed function; (3) test whether simultaneous root/multiplicity constraints in the quotient by each Taylor section yield nonvanishing projected defect along selected sparse windows. Attack (3). PR #75 eliminates repairs at one root using Euler derivatives. PR #74 constructs same-function local coherence adversaries, while #54/#56 use root-sample budgets. The new target is exact simultaneous vanishing at *all* roots with full multiplicity, at infinitely many nested sections, preserving all previous congruences exactly. No claim of priority beyond the scanned scope.

## 1. Exact theorem

There exists one fixed zero-free entire nonconstant F=exp G, with G entire, F(0)=1, F'(0)=1, increasing integers d_k<M_k<d_(k+1), and nonzero c_k, such that:
* M_k/d_k -> infinity;
* T_k = sum_{n<=d_k} [z^n]F z^n has degree exactly d_k, and all its roots have modulus > k;
* [z^(d_k+1)]F=c_k; every coefficient of index d_k+2 through M_k vanishes;
* F-c_k z^(d_k+1) is divisible by T_k in the ring of entire functions (all root jets through multiplicity minus one vanish);
* upper Taylor-support density is one, lower density zero.

Consequently, in the finite-dimensional quotient identified with the root-jet space of T_k, the actual class of F belongs to the span of the unique actual repair monomial, and the orthogonal projection onto its complement is zero for ANY positive definite inner product. This remains true for all k simultaneously. This is not a Fabry counterexample.

## 2. Two elementary interpolation facts

For a polynomial B whose distinct roots beta are nonzero, with multiplicities m_beta, specifying the derivatives through m_beta-1 at each beta determines exactly one polynomial of degree less than deg B. Indeed the difference of two interpolants is divisible by B and has smaller degree, hence is zero. Domain and codomain have equal finite dimension, giving existence. The interpolation map is linear, so on any fixed disk its supremum norm is at most a fixed constant times the maximum of the input jet magnitudes (expand in its finitely many coordinate basis polynomials).

Given fixed old roots inside |z|<R and fixed disjoint small disks around them inside |z|<R and avoiding 0, choose rho>0 such that |z|>=rho throughout these disks. For any polynomial H and integer N, interpolate -H(z)/z^N on those disks at the roots of B. Cauchy's derivative estimates on fixed circles and the preceding linear bound yield a polynomial Q of degree <deg B with
    B divides H+z^N Q,
    ||z^N Q||_R <= C (R/rho)^N ||H||_R.
Here C depends only on B,R and the disks, not H,N. If B=1 take Q=0. No conditioning bound uniform in B is asserted.

Conversely, given distinct new nodes alpha outside |z|>R, disjoint from the roots of B, and specified analytic target germs L_alpha near each alpha, interpolate (L_alpha(z)-H(z))/(z^q B(z)) through the required jet order. Choose fixed small circles around the new nodes on which |z|>=rho_new>R and B is nonzero. For the resulting polynomial W_q, again by Cauchy and the finite interpolation map,
    ||z^q B W_q||_R <= C_new (R/rho_new)^q -> 0.
All constants here are fixed before q varies. Adding z^q B W_q to H matches all new target jets exactly, preserves old B-jets, and leaves the Taylor jet through q-1 unchanged. This is the analytic small-norm lift of the algebraic Bezout identity in NestedRepairDefect517.lean.

## 3. Inductive construction

Begin G_0=z, lock Taylor coefficients through M_0=1. At stage k>=1 let G_prev be the previous polynomial logarithm and B the product of all previous section polynomials (B=1 initially). Assume G_prev already has all old log-jet constraints. Every B-root is nonzero since all previous sections have constant coefficient one. Choose R>k+1, larger than the previous disk radius, with all old nodes strictly inside R/2. All future changes at this stage will be bounded by 2^(-k) on the disk of radius R. Fix a radius S>2R. Fix the old interpolation disks and constants of section 2.

Write M=(k+2)d and j=d+1. Choose an exponential rate A so large that A>(k+2) log(max(1,R/rho))+2 in the old-interpolation bound (any A>2 when B=1). For any sufficiently large integer d, the degree-d Taylor section of exp G_prev approximates it on |z|<=S with error O(exp(-2Ad)): apply the Cauchy coefficient bound on a fixed disk of radius U>S exp(2A+1) and sum the geometric tail. This uses the previous polynomial only, with no uniform bound on its growth required.

Choose d also so that d>(k+2) max(1,M_prev). Make a polynomial perturbation of G_prev of the form sum_{n=M_prev+1}^d t_n z^n B(z), as small as desired on |z|<=U, such that every Taylor coefficient of its exponential at indices M_prev+1,...,d is nonzero. To see this, choose the t_n successively, each arbitrarily small: the nth coefficient changes by exactly t_n B(0), since the exponential has constant coefficient one, and coefficients below n are unaffected. At most one forbidden t_n value occurs per step. Denote the perturbed polynomial by H. It preserves old log jets and Taylor locks. Choose its perturbation small enough that the exponential stays uniformly bounded on U independently of d (e.g. perturbation norm <=1), and that the logarithm perturbation on R is <2^(-k-3). The same Cauchy tail estimate now holds with a constant independent of d and of this small perturbation.

Let T be the degree-d Taylor section of exp H. Its degree is exactly d. The exponential has a positive minimum on the disk S, uniformly bounded below over these small perturbations of G_prev. Thus, for d sufficiently large, T has no root on the closed disk S, by the pointwise inequality |T-exp H|<|exp H| there. Choose c nonzero sufficiently small that |c| S^j <= exp(-2Ad). Put V=T+c z^j. The ratio V/exp H is uniformly within O(exp(-2Ad)) of 1 on S, so the convergent power series log(1+w) defines a single holomorphic logarithmic correction L=log(V/exp H) there with norm O(exp(-2Ad)). It vanishes to order >=d+1 at zero because V and exp H agree through degree d. Its degree-M Taylor section H_0 therefore also vanishes to order >=d+1 and has norm O(exp(-2Ad)) on the disk R, by Cauchy and S>2R. The polynomial H+H_0 exponentiates to V through degree M.

This initial truncation might spoil old root constraints. Apply the first interpolation fact with N=M+1 to H_0, producing H_1=H_0+z^(M+1)Q divisible by B. Its norm on R is bounded by
    C' exp(-2Ad) (1+(R/rho)^(M+1)).
By the fixed choice of A this tends to zero with d; select d large enough that the bound is <2^(-k-3). Thus H_base=H+H_1 retains all old log constraints and exponentiates to V through M. Every choice of d above the finitely many stage-dependent thresholds works, because the perturbations and c can be taken arbitrarily small afterwards.

Now the new roots alpha of T are outside S, nonzero and distinct from the old nodes; allow arbitrary multiplicities. Near each alpha choose a local holomorphic logarithm L_alpha of c z^j: take any logarithm of c alpha^j at alpha and add j log(1+(z-alpha)/alpha). Use the second interpolation fact with H_base and q>M to add z^q B W_q of norm <2^(-k-3) on R. Define the result as G_k. Then exp G_k and V agree through degree M, and the jets of exp G_k at every root alpha of T through multiplicity minus one agree with c z^j. This follows from exp(u)-exp(v)=(u-v) times a holomorphic germ. All old log constraints remain exact. Append T to B for the next stage; record d_k=d, M_k=M, c_k=c. The norm of G_k-G_prev on R is <2^(-k).

## 4. Passage to the infinite limit

The disks increase and exhaust C, and the sum of the increment bounds is finite, so the polynomial logarithms converge locally uniformly to an entire G (Cauchy's integral formula, or termwise integral convergence on each compact disk). Every locked Taylor jet and old log constraint is retained in the limit by Cauchy's derivative formula on a fixed small circle. Consequently F=exp G is genuinely entire and zero-free, with F(0)=1 and F'(0)=1. For each k the actual degree-d_k Taylor section is exactly T_k, and F-c_k z^(d_k+1) vanishes through the full multiplicity at every root. Dividing by T_k removes only removable singularities, hence yields an entire quotient. Nonconstant F is not a polynomial: a nonconstant complex polynomial has a root.

Let S(N)=#{0<=n<=N : [z^n]F !=0}. At N=M_k, S(N)<=d_k+2, so S(N)/(N+1)->0. At N=d_k, every index M_(k-1)+1,...,d_k was forced nonzero, and d_k>(k+2) M_(k-1), so S(d_k)/(d_k+1)->1. In particular the *upper* density is one, not zero. No inference about the Fabry conjecture from this construction is valid.

## 5. Scope and decisive remaining gap

The construction falsifies any proposed positive lower bound on the quotient projection defect solely from (i) one fixed entire zero-free function, (ii) an unbounded nested sequence of sparse windows, (iii) one repair per window, (iv) exact simultaneous root/multiplicity conditions and escape of all section roots, even when all prior constraints persist. It does NOT refute bounds assuming genuine global zero upper density or bounds exploiting the density-one recovery blocks used here.

Next attack: prove a uniform *recovery* cost for actual sections of a hypothetical globally zero-upper-density F, rather than a positive projection defect along arbitrary selected scales. A useful target must quantify a positive density rebound at a cutoff determined by each real sparse window, with controlled dependence on the same function's growth and root geometry. It must not simply assert a lower bound on defect at a later unspecified good scale. The example shows why lower density and nested exact local constraints alone are inadequate.

Lean candidate proves the algebraic simultaneous lifting identity from an explicit Bezout relation (not the analytic small-norm or infinite-limit construction). Exact finite-field CRT regressions are arithmetic tests only, not complex analytic evidence or kernel proof. Local lean/lake unavailable. Dedicated exact-head strict CI and transitive axiom audit included; no pass claimed until checked. No external search, merge, priority claim or publication.
