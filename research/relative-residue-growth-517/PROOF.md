# Relative residue-growth pressure at the natural harmonic cutoff

2026-12-15. **WRITTEN supporting theorem and exact obstruction. Unrestricted Erdős 517 remains open. No novelty or kernel-certification claim.**

## Scan / spec / gaps

Read canonical Svyable/formal-conjectures AGENTS.md on main (blob 19f84f57875843da5acdab4b03d264e073ba605c) before proof work. Exact FormalConjectures/ErdosProblems/517.lean blob 41f277cb76d31a525d257cbb79e27149207ec11a; own Erdos517/Defs.lean blob 63197edf79ccb63958dc8e5515a92b76c4de302f. Own main 63694ece9ec11d2afb2df712e711b5bdfb64c859. Own root AGENTS.md returned 404. Read own README, recent PRs through #124, full #124 proof at 013b0bbc877f860d411548c0f3a194d6fa04912c (both exact-head workflows completed successfully; these do not certify its analysis), #88 arc recurrence and #98 thin residue jet proof; inspected related recurrence, residue and radial PR inventories, including #64's written Borel-independence route. No external search.

Exact apex: StrictMono n, n_k/k -> infinity, all a_k != 0, HasSum (a_k z^(n_k)) (f z) for every complex z imply every complex fiber of f is infinite. In writing this is equivalent to exclusion of a nonpolynomial entire F=P exp G with nonzero polynomial P, entire G and zero upper Taylor-support density. Subtract a hypothetical finite-fiber value, divide by the finite zero divisor with multiplicities and integrate the entire logarithmic derivative of the quotient; exponentiating gives the quotient up to a constant. Normal convergence of the given series follows from bounded terms at a larger radius and n_k>=k. Conversely enumerate infinite zero-density support in order. Subtracting a constant changes at most one index. These translations are not newly kernel-certified.

Backward gap order:
1. Positive GLOBAL upper support density for the same F, or a genuine entire counterexample.
2. #124 forces weighted p/2p row overlap in the near-monochromatic regime, but its overlap can be satisfied by a single thin lane. Seek a linear support charge at cutoff comparable to p times actual logarithmic amplitude.
3. Selected target: after factoring one harmonic, independently normalize each residue lane, charge its RELATIVE radial growth (not absolute magnitude or first-return occupancy) to actual support in that lane. Sum all charges, and transport them across radii without independence.
4. Remaining flip: under global sparsity, force many occupied lanes of the residual to have small relative radial growth at the same harmonic scale, or contradict the resulting joint marginal growth budget. Qualitative Borel occupancy does not establish this. The analytic argument below is self-contained and does not assume the earlier Borel classification or any GRH transfer.

## 1. Exact statement, including the cutoff

Let F be any nonzero entire function, r>0, p a positive integer, c a complex number, A=|c| r^p >= 1, and c r^p=A exp(i phi). Put B(z)=F(z) exp(-c z^p). Write the actual residue decomposition on the scaled disk

    B(r w)=sum_(a=0)^(p-1) w^a b_a(w^p),
    F(r w)=sum_(a=0)^(p-1) w^a f_a(w^p),
    f_a(v)=exp(A exp(i phi) v) b_a(v).

The b_a and f_a are entire by absolute convergence at every radius (or the root test). The decomposition is also the exact cyclic character projection: average B(r omega^j w) against omega^(-aj), omega=exp(2 pi i/p). Multiplication by the unit exponential preserves which lanes are identically zero and preserves the first index in each occupied lane. No lower bound on the magnitude of that index's coefficient is assumed.

For a nonempty lane write m_a=log M_ba(1), D_a=log M_ba(e)-m_a >=0, where M_ba(s)=max_(|v|=s)|b_a(v)|. Assign D_a=infinity for an empty lane. Define

    K=ceil(6 A),  N=p(K+1)-1,
    k_a=#{0<=j<=K : [v^j]f_a !=0},
    S_F(N)=#{0<=n<=N : [z^n]F !=0},
    C0=(1/2) log(96 pi).

Then the following unconditional written inequality holds:

    k_a >= (A-9 D_a-C0)_+ / log(512),
    log(512) S_F(N) >= sum_(a=0)^(p-1) (A-9 D_a-C0)_+.     (1)

The term is zero for an empty lane. In particular, for A>=16, if L lanes have D_a<=A/18, then

    S_F(N)/(N+1) >= L/(280 p).                              (2)

These bounds are for the ACTUAL Taylor support of the full F. No finite-jet equality is used to infer an infinite analytic tail. The scaling of each lane cancels from D_a: multiplication of b_a by an arbitrary nonzero constant has no effect. The theorem holds for every chosen harmonic, not just when it dominates the rest of the logarithm. In the finite-fiber setting take c=[z^p]G.

## 2. Relative maximum-growth controls the angular logarithmic deficit

Suppress the subscript a and let b be nonzero. Set m=log M_b(1), D=log M_b(e)-m. Convexity of log M_b(exp t) gives log M_b(e^-1)>=m-D. To see convexity directly, on any annulus subtract the affine function of log|v| interpolating the two boundary log maxima from log|b(v)|; the difference is subharmonic, is nonpositive on both boundaries, hence nonpositive inside. This can also be obtained by the maximum modulus principle applied to integer powers of b times integer powers of v and rational approximation of the slope.

Choose |v0|=e^-1 attaining the inner maximum. The unit-disk Poisson majorant gives

    log|b(v0)| <= integral P_v0(theta) log|b(exp(i theta))| dmu,
    P_v0 >= (1-e^-1)/(1+e^-1)>1/3,

where mu is probability Haar measure. For completeness, factor all zeros in the closed disk (finite in number for a nonzero entire function) and write b as their product times a zero-free analytic factor on a slightly larger disk. The harmonic log modulus of the latter obeys the Poisson formula. Each factor v-alpha, |alpha|<=1, has harmonic majorant log|1-conj(alpha) v| in the open disk, since squared moduli differ by (1-|alpha|^2)(1-|v|^2)>=0 and boundary moduli agree. For |alpha|=1 the formula follows by the log series at smaller radii and integrability of the boundary logarithmic singularity (or by dominated integration after excluding an arbitrarily small arc about the root). Thus boundary zeros cause no difficulty. Since m-log|b|>=0 on the unit circle, it follows that

    integral (m-log|b|) dmu <= 3 D.                         (3)

In particular (3) has no dependence on the first nonzero coefficient of b, unlike a Jensen estimate using that coefficient alone. All logarithms in the integrals are integrable.

## 3. Opposed arcs and an exact entire tail at K

In the v circle let E_+={cos(theta+phi)>=1/2}, E_-={cos(theta+phi)<=-1/2}; each has measure 1/3. Write f(v)=exp(A exp(i phi) v)b(v), and E=integral |f|^2 dmu>0. By (3), the average of log|b| on E_+ is >=m-9D; Jensen for the exponential gives

    E >= integral_(E_+) |f|^2 dmu >= (1/3) exp(A+2m-18D),
    integral_(E_-) |f|^2 dmu / E <= 3 exp(-2A+18D).         (4)

The latter uses |b|<=exp(m) and |exp(A exp(i phi) v)|^2<=exp(-A) there. No pointwise lower bound on b is required.

Let T(v) be the true degree-K section of f, and V=f-T. Parseval at radius e, using the actual entire f, gives

    ||V||_2^2 <= exp(-2K) M_f(e)^2
               <= exp(-2K+2e A+2m+2D).
    ||V||_2^2/E <= 3 exp((2e-1)A+20D-2K).                 (5)

It suffices to consider D<=A/9, since otherwise (1) is vacuous. With K>=6A and e<3, the exponent in (5) is <= -43A/9 < -4A; it is also <= -2A+18D. Hence ||V||_2^2<E/2 for A>=1. Exact orthogonality yields E_T=||T||_2^2>=E/2, so T has a nonempty actual support. The triangle inequality for the local L2 norm and (4)-(5) yield

    integral_(E_-) |T|^2 dmu <= 12 exp(-2A+18D) E.         (6)

The cutoff is the same for all lanes and depends only on A, not on their tiny absolute magnitudes or arbitrarily large first-return indices.

## 4. Support-count lower bound on a fixed arc (rederived from #88)

Let T be a trigonometric polynomial with k>=1 nonzero terms. For any real step h, its sampled sequence s_j=T(theta+v+jh) is a sum of k geometric sequences with unit bases lambda_l, including aliases. Form D_h(t)=product_l(1-lambda_l t)=sum d_i t^i. By elementary symmetric expansion |d_i|<=binom(k,i); the inverse formal series has coefficient |u_j|<=binom(j+k-1,k-1), by expanding the k geometric series and counting weak compositions. Multiplying the generating series of s_j by D_h gives a polynomial of degree <k. Therefore for L>=k

    s_L=sum_(i<k) q_i s_i,
    q_i=sum_(j=i)^(k-1) d_(j-i) u_(L-j),
    sum |q_i|<= R=k 2^k binom(L+k-1,k-1).

The coefficients do not depend on v. Choose L=16k and h=t/L for t in [-pi,pi]. For v in [-1/4,1/4], the first k samples lie within [-1/2,1/2] about theta because pi<4. Weighted Cauchy-Schwarz and integration in v show

    integral_(-1/4)^(1/4) |T(theta+v+t)|^2 dv
      <= R^2 integral_(-1/2)^(1/2) |T(theta+v)|^2 dv.

Average t over a full period; orthogonality makes the left side E_T/2. With theta the center of E_- (which contains this arc), normalized Haar integration gives

    integral_(E_-) |T|^2 dmu >= E_T/(4 pi R^2).

For k>=2, binom(17k-1,k-1)<=(34e)^(k-1)<102^(k-1): use the elementary coefficient bound binom(n,l)<=(en/l)^l, obtained from (1+l/n)^n<=exp(l). Also k<=2^k. Thus R<=512^k (including k=1, R=2). Combining with E_T>=E/2 and (6),

    2 k log 512 >= 2A-18D-log(96 pi).

Together with k>=0 and the vacuous cases this proves the first inequality of (1). Exact residue decomposition partitions the actual coefficients through N into k_a, proving the second. For D<=A/18, A>=16, use C0<4 and log512<9 to obtain k>=A/40. Since K+1<=6A+2<=7A, (2) follows. All estimates survive arbitrary phase and arbitrary rescaling of individual lanes.

## 5. Global upper density and deterministic transport across scales

Let F have zero upper support density, and let p_j,r_j,c_j be any sequence with A_j=|c_j| r_j^(p_j)->infinity. Then N_j->infinity and (1) implies

    (1/p_j) sum_a (1-9 D_(j,a)/A_j-C0/A_j)_+ ->0.

Consequently for every fixed eps in (0,1/9), the fraction of lanes with D_(j,a)<=(1/9-eps)A_j tends to zero. This is a normalized marginal-growth obstruction, not just the earlier weighted-overlap obstruction. It holds even for lanes whose absolute magnitudes are astronomically small. For fixed p it forces every occupied lane to have liminf D/A>=1/9.

The scale transport is exact. Fix p,c and write B(z)=sum z^a beta_a(z^p). Put t=p log r, O={a: beta_a not identically zero}, m_a(t)=log M_beta_a(exp t). Then b_a(v)=r^a beta_a(exp(t) v) and

    A(t)=|c| exp(t), D_a(t)=m_a(t+1)-m_a(t).
    9 sum_(a in O) min(D_a(t), A(t)/9)
        >= |O|(A(t)-C0) - log(512) S_F(N(t)).             (7)

Indeed (A-9D-C0)_+>=A-9 min(D,A/9)-C0. In particular the same lower bound applies without the min. Summing at t=t0+l, l=0,...,h-1, gives

    9 sum_(a in O) (m_a(t0+h)-m_a(t0))
      >= |O| (sum_l A(t0+l) - h C0)
         - log(512) sum_l S_F(N(t0+l)).                    (8)

This telescoping marginal bound needs no independence, no bounded-lane-amplitude premise, and no extrapolation of a finite jet. If delta=sup_(N>=N(t0)) S_F(N)/(N+1), A(t0)>=2, then the last term is at most 7 p delta log(512) sum_l A(t0+l). Thus many occupied lanes and genuine global sparsity force joint relative growth of the residual over an entire radial block. This is a new target for the Borel/Wronskian and nested-truncation routes: one needs an upper bound on that joint growth using the *same function* and a choice of p. A bound merely on max|B| at the endpoint is insufficient without a lower bound on the initial geometric mean of its lane maxima. No uniform return time has been inferred from occupancy.

## 6. Sharp scope checks and explicit obstructions

(a) F(z)=exp(A z^p) at r=1 has only one occupied lane, b_0=1, D_0=0. Exactly K+1 supported terms through N, density 1/p. Its normalized coefficient energy concentrates around k=A by successive ratio A^2/(k+1)^2, and its initial blank window has length p-1. The forced linear per-lane support scale is correct. No positive density independent of p can follow from this model.

(b) F(z)=exp(A z^p+epsilon z^(p+1)), p>=2, 0<epsilon^p exp(p+1)<=1/2. Every residue is occupied. For B=exp(epsilon z^(p+1)),

    b_a(v)=sum_(l>=0) epsilon^(a+lp)/(a+lp)! v^(a+(p+1)l).

Positive coefficients show M_ba(1)>=epsilon^a/a! and M_ba(e)<=2 exp(a) epsilon^a/a!, by geometric domination of the remaining terms. Therefore D_a<=a+log2<p for ALL lanes, even as epsilon->0. For A>=max(16,18p), (2) gives a positive density floor 1/280 at the common cutoff. This demonstrates why relative normalization improves any threshold on absolute lane amplitudes. These examples have true eventual density one by the elementary coprime semigroup argument.

(c) In contrast take q coprime to p, q>p(K+1), and F(z)=exp(A z^p+epsilon z^q), epsilon=exp(-2q/p). Then on |z|<=exp(1/p), the residual logarithm has sup <=exp(-q/p): near-monochromatic even on the enlarged disk. Every residue is eventually occupied, because j q for j=0,...,p-1 represent all residue classes. Yet for a!=0 the first term of b_a has degree j0=(j q-a)/p>=q/p-1>K, and D_a>=j0: factor out v^j0 and apply monotonicity of the remaining entire function's maximum modulus. Through N only the p-multiples occur. Initial blank length p-1, exact density 1/p at the cutoff, all lanes occupied globally, and almost all lanes have LARGE relative growth. The support eventually has density one because each sufficiently large integer is of the form jp+lq with j,l nonnegative (choose l in [0,p-1] by its residue). This is a genuine zero-free family, not a Fabry counterexample. It kills a direct inference of the many-slow-lanes hypothesis from qualitative occupancy plus an arbitrarily small global log remainder on the two relevant circles.

(d) Same-function cofinal version, adapting the #98 locked-jet mechanism to this new relative-growth criterion. Start with G_0=z, lock D_0=1 and disk radius Q_0=1. At stage j choose r_j>2Q_prev and r_j>j. For the preceding polynomial g=G_(j-1), choose L at least the previous lock and deg g so that the Taylor section P_L of exp g satisfies |P_L/exp g-1|<=eps_j/100 on |z|<=4r_j, eps_j=2^(-j-10). This is possible by uniform convergence and the positive minimum of |exp g|. The convergent log(1+w) series gives h=log(P_L/exp g), ord h>=L+1, sup_{4r_j}|h|<=eps_j/40. Every Taylor section h_M has sup_{2r_j}|h_M|<=eps_j/20 by Cauchy's geometric bound, uniformly in M.

Choose integer p>L, as large as needed, and A=p^2, so (L+1)/p<=1/j, sup_{2r_j}|g|/A<=1/j, and A(Q_prev/r_j)^p<=eps_j/4; also p>=2. Set K=ceil6A, N=p(K+1)-1, Q_j=r_j exp(1/p)<2r_j. Form G*=g+h_N+A(z/r_j)^p. Its exponential agrees through N with P_L exp(A(z/r_j)^p), so every supported degree through N lies in {a+pb:0<=a<=L,b>=0}. Earlier locks are unchanged. To ensure eventual occupancy and explicitly avoid asserting a global zero-density counterexample, choose J=(j+2)(N+1) and add a polynomial supported in N+1,...,J with arbitrarily small sup on Q_j (<=eps_j/4), making every coefficient of exp G* plus this new logarithm perturbation in that range nonzero. Sequentially, the Taylor coefficient at degree n is affine with slope 1 in the newly added logarithm coefficient of degree n; avoid its single forbidden value. Set G_j to this new polynomial and lock through J.

The increments are summable uniformly on each prior increasing disk, since h_N and the high monomial and the dense recovery have the displayed bounds. Uniform compact convergence (Cauchy's integral formula on larger disks also yields convergence of derivatives) gives an entire G. Subsequent changes preserve all locked jets and have total sup <=sum_{l>j} eps_l on Q_j. Thus the final F=exp G has F(0)=F'(0)=1 and is near-monochromatic at the cofinal radii, with residual logarithm o(A) uniformly on |z|<=Q_j. The log coefficient of degree p is A/r_j^p plus a possible h_N coefficient; the selected harmonic A/r_j^p is allowed by the theorem, and its difference from the actual coefficient is o(1) after scaling by r_j^p by Cauchy. Every residue modulo each p is occupied because of the dense recovery block after N. For a>L the corresponding f_a has order >=K+1, and so does b_a; hence D_a>=K+1. At most L+1=o(p) lanes can be slow. The prefix density at N is <=(L+1)/p ->0, but at J it is >=(J-N)/(J+1)->1. This is one fixed zero-free entire function and a precise obstruction to local extraction, even with full occupancy and near-monochromaticity at arbitrarily large radii. It is NOT a Fabry-gap counterexample. The use of global upper density across ALL recovery phases is indispensable.

## 7. Evidence boundary and next flip

Executed the final exact BigInt check.js body: 880 basis recurrences, 15,280 coefficient envelopes (128 aliased fixtures), 7,130 radix/cutoff checks, 7,090 harmonic-factor jet checks, 231 order checks (including 45 strictly late-return controls), 600 locked-jet checks and 3,588 clipped marginal checks; all passed. Repaired the initial late-return fixture from q=12p+1 to q=14p+1 because the original did not exceed its cutoff, and added an assertion that the late-return controls actually run. Replay: node research/relative-residue-growth-517/check.js. Exact arithmetic tests are regressions of finite algebra, not verification of the analytic Poisson/convexity/arc estimates or of the infinite construction. Local command -v lean and lake returned no executable; no analytic Lean declaration, warning-fatal build, transitive axiom audit or independent kernel replay for this theorem. Dedicated exact-head arithmetic workflow; report status separately. No external literature, GRH assumptions, priority claim, submission, merge or solved-status change.

Next flip: in the true global upper-zero-density hypothesis, establish a same-function upper bound for the relative lane-growth sum in (8) at an actual logarithmically active harmonic over a controlled radial block, or derive a contradiction from the many fast residual lanes using the nested power sums / logarithmic-derivative Hankel constraints. The unconditional support charge (1) is a written supporting result, not a certified reduction or resolution of the apex.
