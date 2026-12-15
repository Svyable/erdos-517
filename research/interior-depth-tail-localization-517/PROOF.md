# Interior radial depth and maximum-term localization

**WRITTEN supporting theorem and obstruction; unrestricted Erdős 517 remains open.** 2026-12-13.

## Scan / specification / gap ledger

Canonical Svyable/formal-conjectures AGENTS.md main blob 0e9ed03d43828254182649b4f99e02c3832305dd; exact FormalConjectures/ErdosProblems/517.lean main blob 41f277cb76d31a525d257cbb79e27149207ec11a. Read current PR inventory through #83, full #83 proof at 897b14f44461837e8aab52cb64a95f67c30d76b4, #82/#80/#76 descriptions. #83 base observed a2bccde5e47c13dd6e01292c54613df8a19fee38. No external research or GRH premise.

Apex: strictly increasing n_k, n_k/k tending to infinity, every a_k != 0, HasSum (a_k z^(n_k)) (f z) for every complex z imply every complex fiber is infinite. Existing written reduction: subtract a finite-fiber value, divide out the zero at 0 and normalize, factor the finitely many remaining zeros into P and integrate the logarithmic derivative of the zero-free quotient; exclude nonpolynomial F=P exp G of zero upper Taylor-support density. No new kernel certification of this reduction.

Ranked gaps: (1) global upper-density contradiction; (2) compare actual common-tail defect with forbidden quotient coordinates and derive required suppression; (3) locate nonnegligible common-tail defect at comparable degree despite the arbitrary enclosing-radius cost of #83. Attack (3) by discarding distant roots, charging capped radial depth by the actual coefficient deficit, and estimating recovery energy at a slightly larger circle. The resulting local bound is conditional on a bounded tail maximum index; falsify its extraction from sparsity and entireness alone.

## 1. Capped radial depth: no enclosing radius

Let F(z)=sum a_n z^n entire with a_0!=0. Fix r0>0, s>0, r=r0 exp(s). For an actual supported degree d let T_d=sum_(n<=d) a_n z^n, with roots alpha counted with multiplicities. Define
  L_d=sum_(n<=d)|a_n|r0^n,
  q_d=log(L_d/(|a_d|r0^d)) >= 0.

The exterior radial charge satisfies
  sum_alpha log^+(|alpha|/r0) <= q_d.                       (1)
Indeed by factorization and the identity that the circle average of log|r0 exp(i theta)-alpha| is log max(r0,|alpha|), the left side equals the circle average of log|T_d| minus log(|a_d|r0^d). The average is at most log L_d. To obtain the circle identity without a boundary assumption, first use a circle not passing through roots: expand log(1-w)=-sum_(n>=1) w^n/n for |w|<1, take real parts, and integrate termwise after factoring the larger of r0 and |alpha|. Extend inequality (1) to every r0 by continuity of both sides as radii approach r0 away from the finite exceptional set. No theorem about Fabry functions is used.

At a root define the capped depth
  h(alpha)=min(s,log^+(r/|alpha|)) = max(0,s-log^+(|alpha|/r0)).
Thus 0<=h<=s and sum h >= ds-q_d. Let B be the finite Blaschke product of ONLY the roots of T_d strictly inside |z|<r, rescaled by r. Boundary and exterior roots are omitted; h=0 there. Its constant modulus p satisfies
  log(1/p)=sum_(|alpha|<r) log(r/|alpha|) >= ds-q_d,
  p <= exp(q_d-ds).                                        (2)
The empty product is 1. Each omitted root has exterior charge >=s, hence the retained degree is at least d-q_d/s. This is meaningful even if one or several other roots have unbounded modulus.

For a collection of supported section degrees d_i use their monic lcm L; sum the same nonnegative capped depth with maximum multiplicities. At each root the sum of multiplicities minus their maximum is at most the sum of their pairwise minimums, by choosing a maximum owner (#83). The excess depth at that root is therefore bounded by s times this overlap. Summing and using the elementary gcd bound of #83 (T_j-T_i=z^b Q where b>d_i and gcd cannot contain 0) gives
  log(1/p_union) >= s( sum_i d_i - sum_(i<j) deg gcd(T_i,T_j)) - sum_i q_(d_i)
                  >= s(l N-l(l-1)W/2) - sum_i q_(d_i)        (3)
for l sections in [N,N+W], with p_union from ONLY interior union roots. This handles shared/repeated roots without multiplying their deep-root contributions repeatedly. Unlike #83, no radius enclosing the whole union is needed.

If a_d r0^d is a maximum term in absolute value among the first d+1 coefficients and K_d is the number of nonzero terms, q_d<=log K_d. More generally if |a_di|r0^di >= mu(r0) exp(-h0), mu the maximum over all coefficients, then q_di<=log K_di+h0. The clustered bound (3) thus has an explicit weak-leading-coefficient penalty; sparsity by itself does not bound h0. Choosing s=(log K_d+log(4d))/d for d>=1 at a prefix maximum gives p<=1/(4d). Since K_d<=d+1 this inflation is O(log d/d) (d tending to infinity).

## 2. Locate the defect by the actual tail maximum at the outer circle

Fix any finite interior root union as above, and A>all selected section degrees. Let t>0, r'=r exp(t). Suppose the tail from A is not identically zero. Choose b>=A maximizing |a_b|(r')^b over n>=A; it exists since the entire series is absolutely convergent at r' and its terms tend to zero. For n>b,
  |a_n|r^n <= |a_b|r^b exp(-t(n-b)).
For E_I=sum_(A<=n<=b)|a_n|^2 r^(2n), E_tail=sum_(n>b)|a_n|^2 r^(2n), sum the geometric series to obtain
  E_tail/E_I <= 1/(exp(2t)-1).                            (4)
Here E_I>0, and all sums refer to the actual infinite tail, not a locked jet.

Define H_j(w)=sum_(n>=0) a_(j+n)r^n w^n, delta_j=<H_j,1-conj(B(0))B> as in #83. On the unit circle |B|=1; multiplication by conj(B), followed by removal of negative Fourier coefficients, is an l2 contraction by Parseval (derive coefficient identity by absolute convergence, since B analytic across the circle). Project its output onto the actual supported starts A<=j<=b. With x_j=a_j r^j and x=x_I+x_tail, r^j delta_j=x_j-B(0) (Cx)_j and the reverse triangle inequality give
  (sum_(A<=j<=b,a_j!=0) r^(2j)|delta_j|^2)^(1/2)
      >= (1-p) sqrt(E_I) - p sqrt(E_tail).
This uses only interior roots: the functional annihilates analytic multiples of their polynomial because H=B V there and <B V,B>=V(0). It is not the full quotient of the original section when exterior roots are omitted.

Combining (4) gives a supported j in [A,b] with
  |delta_j| >= [1-p(1+(exp(2t)-1)^(-1/2))] |a_j|,           (5)
provided the bracket is positive. Otherwise the nonnegative trivial bound is all that is asserted. If every supported term were strictly below the positive bound, the finite nonzero energy sum would violate the lower bound.

For a single prefix-maximum degree d, take A=d+1, s as above, t=1/d. Then p<=1/(4d); exp(2/d)-1>=2/d, so (exp(2/d)-1)^(-1/2)<=sqrt(d/2)<=d for d>=1. Hence there is a supported j between d+1 and the outer-circle tail maximum b with |delta_j|>=|a_j|/2. In particular if the GLOBAL maximum index at r'=r0 exp(s+1/d) is >d and <=C d, the largest tail maximum is that index and this defect is at a comparable cutoff <=C d. No bound on the size of the next coefficient or on the largest section root was needed. No unconditional comparable-cutoff claim is made when b is enormous or the global maximum remains d.

## 3. Regular radii exist but do not localize the next tail

Write u=log r and let nu(u) be the largest maximum-term index of a nonpolynomial entire series. It is finite and locally bounded: on a bounded interval of u, absolute convergence at its right endpoint uniformly bounds all high-degree terms by numbers tending to zero, while a_0!=0 provides a fixed lower bound for mu. It is nondecreasing, since if n>m is maximal at u1, at u2>u1 its ratio to term m increases by exp((n-m)(u2-u1)). It tends to infinity: any fixed finite prefix is eventually dominated by a fixed nonzero coefficient of larger degree.

For every c>0 there are arbitrarily large u with d=nu(u)>=3 and
  nu(u+c log(d)/d) <= 2d.                                (6)
Otherwise for all large u recursively set u_(k+1)=u_k+c log(d_k)/d_k and d_k=nu(u_k); then d_k>2^k d_0. Since log x/x is decreasing for x>=3, the sum of the increments is bounded by c/d_0 sum_(k>=0) (log d_0+k log 2)2^(-k)<infinity. This contradicts local boundedness of nu at the finite limiting u. For c=7 the inflation in section 2 is within this increment for d>=3, as K<=d+1. However (6) does not give nu at the new radius >d.

Here is an entire counterexample to the inference of comparable tail maxima from global zero upper density, divergent reciprocal support, and (6) alone. Put S={0,1} union over integer k>=2 of {n: 2^k<=n<2^(k+1), k divides n}, also adjoining all anchors D_j=2^(2^j) for j>=1. The support density tends to zero: the number of terms below X in blocks k>=k0 is bounded by X/k0 plus O(log X), and the fixed smaller blocks contribute O(1) as X grows. Its reciprocal sum diverges since each full block contains at least 2^k/k-1 terms, each reciprocal >=2^(-k-1), giving a harmonic lower bound. The added anchors have zero density.

Define positive coefficients via c_n=log a_n on S, and zero coefficients elsewhere. For anchors set c_(D_1)=-1 and c_(D_(j+1))=c_(D_j)-j(D_(j+1)-D_j). For intermediate supported D_j<n<D_(j+1) set c_n=c_(D_(j+1))+(D_(j+1)-n)(j-1)-1. For the finitely many supported n<D_1 choose c_n<=c_(D_1)-1. The anchor lines c_(D_j)+D_j u have successive intersections u=j; hence the envelope for u>=1 is exactly anchor D_j on j-1<=u<j, with the later anchor chosen at equality (also j=1 on [0,1)). Intermediate terms lie strictly below the envelope: for u<=j, compare at u=j with lower anchor and use slope n>D_j; for u>=j compare with upper anchor using n<D_(j+1). The finitely many lower indices lie below for u>=0. The coefficients define an entire function: c_(D_j)/D_j tends to minus infinity by the recurrence (for each fixed T, all sufficiently late increments are <=-T times the degree increment), and intermediate coefficients are below the linear interpolation of the two anchor log coefficients, so c_n/n tends to minus infinity as well. The root test implies absolute convergence at every radius.

For every u in [j-1,j), all supported terms with D_j<n<D_(j+1) are strictly smaller than anchor D_(j+1) at u, by construction. The tail maximum index after D_j is therefore at least D_(j+1) (in fact equal there), and D_(j+1)/D_j tends to infinity. Thus no choice of a maximum-term radius produces a comparable tail after its current anchor at late scales. This series is NOT asserted to have finitely many zeros; this obstruction only kills extraction from sparsity and entireness alone.

## 4. Zero-free entire locked-window stress test

For integers d>=1, L>=1 let
  f_L(w)=exp(-sum_(k=1)^L w^k/k), F(z)=f_L(z^d).
These are genuinely zero-free entire and F(0)=1. The formal log identity shows f_L=1-w+O(w^(L+1)); its coefficient at L+1 is exactly 1/(L+1), by multiplying (1-w) by exp(sum_(k>L) w^k/k) as formal series. The actual coefficients h_n obey
  n h_n = -sum_(k=1)^min(n,L) h_(n-k)
from the differentiated exponential. Since h_0=1, h_1=-1, h_2,...,h_L=0, induction using L/n<1 for n>L gives |h_n|<1 for n>=L+1. Consequently the largest maximum-term index of F at r0=1 is exactly d (ties with constant), T_d=1-z^d, and the next supported term is at (L+1)d. At r=exp(s) every section root is interior and p=exp(-ds) exactly. Even arbitrarily small p cannot imply a comparable next supported tail. Global support proportion is <=1/d (uniform in cutoff up to the constant endpoint term), but not zero asymptotically for any fixed d,L: if L consecutive coefficients of f_L were zero, the recurrence forces all subsequent ones zero, making it a polynomial; nonconstant zero-free entire f_L cannot be a polynomial by the fundamental theorem of algebra. Hence the lower density is at least 1/(Ld). This is a varying-family stress test, NOT a fixed Fabry counterexample and not a falsification of the full conjecture.

## 5. Certification / residual

Exact finite rational regression checks capped depth product and root count bounds, weighted union overlaps for repeated roots, finite geometric tail bounds and the zero-free locked-window coefficient recurrence. These are arithmetic tests only. Lean candidates isolate the finite depth sum and the scalar half-defect implication, not the analytic factorization, Fourier projection, or regular-radius extraction. Local lean/lake absent; dedicated exact-head warning-as-error and named standard-axiom CI included. Report CI separately; no claim of success before observation.

Remaining decisive gap: exploit the SAME finite-fiber factorization P exp G to force tail maximum localization or use the skipped-index alternative to derive a density rebound. The entire sparse anchor example rules out any attempt to extract this solely from sparsity/entireness/regularity (6). The zero-free stress family rules out a uniform comparable-tail estimate from a finite density bound or arbitrarily small p at one section. Moreover a large interior-root functional does not by itself imply violation of #82's forbidden-coordinate constraints; a target-sensitive transport/suppression implication is still missing. No solution, certified analytic reduction, merge, registry action or upstream submission.
