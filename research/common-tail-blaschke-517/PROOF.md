# Common-tail reflected defect: clustered section unions and support-projected second moments

**WRITTEN supporting theorem and finite-jet obstruction, not a resolution of unrestricted Erdős 517.** 2026-12-13.

## Scan, spec, backwards gap ledger

Canonical AGENTS.md on main blob 0e9ed03d43828254182649b4f99e02c3832305dd, exact FormalConjectures/ErdosProblems/517.lean main blob 41f277cb76d31a525d257cbb79e27149207ec11a. Own research base 2f19faa7aa973f3b54aea2545438aa4435981ead. Read all PR titles through #82, recent #54–56, #58, #62, #76, #78–82 descriptions and #82 full proof at 947a5042fd601cc0205333b2599f241fbda5363e. No external sources or assumptions of GRH.

Apex: strictly increasing natural n_k with n_k/k tending to infinity, every a_k != 0, and HasSum (a_k z^(n_k)) (f z) for all z, imply every complex fiber of f is infinite. Existing written reduction: subtract a finite-fiber value, remove initial power of z, normalize constant to one, factor the remaining finitely many zeros into P and integrate the zero-free logarithmic derivative. The resulting nonpolynomial F=P exp G has zero upper Taylor-support density; conversely such F gives a counterexample by enumerating its infinite support. Not re-certified here.

Backward gaps ranked: (1) global positive upper support density; (2) turn the actual repair annihilators into a quantitative defect *lower* bound on the same F; (3) extract enough joint root constraints without cyclic packets and without repeatedly counting common roots. #82 provides almost full individual quotient annihilators through a comparable cutoff, but their actual targets can be zero. #56 treats covariance of joint root samples; this round instead uses a *single common later tail*, exact gcd overlap of sections and a bounded reflected functional on the joint jet space, followed by a support-projected second moment over all possible common tail starts. Distinguish the complete common-tail remainder from #82's masked target: these are NOT interchangeable.

## 1. Multiplicity union without root separation

Let F(z)=sum a_n z^n be entire, a_0 != 0, and T_d its actual Taylor section through d. Select distinct supported cutoffs d_1<...<d_l in [N,N+W], N>=1. Write L for the monic least common multiple of the T_d_i, with multiplicity of each root equal to the maximum multiplicity among the sections. All roots are nonzero.

For i<j, T_d_j-T_d_i = z^b Q(z), where b is the first actual support after d_i and b<=d_j. Every common root with its minimum multiplicity divides Q, because it is nonzero. Since deg Q=d_j-b, we get
    deg gcd(T_d_i,T_d_j) <= d_j-b <= d_j-d_i-1 <= W.
This is exact even for repeated roots; adjacent supported sections are coprime. For a given root with section multiplicities m_i, choose one index of maximum multiplicity. Then sum_i m_i-max_i m_i equals the sum of its min overlaps with that owner over other indices, hence is bounded by the sum of min overlaps over all unordered pairs. Summing over roots yields
    D:=deg L >= sum_i d_i - sum_(i<j) deg gcd(T_d_i,T_d_j)
             >= l N - l(l-1)W/2.                                    (1)

Automatic clustering: let k>=1 be the number of supported cutoffs in [N,2N) for an integer N>=1. Put h=ceil(sqrt(k)), l=floor(k/h), split the N integer positions into h consecutive bins of sizes differing by at most one, and take l supported cutoffs in a bin with at least l (pigeonhole). We have h<=N since k<=N, l>=1, l<=h and W<=ceil(N/h)-1<=N/h. Formula (1) gives D>=l N/2. In particular l tends to infinity along any sequence of dyadic blocks with k tending to infinity. If the supported reciprocal sum diverges, such dyadic blocks exist at arbitrarily large N: a uniform bound k<=C would bound the reciprocal sum in [2^j,2^(j+1)) by C/2^j, a summable series. The Fejer-summable lane is handled separately in the own repo; the present theorem only uses divergence when claiming arbitrarily many clustered sections. Global Fabry sparsity gives k=o(N) but does not itself give k tending to infinity at every N.

## 2. A reflected common-tail functional

Choose R>0 containing all roots of L in |z|<=R, and r=tau R, tau>1. This R is section-dependent. Write beta for roots of L divided by r with multiplicities. The finite product
    B(w)=product_beta (w-beta)/(1-conj(beta) w)
is holomorphic on a disk strictly larger than the unit disk, with |B|=1 on |w|=1, by expanding squared magnitudes of numerator and denominator. Write B_0=B(0), p=|B_0|=product |beta| <= tau^(-D)<1. There are no zero beta. Let <U,V> be the normalized unit-circle integral of U conj(V), linear in U, and ||U||_2 its norm. Absolute Taylor convergence on the unit circle proves Parseval directly by integrating monomials.

Define
    k_B=1-conj(B_0) B,   ell(U)=<U,k_B>.
Then ||k_B||_2²=1-p² (use ||B||_2=1 and <B,1>=B_0). If U vanishes at all beta to their multiplicity, U=B V with V holomorphic on a neighborhood of the closed disk (cancel the removable zeros). Directly
    <B V,k_B> = B_0 V(0)-B_0 <B V,B> = 0,
since |B|=1 and <V,1>=V(0). Thus ell(U) depends only on the full joint jet data modulo L(rw), without inverse Vandermonde factors in the circle norm. The jet-to-functional map is explicit: interpolate the jets by S of degree <D, then ell(U)=ell(S). Existence follows by dimension: kernel of the jet map on degree <D consists of multiples of L(rw) and is zero; its range has dimension D. This does not assert bounded conditioning of S in the monomial-coordinate norm. Reflection appears in the denominator 1-conj(beta)w, not an assumption on section symmetry.

For integer b>max d_i define the actual common normalized tail
    H_b(w)=sum_(t>=0) a_(b+t) r^t w^t
          =(F(rw)-T_(b-1)(rw))/(rw)^b
with removable value H_b(0)=a_b. Every section has constant nonzero, so its quotient multiplication by z is invertible. Thus its full jets of H_b are obtained from the actual remainder of F-T_(b-1) by division by z^b in that section quotient and rescaling z=rw. Overlaps are automatically consistent because the same entire H_b is used. Put delta_b=ell(H_b).
From
    delta_b=a_b-B_0 <H_b,B>
and Cauchy-Schwarz,
    |a_b| <= |delta_b| + p (sum_(n>=b)|a_n|² r^(2(n-b)))^(1/2).   (2)
If the common tail vanishes modulo every selected section then delta_b=0, so its normalized energy is >= |a_b|² tau^(2D). More generally, (2) gives a quantitative defect lower when the actual tail energy is below that level. There is no assumption that the full common remainder vanishes merely because an individual masked projection in #82 is zero.

## 3. Support-projected second moment across tail starts

The pointwise energy ratio in (2) could be enormous. Instead keep the same cluster and r fixed, fix A>max d_i and write
    x(w)=sum_(j>=0) a_(A+j) r^(A+j) w^j,    x_j=a_(A+j) r^(A+j).
This is entire in w and square summable on the unit circle. Define Cx as the nonnegative Fourier part of conj(B) x. Its jth coefficient is
    (Cx)_j=sum_(t>=0) conj(B_t) x_(j+t).
The identity follows by absolute convergence; ||Cx||_2<=||x||_2 follows from Parseval for the full Fourier series and deletion of the negative coefficients, because |B|=1. In particular no independence assumption is used.

Writing b=A+j, the actual common-tail defects satisfy the simultaneous exact relation
    r^b delta_b = x_j - B_0 (Cx)_j.                            (3)
Let S={j>=0:x_j!=0}. Coordinate projection P_S fixes x and cannot increase the l2 norm. Apply the reverse triangle inequality to P_S of (3):
    (sum_(b>=A,a_b!=0) r^(2b)|delta_b|²)^(1/2)
         >= (1-p) (sum_(b>=A)|a_b|² r^(2b))^(1/2).             (4)
This is an all-supported-tail-start lower bound for one common cluster and one F, not a typical-phase statement or a bound averaged over unsupported indices. In particular, if x!=0 there is a supported b>=A with |delta_b| >= (1-p)|a_b|; otherwise every individual squared term would be strictly smaller and so would their sum (absolute convergence, at least one positive term). Since A may be arbitrarily large for a fixed cluster, such starts occur arbitrarily far out for every nonpolynomial F. The same conclusion holds for a finite tail, provided x!=0. It is not claimed that b is comparable to the selected cutoffs.

For an explicit finite window [A,C0], split x=x_I+x_tail at C0, and keep only the supported output indices of I. The same argument gives
    (sum_(A<=b<=C0,a_b!=0) r^(2b)|delta_b|²)^(1/2)
       >= (1-p) E_I^(1/2) - p E_tail^(1/2),                   (5)
where E_I=sum_(A<=n<=C0)|a_n|² r^(2n), E_tail=sum_(n>C0)|a_n|² r^(2n). If every supported b in I has |delta_b|<=eta|a_b| with 0<=eta<1-p and E_I>0, then
    E_tail >= ((1-p-eta)/p)^2 E_I
           >= ((1-eta)tau^D-1)^2 E_I                          (6)
(the quantities squared are positive). Thus suppressing common-tail defects at ALL actual starts in a finite window forces a shared exponential recovery energy charge. This is one joint l2 budget, not a sum of independent pointwise Cauchy-Schwarz costs. Entireness gives all sums finite on the fixed r; no moving-radius upper bound is inferred.

For a single cutoff b the tail energy might be huge, but (4) rules out hiding every actual supported tail-start defect simultaneously by that mechanism for a fixed cluster. Formula (5) measures the exact price of deferring the defect beyond a chosen finite cutoff. It does not yet force a number of nonzero recovery coefficients, because a few arbitrarily large weighted coefficients may supply that energy.

## 4. Adversarial finite-window controls

No comparable-cutoff defect lower bound follows from root-union size alone. Pick any finite collection of actual polynomial sections with constant one, at distinct supported degrees d_i in a short window. Let L be their lcm, and choose an additional repair exponent M>max d_i. Add c z^M to the largest section, obtaining U=T_M with c nonzero chosen so U(alpha)!=0 at every root alpha of L: each root forbids only one value of c. Choose b>M and a nonzero a_b, and any further finite cutoff H>=b. Prescribe polynomial jet V=U+a_b z^b through H, including all the blank coefficients. The truncated formal log G_0 of V through H exists (V(0)=1) and exp G_0 has exactly that Taylor jet. For each root alpha choose a local analytic log of U, possible by a convergent log(1+w) series near alpha. Interpolate the required log jet corrections divided by z^(H+1) at all roots through their maximum multiplicity. This gives a polynomial W of degree <D by the injective equal-dimension jet map. Put G=G_0+z^(H+1)W and F=exp G. It is zero-free entire, retains all the sections and locked Taylor coefficients, and F-U vanishes modulo L. Thus the only supported start in (M,H] is b and delta_b=0 exactly. One may take arbitrarily many close sections with arbitrarily small finite support density, e.g. support {0,N,...,N+l-1,M,b}, l=o(N), and arbitrarily long later blank windows. The resulting F must pay the actual energy charge (6), which is not a contradiction. This is a varying entire-function construction, not an unrestricted Fabry counterexample. The earlier #76 construction already obstructs selected-scale local positivity with one fixed F; here the emphasis is a common tail across a cluster and the second moment over its actual starts.

The finite-interval energy condition cannot simply be erased: already for B(w)=(w-beta)/(1-beta w), beta rational nonzero in (0,1), H(w)=w-beta has ell(H)=0 despite nonzero constant and a single subsequent coefficient. All finite formulas are compatible with this cancellation; (4) detects the nonzero next supported start.

## 5. Certification and residual

Lean candidates isolate the exact maximum-multiplicity owner charge and reverse norm budgets with all hypotheses explicit. They do not formalize the complex polynomial gcd/lcm, circle Fourier projection, analytic jet maps or unrestricted reduction. Local lean/lake unavailable (checked executable paths). Dedicated exact-head strict warning and named transitive axiom audit follow the existing workflow. Finite checker compares actual gcd/lcm degrees over a finite field, actual clustering bounds, rational Blaschke coefficients, contraction, support-restricted energy and finite-window squared implications using exact BigInt arithmetic. This is computational evidence for finite identities only.

Residual: couple (5) with #82's actual *masked* quotient transport, or control the exponentially large recovery energy at the same enclosing radius through the global upper-density hypothesis and a bound on admissible tail-start lag. No proof that a defect from (4) lies in a low-cost comparable-cutoff window, nor that a large joint functional necessarily appears in the individual forbidden coordinates. This is the next named gap, not a solved conjecture. No literature search, GRH premise, priority, merge, registry or upstream action.
