# Full-log marginal completion and fourth-order pressure alignment

**WRITTEN supporting theorems and obstruction; unrestricted Erdős 517 remains open.**
This cycle removes the need for an independently small prediction budget in one explicit full-symbol regime. A separate fourth-order tuple test selects genuinely log-active modes at polynomial mask cost. Neither regime has been extracted from global upper-density zero.

## 1. Pinned specification and backward ledger

Read canonical Svyable/formal-conjectures AGENTS.md on main, blob 19f84f57875843da5acdab4b03d264e073ba605c, before proof work. Exact FC FormalConjectures/ErdosProblems/517.lean on main, blob 41f277cb76d31a525d257cbb79e27149207ec11a. Own main base 63694ece9ec11d2afb2df712e711b5bdfb64c859, Defs.lean blob 63197edf79ccb63958dc8e5515a92b76c4de302f, Challenge.lean fb65a11cda9775b8f7163d59dab4c043d3ca3bb0, README and NOTES; own root AGENTS.md returned 404. Scanned own current PR inventory through #121, including #69, #73, #113, #114, #116, #119 and full #121 at 8e5557911b43941bb741f0d8378480706bd402bc. Both #121 exact-head workflows completed successfully (49457617700 ordinary Lean and 49457617777 exact arithmetic); neither certifies its analytic proof. Branch isolated from main. No outside search, external claim or GRH premise.

Apex: strictMono n, Tendsto (fun k => n k / (k : real)) atTop atTop, all a_k nonzero, HasSum (a_k z^(n_k)) (f z) at every complex z imply every complex fiber of f is infinite. Written equivalent rigidity target: exclude nonpolynomial entire F=P exp G, with nonzero polynomial P and entire G, whose actual Taylor support has zero upper density. Local normal convergence follows by bounding terms at a larger radius and n_k>=k. Subtraction of a value changes at most the constant coefficient. Remove finite zeros with multiplicity and integrate the entire logarithmic derivative of the remaining zero-free quotient; conversely enumerate the infinite zero-density support of a hypothetical counterexample. This direction is not newly kernel-certified.

Backward ledger, best first:
1. Exclude such an F, or construct a genuine globally zero-density finite-fiber counterexample.
2. Find common radii and actual support cutoffs where log pressure cannot be accommodated. #121 needs an independent upper budget for A_J and alignment of actual log-active modes with its high-order tuple masks.
3. Selected bridge: cancel the WHOLE actual exterior logarithm, so the comparison determinant is exactly 1 and the budget is automatic. Derive a pressure floor from positive marginal second/fourth moments, even without independent angles, and transport it to actual Fourier collision energies. For partial cancellation derive a cheaper fourth-order mask, together with a deterministic selection criterion over a log-active set rather than uniformly over a band.
4. Residual after this cycle: force the full-symbol collision and fourth-moment conditions at the same radii, or rule out the complementary concentration/coherence regime. Neither follows just by taking the number of rows o(N).

## 2. Exact full-log cancellation

On the unit circle use normalized Haar measure. At an exterior physical radius r>rho=max modulus of roots alpha_i of P (rho=0 for constant P), let m=deg P and normalize f(w)=F(rw)/(c r^m exp(G(0))) where c is the leading coefficient of P. Its boundary modulus equals that of O=exp H, H(0)=0, where

    h_n = g_n r^n - conjugate(sum_i alpha_i^n)/(n r^n),
    H(w)=sum_(n>=1) h_n w^n.

Indeed on |w|=1, |w-alpha/r|=|1-conjugate(alpha)w/r|; use the absolutely convergent log expansion. H is analytic past the closed disk. The exact row support is that of the ORIGINAL Taylor shifts of F, not of O.

For J>=1 let Psi be the column map of f,wf,...,w^(J-1)f in circle L2. It is injective since f is not identically zero. Let B=Psi*Psi, Phi=Psi B^(-1/2), and D_J=det B. The same Gram matrix is obtained from O because its boundary modulus agrees. Its first J Taylor rows form a triangular matrix of diagonal 1 since O(0)=1. Thus B dominates the Gram of this triangular matrix, and D_J>=1 by positive determinant comparison (conjugate by the inverse square root of the smaller matrix).

Set X=-2 Re H (a real bounded circle function) and K=Phi* exp(X) Phi. Multiplication by exp(X) exactly cancels |f|², so the monomial Gram becomes identity. Therefore

    K=B^(-1),    log det K=-log D_J<=0.                         (1)

No infinite determinant identity, Dirichlet envelope or independent recovery estimate is needed for (1).

## 3. Aggregate marginal completion (standalone theorem)

Let Phi be ANY isometry from C^J to circle L2, and X any real bounded function. Define C_l=Phi* X^l Phi and K=Phi* exp(X) Phi (positive definite). Let

    sigma²=tr C_2/J>0,
    kappa=(tr C_4/J)/sigma^4 >=1,
    b=tr((C_1)_-)/J,

where the negative part of a self-adjoint matrix is obtained by replacing its eigenvalues lambda by max(-lambda,0). Then b<=||C_1||_HS/sqrt(J) by Cauchy-Schwarz on eigenvalues. We claim that whenever b<=sigma/(4 sqrt(kappa)),

    log det K/J >=
       (sigma/(8 sqrt(kappa))-log(32 kappa))_+/(32 kappa)-b.    (2)

Proof: choose an orthonormal eigenbasis u_i of K. There is an exact positive joint law: first choose i uniformly, then sample theta with density |Phi u_i(theta)|². The marginal moments are tr C_l/J independent of the chosen eigenbasis. No independence of i and theta is assumed. Write E_i for conditional expectation. The global signed first moment is >=-b, and E|X|>=sigma/sqrt(kappa), by Holder:
E|X|² <= (E|X|)^(2/3) (E|X|^4)^(1/3).
Consequently E X_+ >= 3 sigma/(8 sqrt(kappa)). Set a=sigma/(8 sqrt(kappa)), E={X>=a}. Since E[X_+ 1_E]>=E X_+-a, Cauchy-Schwarz gives

    Pr(E)>=1/(16 kappa)=alpha.

For p_i=Pr(E|i), the average is >=alpha; at least a fraction alpha/2 of the i have p_i>=alpha/2 (bound all remaining p_i by alpha/2 and the others by 1). Their eigenvalues lambda_i=E_i exp X are >=exp(a) alpha/2. Every other eigenvalue obeys log lambda_i>=E_i X by scalar Jensen. Over ANY subset of eigenvectors the sum of their E_i X is bounded below by -tr((C_1)_-), because C_1 >= -(C_1)_-. If a-log(2/alpha)>=0, use the good fraction and that negative-part bound. If a-log(2/alpha)<0, use Jensen on all eigenvectors. This proves (2). Jensen itself follows by integrating exp(y)>=1+y after centering the variable. All expectations exist by boundedness.

For full cancellation (1), (2) gives the unconditional necessary inequality

    b >= (sigma/(8 sqrt(kappa))-log(32 kappa))_+/(32 kappa).    (3)

If b>sigma/(4 sqrt(kappa)) the same conclusion holds trivially since kappa>=1. If sigma=0, X=0 in all the column densities and the statement is vacuous. In particular sigma>=16 sqrt(kappa) log(32 kappa) forces b>=sigma/(512 kappa^(3/2)). This is signed, joint and amplitude-uniform in the stated regime. A small compressed negative first moment and bounded fourth-to-second ratio cannot coexist with large full logarithmic variance.

## 4. Transport to actual support collisions, with explicit infinite tails

Let U be the actual nonzero-row set of Phi through N, s=|U|, R the row projection on U, and eta=||(I-R)Phi||_HS². Use Fourier indices in Z (the columns are analytic). For l=1,2,4 let

    c_l=int X^l,     B0=||X||_inf,
    L_l²=sum_(i,j in U, i!=j) | Fourier_(i-j)(X^l) |²,
    E_l=L_l/sqrt(J)+(2 B0^l+|c_l|) sqrt(eta/J).

The prefix compression R X^l R-c_l R has HS norm L_l, by Fourier orthogonality on the actual rows. For the whole compressed moment subtract the retained contribution via

    Phi* X^l Phi - Phi* R X^l R Phi
      = Phi* (I-R) X^l Phi + Phi* R X^l (I-R) Phi.

Each term has HS norm <=B0^l sqrt(eta). Also ||Phi*(I-R)Phi||_HS<=sqrt(eta), since it is a positive contraction with trace eta. It follows that

    ||C_l-c_l I||_HS/sqrt(J) <= E_l.                          (4)

Thus b<=E_1 (c_1=0). If c_2>E_2, set

    S=sqrt(c_2-E_2),    K0=max(1,(c_4+E_4)/(c_2-E_2)^2).

By trace Cauchy-Schwarz, actual sigma>=S and kappa<=K0. The right side of (3) increases in sigma and decreases in kappa (on its positive region its numerator decreases and denominator increases). Combining (3)-(4) proves the explicit full-log collision floor

    E_1 >= (S/(8 sqrt(K0))-log(32 K0))_+/(32 K0).             (5)

This uses the entire H, not only a selected tuple. It requires no earlier written determinant envelope and no upper bound on A_J beyond the exact cancellation (1). In particular the following simultaneous regime is impossible for a single nonpolynomial F=P exp G as r tends to infinity:

    E_1=o(sqrt(c_2)), E_2=o(c_2), E_4=O(c_2²),
    c_4=O(c_2²).

Indeed c_2=2 sum |h_n|² tends to infinity since G is nonconstant, and K0 stays bounded. This gives a precise sufficient target for a full contradiction, but global zero upper density has not been shown to force this regime.

There is a finite-jet interface and a separate analytic tail control. Strip any zero of F at zero and let the degree-M Taylor section of the resulting function have nonzero roots beta_j with multiplicity. For 1<=n<=M the exact stabilized log coefficient satisfies

    n g_n = -sum_j beta_j^(-n)+sum_(alpha_i!=0) alpha_i^(-n).

Indeed the section agrees with the full Taylor jet, and the normalized logarithm of each polynomial factor is the sum of log(1-z/root) near zero. This is the same nested root-power-sum interface; no uniform bound on root returns or finite-jet control of the entire function is assumed. For R0>r, Cauchy's integral bound |g_n|<=M_G(R0)/R0^n gives the actual uniform tail bound for X truncated after frequency L:

    e_L <= 2 [ M_G(R0) (r/R0)^(L+1)/(1-r/R0)
                + m (rho/r)^(L+1)/((L+1)(1-rho/r)) ].

The zero-root term vanishes for rho=0. For each fixed radius and fixed l,
||X^l-X_L^l||_inf <= l(B0+e_L)^(l-1)e_L, by factoring a difference of powers. This bounds each Fourier coefficient and the Haar mean error, and hence L_l's error by sqrt(s(s-1)) times that bound. The actual leverage eta requires the actual Taylor tail (as in #114); it is not obtained from the stabilized logarithmic jet alone.

## 5. Fourth-order partial-log pressure, avoiding the high-order mask overhead

The full-symbol condition may fail by large kurtosis or correlated Fourier differences. For a separate partial-symbol test, fix distinct p_1,...,p_k>0 with no relation b dot p=0 for nonzero integer b with sum |b_j|<=4. Define the mask of all nonzero such frequencies b dot p, remove every retained row with a distinct retained row at a masked difference, and let R project on the remaining rows. Put tau=||(I-R)Phi||_HS², delta=tau/J. For arbitrary complex v_j let X=2 Re sum v_j w^(p_j), now a partial tilt, and set

    sigma²=2 sum |v_j|²,    B0=||X||_inf<=sqrt(2k) sigma.

If sigma=0 the result is immediate. Exact scalar compression gives R X R=0, R X² R=sigma² R and R X^4 R=c_4 R with c_4=3 sigma^4-6 sum |v_j|^4<=3 sigma^4. The fourth constant counts either two positive and two negative occurrences of one mode (6 arrangements) or one of each sign in two distinct modes (24 arrangements); all other terms are noncentral by relation exclusion. This does not assert joint angle independence.

For every unit vector supported on the good rows, the density of its circle squared modulus has these same moments. Holder gives E|X|>=sigma/sqrt(3), and zero first moment gives E X_+>=sigma/(2 sqrt(3)). At a=sigma/(4 sqrt(3)), Cauchy-Schwarz then gives Pr(X>=a)>=1/48=alpha. Thus R 1_{X>=a} R>=alpha R.

For B_E=Phi*1_{X>=a}Phi, let u be an eigenvector and a_u=||(I-R)Phi u||². The reverse triangle inequality gives sqrt(lambda(B_E)) >= (sqrt(alpha(1-a_u))-sqrt(a_u))_+. If a_u<=alpha/16 this is >=sqrt(alpha)/2 (use alpha<=1). Summing a_u=tau shows that at most 16 tau/alpha=768 tau eigenvalues lie below alpha/4. Since K=Phi*exp(X)Phi >= exp(a) B_E, at most m0<=768 tau eigenvalues of K lie below exp(a) alpha/4, by the min-max characterization of eigenvalues. The others contribute at least a-log(4/alpha) each to log det K.

For the low eigenvectors of K use scalar Jensen log lambda>=<Phi u,X Phi u>. Decompose v=R Phi u and w=(I-R)Phi u. The retained term vanishes, ||X v||=sigma||v||, and the two cross terms and the discarded term are bounded below by -2 sigma ||v||||w||-B0||w||². Summing over the low subset gives >=-2 sigma sqrt(m0 tau)-B0 tau. We obtain

    log det K >= J [sigma/(4 sqrt(3))-log 192]
                    -(96 sqrt(3) sigma+B0) tau.              (6)

Here m0 a<=64 sqrt(3) sigma tau and 2 sigma sqrt(m0 tau)<=32 sqrt(3) sigma tau. Unlike #121, this supplies a pressure proportional to l2 amplitude rather than the sum of absolute amplitudes; it needs only a fourth-order mask and constant logarithmic overhead. The loss uses actual negative first moments on the small eigenvalue subset rather than a worst-case exponential error per eigenvalue. Arbitrarily large coefficients are allowed.

For finite-fiber F use the written determinant envelope of #104/#113, log D_J(H+V)<=Q(H+V), Q(H)=sum n|h_n|², for the following PARTIAL tilt only. The exact Gram ratio is det K for V=sum v_j w^(p_j). With v_j=-h_(p_j), the Dirichlet square decreases by sum p_j|h_(p_j)|². Thus A_J=Q(H)-log D_J(H) satisfies

    A_J >= sum_j p_j |h_(p_j)|²
             + J [sigma(1/(4 sqrt(3))-(96 sqrt(3)+sqrt(2k))delta)-log 192],
    sigma²=2 sum_j |h_(p_j)|².                              (7)

This uses one determinant and a single A_J. It has a written dependency on the earlier envelope, unlike (1)-(5); it is not a newly kernel-certified theorem.

## 6. Weighted actual-log alignment with polynomial mask cost

Let D be ANY finite nonempty set of positive candidate frequencies, and give it a probability mass function with max atom beta. Enumerate tuples with the product of these auxiliary weights, not an assumption about actual coefficients or angles. There are M<=30 k^4 nonzero integer forms b with l1<=4, by enumerating ordered signed words of lengths 1 through 4. For each form b and fixed integer t, holding all but a nonzero coordinate fixed permits at most one value solving b dot p=t. Hence the total tuple weight satisfying it is <=beta. The relation-bad weight is <=M beta. For each actual prefix row the weight of tuples on which it is removed is <=(s-1)M beta. Weight this bound by row leverage and add eta, the original tail leverage. Then the weight of tuples failing relation exclusion or delta<=u is at most

    M beta + (eta/J+(s-1)M beta)/u.                          (8)

In particular define u=1/[8 sqrt(3)(96 sqrt(3)+sqrt(2k))]. If eta/J<=u/4 and beta<=u/(4Ms) (s>=1), the bad weight is at most 3/4. This gives actual log-active selection: take D={p>=p_min: |h_p|>=a} for any a>0, a finite set by absolute convergence. If |D|>=4Ms/u, uniform weights on D satisfy the hypothesis, and there is a good tuple with sigma>=sqrt(2k)a. By (7),

    A_J >= k p_min a² + J [sqrt(2k)a/(8 sqrt(3))-log 192].   (9)

Equivalently, under the explicit tail condition, a smaller A_J forces fewer than 4Ms/u such active modes. The required active-set size scales polynomially in k (O(s k^(9/2))), rather than the high-order near-maximal mask cost of #121. It makes no claim that enough actual log energy is diffuse or that the selected tuple captures most of Q(H). It is a bounded selection bridge, not global alignment.

## 7. Adversarial controls

(a) Genuine zero-free entire F(w)=exp(A w^q), q>J, A>0. All multiples of q and only those degrees occur; each function has upper density 1/q, not zero. Its initial blank window can be arbitrarily long. The squared Taylor coefficient ratio at consecutive multiples is A²/(n+1)², hence for large A the coefficient energy is concentrated near n/A=1 (compare geometric tails outside any fixed relative band). At r=1, H=A w^q and full X=-2A cos(q theta). The actual shifted columns are orthogonal by residue separation and have identical norm. Their compressed first moment C_1=-2A mu(A) I, where mu(A) is the mean cosine under normalized density exp(2A cos theta). For every fixed d>0, the weighted mass on cos theta<=1-d is at most exp(-A d) divided by the positive Haar measure of cos theta>=1-d/2. Therefore mu(A)->1 as A->infinity. The actual second moment also concentrates, and kappa->1; the first moment is emphatically NOT small. This controls (3)-(5), showing why sparse local rows and concentrated Taylor energy cannot replace weighted collision control. Also the active logarithmic spectrum consists of one mode, so (9)'s diffuseness is not automatic.

(b) A fixed infinite-order zero-free concentration control. Take q_j=2^j q for j>=0, q>=1, G(z)=sum_j exp(-q_j²) z^(q_j), F=exp G. Uniform convergence on every compact follows by comparing exp(-q_j²+q_j log R) with exp(-q_j²/2) eventually. At r_j=exp(2q_j), the logarithmic amplitudes are exp(q_j²-(q_i-q_j)²); the total ratio of all other amplitudes to that of q_j is bounded by 2 sum_(n>=q_j/2) exp(-n²), tending to zero. Thus even on cofinal radii of one entire G, relative log concentration can defeat the active-set selection. Positive coefficients and the first mode imply that F has all multiples of q and no others in its support. In particular it is NOT a globally sparse counterexample. It has infinite order since max log|F(r_j w)|>=G(r_j)>=exp(q_j²), whereas r_j^C=exp(2C q_j) for every fixed C.

(c) The l2 pressure in (6) cannot be replaced by near-maximal l1 pressure using fourth-order relation exclusion alone. For arbitrary k choose d>2(30k^4), and choose p_j in [d,2d-1] relation-free to order four by the uniform incidence bound (8) for relations only. There exist signs e_j in {-1,1} with sup|2 sum e_j cos(p_j theta)|=O(sqrt(k log(k+1))). Proof: for each fixed theta enumerate independent auxiliary signs. cosh y<=exp(y²/2) follows by comparing power series using (2n)!>=2^n n!, so the mgf is <=exp(2kt²); exponential Markov in both directions gives tail <=2 exp(-u²/(8k)). Use an equally spaced grid of 16kd points (take d=60k^4+1), derivative bound <=4kd and nearest-grid distance <=pi/(16kd) to lose at most 1. At u=sqrt(8k log(4*16kd)), union bound gives bad sign probability <=1/2. The resulting supremum is o(k), whereas l1 amplitude is 2k. For an actual isometry take J=1 and F=exp(A w^q) with q>8d, as large an A as desired, and a sufficiently long prefix to make eta arbitrarily small. All nonzero prefix differences are multiples of q and none is in the fourth-order mask; the chosen tilt has no actual log amplitude here. The compression log determinant is at most the supremum of X. The obstruction concerns a universal upgrade of the mask theorem, not a counterexample to #121 or to Fabry. Signs are an auxiliary existence proof, not an independence claim about the actual data.

## 8. Verification and residual

Executed exact BigInt checker check.js in this run: 1,884 tuples, 1,072 relation-free tuples, 4,288 fourth-moment comparisons, 315,870 scalar compression entries, 11,872 uniform and 11,872 weighted form-incidence checks, 270 small discrete moment laws, 538 event bounds, 959 perturbation/ratio checks. The paired modes (1,5) and (1,3) have equal variance and different fourth moments. Independent check-aggregate.js executed 12,000 finite families, of which 9,880 satisfied the global mean premise (5,707 nonzero means), with 9,880 each global event, conditional event-count and negative mean-penalty checks; 2,120 excluded. All executed assertions passed. Replay: node research/fourth-moment-alignment-517/check.js and node research/fourth-moment-alignment-517/check-aggregate.js. These test exact finite algebra and marginal bounds, not analytic convergence or the unrestricted theorem. Dedicated exact-head workflow follows the existing #121 checkout policy. Local command -v lean/lake yielded no executable; no Lean declarations changed, no new kernel replay or transitive axiom audit. The written analytic proof is not certified by ordinary repository CI.

Next flip: force the E_1,E_2,E_4 collision-and-tail conditions and bounded normalized fourth moment in (5) on the same actual circles using global zero upper support density, or show failure of those conditions entails positive upper density at a transported scale. The full-log route now needs no independently small A_J, but it has NOT established this extraction. Long blank windows, sparse support on a finite horizon and diffuse moduli alone do not imply weighted collision smallness or moderate kurtosis. No Borel classification or GRH transfer used as an unproved premise. No outside search, third-party contact, submission, merge, novelty or solved-status claim.
