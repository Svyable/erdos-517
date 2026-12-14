# Support-matched prediction rectangles and compound-Poisson recovery

**WRITTEN supporting theorem and obstruction. Not a resolution of unrestricted Erdős 517.**

## 1. Scan, exact target and gap ledger

Canonical Svyable/formal-conjectures AGENTS.md on main: blob 0e9ed03d43828254182649b4f99e02c3832305dd. Exact FormalConjectures/ErdosProblems/517.lean: blob 41f277cb76d31a525d257cbb79e27149207ec11a. Own Challenge.lean: a8f5f31c4ca8ac8cf3e0569374ecec127e31af83; README: 8e66fb5345132acf546ea1c15dc366a03d7995cb. Own root AGENTS.md returned 404. Scanned current own PR inventory through #104, read the full #104 proof at 60a907f3a503e4b42578faca12305bf0b4965825 and reviewed #98–103. #104 dedicated finite replay 49288872171 and ordinary Lean run 49288872004 both succeeded. Neither certifies the written analytic theorem. No external search, outside proof or GRH premise used.

Apex: if strictly increasing natural exponents n_k satisfy n_k/k -> infinity, all a_k != 0, and the series sums to f(z) at every complex z, then each complex fiber is infinite. Existing written reduction: a finite fiber gives, after subtraction of the value and removal of its finite zero divisor, a nonpolynomial F=P exp G whose actual Taylor support has zero upper density. Conversely such a function gives a counterexample at zero. Neither reduction direction is newly kernel-certified here.

Backward skeleton: exclude such F; bound joint prediction recovery below the actual spectral demand; obtain a contradiction from global upper support sparsity. #104 uses the uniform maximum rectangle degree JK and a J-fold/K-fold sumset mask. Its exact gap is extracting small actual Taylor and reciprocal recovery tails below that threshold. This cycle attacks the loss in the rectangle bound: retain row-column compatibility and a positive exact degree distribution, including a one-frequency lower-tail charge independent of distant log frequencies. Show strict asymptotic improvement and an entire same-function stress test. Do not infer that the new charge alone supplies a global contradiction.

## 2. Prediction setup and dependency

Use the exterior normalization from #104: for r beyond every root alpha of P, let s_n=sum alpha^n and h_n=g_n r^n-conj(s_n)/(n r^n). Put H(w)=sum_(n>=1) h_n w^n, O=exp H, V=exp(-H). Both are analytic past the closed unit disk and have constant one; O has the same circle modulus as the original F normalized by its geometric mean. If F is zero-free and F(0)=1, O(w)=F(rw). In general outer-factor support is NOT identical to actual Taylor support. The exact support mask below refers to O and V, and therefore is an actual Taylor-support mask in the zero-free case.

Write a_n=[w^n]O and v_n=[w^n]V. For k>=0,s>=1 the prediction graph has entries

    R_(k,s)=sum_(j=0)^(s-1) a_(k+s-j) v_j
           =-sum_(j=s)^(k+s) a_(k+s-j) v_j.                   (1)

The second equality is the positive-degree coefficient of OV=1. For contraction by x in (0,1], the entry becomes x^(k+s) R_(k,s). Let D_(J,K)(x)=det(I+R_(J,K)(x)* R_(J,K)(x)), where the first J columns and first K rows are used. At x=1 abbreviate D_(J,K). Infinite marginal determinants D_J(O)=D_(J,infty) and D_K(V)=D_(infty,K) follow from reciprocal reflection, by (1) applied with O,V exchanged.

We use the written graph/log-determinant identity of #103/#104, at the pinned #104 head, with the same hypotheses:

    D_(infty,infty)(x)=exp Q(x),
    Q(x)=sum_(n>=1) n |h_n|^2 x^(2n).

For clarity, its analytic justification is the Hilbert-Schmidt graph of O H_- over H_-; each column is bounded by ||O||_inf times the corresponding reciprocal tail, so finite graph determinants converge in trace norm. With L multiplication by H on analytic Hardy space, [L*,L] is positive trace class with trace sum n|h_n|^2 by its Hankel entries. The Toeplitz compression of O/conj O is T=e^(-L*)e^L. Unitarity and the graph projection imply tr log(I+RR*)=-tr log(T*T). The positive path M(u)=e^(uL*)e^(-uL)e^(-uL*)e^(uL) is T_u*T_u, has a uniform positive lower bound on [0,1], and M-I and M' are trace class. Differentiating tr log M by the resolvent integral and cyclically grouping the conjugates gives -2u tr[L*,L]; integrate from zero to one. The same argument with H(xw) gives the stated identity at x. Full operator/trace-limit details are in #104 section 2; this is reuse of that written proof, not a new Lean-certified dependency.

Put Q=Q(1), A_J=Q-log D_J(O), B_K=Q-log D_K(V). Both are nonnegative. The joint determinant inequality of #104 can be rederived by splitting finite columns into A,B and projecting rows by P_K. The Schur complement ratio is det(I+B*(I+AA*)^(-1)B). For x=Bz, completing the square gives

    x*(I+AA*)^(-1)x=min_y(||x-Ay||²+||y||²)
                     >=min_y(||P_K x-P_K A y||²+||y||²).

Compare PSD matrices and pass to the Hilbert-Schmidt limit; then

    D_(infty,infty) D_(J,K) >= D_J(O) D_K(V),
    A_J+B_K >= Q-log D_(J,K).                                (2)

These identities concern actual analytic functions, not arbitrary finite jets.

## 3. Exact matching degree mask

Let S and T be the actual supports of O and V, respectively, including 0. For k in {0,...,K-1}, s in {1,...,J}, allow an edge (k,s) if BOTH conditions hold:

    exists j in [0,s-1] with j in T, k+s-j in S;
    exists j in [s,k+s] with j in T, k+s-j in S.

If either fails, (1) makes R_(k,s)=0. In particular an edge requires some i in S in [k+1,k+s], and some j in T in [s,k+s]. One can further delete edges if exact finite-jet arithmetic shows cancellation in R_(k,s); this only strengthens the mask. Edge weight is k+s. Define Dset to be the total weights of all matchings of the allowed finite graph (including the empty matching), and D*=max Dset. A matching has distinct row and column endpoints. This is an exact finite combinatorial object; it need not be computed by listing all matchings when only an upper bound on D* is needed.

A nonzero l-by-l minor must contain at least one nonzero permutation product, hence a matching. All products in that minor have the same degree sum of row and column indices. The squared minor scales by x^(2d) under radial contraction, d its matching weight. The maximal possible weight for l pairs in a complete rectangle is l(J+K-l)<=JK. By finite Cauchy-Binet, the rectangle determinant therefore has a polynomial expansion in x² with nonnegative coefficients supported on Dset, and D*<=JK. This is stronger than merely intersecting [0,JK] with JS and KT (one may also retain that intersection for zero-free functions as in #104).

For example, if a_n=0 for L<n<=J+K-1, every row k>=L is zero by the first formula (1). With ell=min(L,J,K),

    D* <= ell (J+min(L,K)-ell).

This follows by maximizing the sum of the largest ell available row and column indices; the maximum as a function of l<=ell is attained at ell. The simpler bound D*<=L(J+K-1) also holds, including L=0. More generally use the actual active row and column indices and sum the largest equal numbers of them, or solve the maximum-weight matching. No claim that every allowed matching produces a nonzero minor is made.

## 4. Positive coefficient transport and exact degree law

Let lambda_n=n|h_n|². Thus Q=sum lambda_n<infinity. Write

    exp(sum_n lambda_n t^n)=sum_(d>=0) C_d t^d.

All coefficients are nonnegative. The full graph determinant expansion into squared minors has precisely these coefficients: as finite rectangles increase, every minor weight is retained, the sums are monotone, and Hilbert-Schmidt determinant convergence identifies their generating series for 0<x<=1 with exp Q(x). Group by d and use uniqueness of convergent power series at t=x². Therefore the coefficient of any rectangle is at most C_d and is zero outside Dset. In (2) this gives

    A_J+B_K >= -log Pr(X in Dset),                             (3)

where Pr(X=d)=e^(-Q) C_d. Here is the exact probability interpretation, with no independence premise about Taylor coefficients: on finitely supported sequences (m_n) of nonnegative integers give weight e^(-Q) product lambda_n^(m_n)/m_n!, using 0^0=1. Summing over sequences supported in the first N coordinates gives exp(-Q+sum_(n<=N) lambda_n), tending to one. Group the weights by X=sum n m_n to obtain precisely the stated distribution. In particular the marginal m_p has Poisson mass e^(-lambda_p) lambda_p^j/j!, by summing all other coordinates. This auxiliary law follows solely from the exact positive determinant generating function. It has mean sum n lambda_n=M and variance sum n² lambda_n=W, finite here by analyticity past the circle.

Since X>=p m_p, put lambda=lambda_p and m=floor(D*/p). We have the exact one-frequency bound

    A_J+B_K >= -log(e^(-lambda) sum_(j=0)^m lambda^j/j!).       (4)

This bound does not lose strength when unrelated high frequencies make W large. For 0<m<lambda, elementary exponential Markov at parameter log(lambda/m) applied to m_p gives

    A_J+B_K >= lambda-m+m log(m/lambda).

For m=0 the bound is exactly lambda; for m>=lambda use zero for this Chernoff lower bound. The inequality lambda-m+m log(m/lambda)>=(lambda-m)^2/(2lambda) for 0<=m<=lambda follows by twice differentiating as a function of m (second derivative 1/m>=1/lambda, both function and derivative vanish at lambda). Thus small joint deficit epsilon forces D* >= p(lambda-sqrt(2 lambda epsilon)); the bound is vacuous if the right side is negative. If lambda=0 use the trivial zero charge. For any finite set B of log frequencies and tau>=0, the same auxiliary distribution, retaining only coordinates in B, gives

    A_J+B_K >= sum_(n in B) lambda_n(1-exp(-tau n))-tau D*.

Taking B all frequencies by monotone convergence and tau=2h improves #104's radial inequality by replacing JK with D*. Formula (3) also detects holes in the matching degree mask, not just its maximum. This is a lower bound on genuine joint prediction failure; it does not upper-bound either recovery tail by its support count.

## 5. Strict improvement on a genuine zero-free model

Take F(z)=exp(A z^p), real A=1/4, r=1, and p a positive multiple of 3. Let J=K=p/3. Both supports are p N_0, and k+s<=2p/3-1<p for every rectangle entry. Hence R_(J,K)=0, Dset={0}, and the new bound gives

    A_J+B_K >= Q=p/16.

In contrast, M=p²/16 < JK=p²/9, so the #104 quadratic lower bound is zero. Its earlier sumset mask contains every multiple of p through JK. In this model X=pY where Y has Poisson mean and variance p/16. Chebyshev gives Pr(Y>floor(p/9)) ->0 as p->infinity, so the earlier mask charge tends to zero. The new bound grows linearly in p. This is a strict scale improvement, not just a different moment estimate. The model has actual positive support density 1/p and exact initial blank window of length p-1; it is not a Fabry counterexample.

## 6. Same-function obstruction with arbitrary finite sparse horizons

The local matching improvement survives in a single zero-free entire function with arbitrarily long prescribed finite sparse horizons. This also prevents interpreting the new positive recovery charge as a density contradiction at one radius. We construct F=exp G, F(0)=F'(0)=1, exterior radii r_j increasing to infinity and multiples p_j of 3, with J_j=K_j=p_j/3, such that at those circles:

    M_j/p_j² -> 1/16,
    h_(p_j)(r_j) -> 1/4,
    D*_(J_j,K_j)/p_j² -> 0,
    liminf (A_(J_j)+B_(K_j))/p_j >= 1/16.

In particular #104's unmasked quadratic threshold is vacuous there for all sufficiently large j. We do NOT assert that these are regular maximum-term or energy-mean radii.

Fix any prescribed finite maps Phi_j(p)>=p, and let epsilon_j=2^(-j-10). Start G_0(z)=z, lock first jet of exp G_0, and take R_0=1. Inductively G_prev is a polynomial logarithm, G_prev(0)=0. Let R_prev be a disk radius containing all earlier observation disks. The previous Taylor lock is D_prev.

Choose r_j>2R_prev. Choose an actual nonzero degree L>D_prev of exp G_prev large enough that its Taylor section T_L approximates exp G_prev on |z|<=4r_j so closely that T_L is zero-free there and

    log T_L=G_prev+log(T_L exp(-G_prev))

is holomorphic there with constant zero and ||log T_L-G_prev||_(4r_j)<epsilon_j/8. This is possible by uniform convergence, the positive minimum of exp G_prev on the fixed disk, and the log(1+w) series. There are arbitrarily large nonzero degrees since a nonconstant zero-free entire function cannot be a polynomial. The constants and old polynomial are fixed before the next choice.

Choose a multiple p_j of 3 larger than j²(L+1), large enough that ||(z/r_j)^p_j/4||_(R_prev)<epsilon_j/8, and large enough that the circle norm of D log T_L at r_j is <=p_j/j (D=z d/dz); also choose p_j strictly increasing. This is possible since log T_L is fixed before p_j varies. Define the target logarithm on the disk of radius 4r_j by

    G_target=log T_L+(z/r_j)^p_j/4.

Choose integer H_j>=max(p_j²,Phi_j(p_j)) large enough that its Taylor truncation g through H_j approximates G_target on 2r_j within epsilon_j/8. The exponential of g agrees through H_j with T_L exp((z/r_j)^p_j/4), by multiplication of analytic Taylor series. It preserves the old lock. In particular all coefficients at L<n<p_j are exactly zero, and all supported degrees n<=H_j lie in {a+b p_j: 0<=a<=L,b>=0}.

Now force dense recovery after H_j: choose integer D_j>=j(H_j+1) and perturb g by sum_(n=H_j+1)^D_j t_n z^n with norm on 2r_j at most epsilon_j/8 so that every exponential coefficient in (H_j,D_j] is nonzero. Choose t_n successively as small as desired avoiding one forbidden value; the coefficient at n changes by exactly t_n because the exponential has constant one. Lower coefficients remain unchanged. Call the new polynomial G_j and lock exp G_j through D_j. Set R_j=2r_j. The increment G_j-G_prev has norm at most epsilon_j on R_prev by the four displayed bounds.

The increments are summable on every fixed disk, giving an entire limit G. Taylor locks persist by Cauchy's formula and local uniform convergence of exp G_j. Moreover on |z|<=2r_j the final G differs from G_target by at most epsilon_j/4+sum_(k>j)epsilon_k. By the Cauchy derivative estimate on that larger disk, its D-derivative differs at radius r_j by at most a constant times this error. Thus the normalized circle L² norm of D G(r_j w) - (p_j/4)w^p_j is <=p_j/j+O(epsilon_j). Divide by p_j and use Parseval: h_(p_j)(r_j)->1/4 and M_j/p_j²->1/16. At J_j=K_j=p_j/3, the actual locked blank coefficients and section 3 yield D*<=L(J_j+K_j-1)=o(p_j²). In (4), lambda_j=p_j |h_(p_j)(r_j)|²~p_j/16 and m_j<=D*/p_j=o(p_j), so the elementary Chernoff charge divided by p_j tends to 1/16 (use t log t->0). This proves all four conclusions.

For x<=H_j the actual support count is bounded by (L+1)(floor(x/p_j)+1), so at every integer ceil(p_j/j)<=x<=H_j its fraction is at most 1/j²+1/j. At x=H_j it tends to zero; at D_j the dense block forces the fraction at least 1-1/j. Thus the single entire F is zero-free with zero lower and unit upper support density. Its sparse horizons may be arbitrarily prescribed finite lengths. Dense recovery is intentionally inserted AFTER each such horizon. No statement about global zero upper density or small simultaneous recovery deficits is made. This construction shows a linear matching charge at all selected sparse horizons is consistent with genuine finite fibers and with a vacuous unmasked quadratic charge.

## 7. Residual and certification

The new mask applies to the actual Taylor support in the zero-free case; for a nontrivial finite zero divisor the mask uses the outer and reciprocal supports, not the original support. The actual-tail comparison of #104 still applies to its recovery upper bounds; exact support zero patterns cannot be transferred through outer normalization without an additional estimate. The next named gap is to use global upper sparsity to obtain small actual recovery deficits despite the positive matching charge, or to prove a contradictory global cost on the intervening recovery blocks. A pointwise or finite-horizon support test is inadequate, as the construction above shows. No full solution or certified analytic reduction claimed.

Finite exact arithmetic replay tests convolution/reciprocal graph entries, matching masks versus actual minor degrees, positivity of full coefficient majorants via formal log and exponential recurrences, the small-cutoff zero-block model and gap-rank bounds. These are finite regressions, not a proof of analytic continuation or determinant limits. No Lean declarations changed; analytic arguments written only. Dedicated exact-head arithmetic replay uses the existing pinned checkout and does not constitute a new Lean axiom audit. Local Lean/lake unavailable. No external search, GRH assumption, public submission, third-party contact, merge, priority claim or solved-status change.
