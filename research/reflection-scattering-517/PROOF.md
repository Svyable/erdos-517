# Reflected phase scattering: near-unit spectrum and exact logarithmic determinant cost

**WRITTEN supporting theorem, not an unrestricted solution or a kernel-certified reduction.**

## Scan and exact target

Read the canonical Svyable/formal-conjectures AGENTS.md on main, blob 0e9ed03d43828254182649b4f99e02c3832305dd; FC 517 statement blob 41f277cb76d31a525d257cbb79e27149207ec11a; own Challenge.lean blob a8f5f31c4ca8ac8cf3e0569374ecec127e31af83. Own root AGENTS.md returned 404. Read own main README, PR inventory through #101 and the proofs of #101 and #99 (heads 5fa885959ca419b1ec837e8e6f924fd2bdafbae9 and c6b81e2fc634c020af7e2c79e1cd914be621d8fc); checked related determinant, reflection and Hankel summaries. #101 dedicated run 49258217044 reported success. Base main a2bccde5e47c13dd6e01292c54613df8a19fee38. No external sources or GRH hypotheses; no novelty priority claim.

Apex: for strictly increasing natural exponents n_k with n_k/k -> infinity, all coefficients a_k nonzero, and the series converging everywhere, every complex fiber is infinite. Entire locally absolute convergence follows from bounding terms at a larger positive radius. A finite fiber gives F=f-w, modifying support only at degree zero, still nonpolynomial and zero upper Taylor-support density. Divide by the polynomial P carrying all zeros with multiplicity. The quotient is entire and nonzero, so integrating its logarithmic derivative on the plane and fixing its value at zero gives F=P exp G with G entire. Conversely a nonpolynomial such F of zero upper support density, enumerating its actual support, contradicts the apex at zero. This is the existing written reduction, not a newly certified Lean theorem.

Backward ledger: (1) forbid a nonpolynomial F=P exp G of global zero upper support density; (2) charge reflected phase defects to actual support on all scales; (3) control the logarithmic coefficient energy from above on appropriate scales or transport its cost to actual Taylor recovery. #101 gives a trace lower bound, not near-unit spectral multiplicity. This cycle attacks (2) by producing near-unit negative Hankel singular values and charging their log-determinant cost exactly to the same stabilized power sums. (1) and (3) remain open. No assumption on first returns in residue lanes, no lower-density substitution, and no use of qualitative Borel residue occupancy as a quantitative estimate.

## 1. Full reflected scattering and the finite shift Gram

At an exterior circle r set E=sum |a_n|^2 r^(2n), b_n=a_n r^n/sqrt(E), f(theta)=sum b_n exp(in theta), U=f/conj(f). Use normalized circle L2 with the orthogonal subspaces H_+ (frequencies >=0) and H_- (frequencies <0) and projections P_+,P_-. These symbols P_+/- are projections, not the zero polynomial P. Multiplication M_U is unitary since U is unimodular. Set

    T=P_+ M_U|H_+,
    K_-=P_- M_U|H_+,     K_+=P_+ M_U|H_-.

The two off-diagonal operators are compact Hilbert-Schmidt: their squared Hilbert-Schmidt norms are the corresponding weighted Fourier sums, finite by repeated integration by parts of the smooth U. Exact block unitarity gives

    K_-* K_-=I-T*T,     K_+ K_+*=I-TT*.                 (1)

In particular all squared singular values are in [0,1].

For integer J>=1 and 0<eta<1 define

    gamma_h=sum_(n>=0) b_(n+h) conj(b_n),
    R_J=1+2 sum_(1<=h<J) (1-h/J)|gamma_h|^2,
    ell_J=(1/J) sum_(0<=n<J)(J-n)|b_n|^2.

These are actual Taylor autocorrelations and weighted lower-prefix energy. All converge absolutely by circle convergence or Cauchy-Schwarz. Let A be the Gram matrix of the J vectors z^i f (i=0,...,J-1), z=exp(i theta); let B be the Gram of P_-(z^(-i-1) f). In applying A to the anti-analytic inputs below, use the conjugate Gram of z^i f; equivalently work in the polynomial coefficient vector x and input conj(z f p_x). The B quadratic form then uses conj(x) as coefficients. In the same coefficient coordinates one may use the Gram A of the vectors conj(z^(i+1) f) and B of P_-(z^(-i-1)f), both with input coefficients y=conj(x). These matrices have the stated trace and absolute entry formulas regardless of the Gram convention. Explicitly input v=sum y_i conj(z^(i+1) f), and Uv=sum y_i z^(-i-1)f. The input is in H_-, and its norm squared is y*A y; the negative output energy is y*B y. A is positive definite because f is not zero and polynomial multiplication has no kernel; B>=0. Direct calculation gives

    tr A=J,   tr A^2=J R_J,   tr B=J ell_J,   0<=B<=A. (2)

For B use the n<J lower coefficients; the negative output coordinate -1-k at input i is b_(i-k), interpreted as zero for i<k. For A the off-diagonal entries have modulus |gamma_(i-j)|.

Let V_bad be the strictly positive eigenspace of the Hermitian pencil B-eta A and V_good its orthogonal complement of dimension g. On V_bad the trace of A compressed to it is at most tr B/eta. Thus tr(A compressed to V_good)>=J(1-ell_J/eta). For the compressed A, its squared trace is at most g times its squared Hilbert-Schmidt norm, which is <=g tr A^2 (sum of entry squares in an orthonormal basis extended to the whole space). For eta>ell_J it follows that

    g >= J(1-ell_J/eta)^2/R_J.                            (3)

Every vector in V_good gives a vector v in H_- with ||K_+ v||^2>= (1-eta)||v||^2. The map y->v is injective. The compact positive operator K_+* K_+ therefore has at least g eigenvalues >=1-eta, counted with multiplicities: otherwise a g-dimensional subspace would contain a nonzero vector orthogonal to all such eigenvectors, contradicting the Rayleigh inequality. The nonzero eigenvalues of K_+* K_+ and K_+ K_+* coincide by applying K_+ or K_+* to each eigenspace. This step uses actual vectors on the infinite circle, not a finite-jet approximation of U.

## 2. Exact winding shift transfers near-unit modes, not just trace

Let m=deg P and write G(z)=sum g_n z^n. For roots alpha of P counted with multiplicity let s_n=sum alpha^n. As in own #101, the convergent exterior logarithm of the polynomial factors gives

    H(w)=sum_(n>=1) h_n w^n,
    h_n=g_n r^n+conj(s_n)/(n r^n),
    U(w)=c w^(2m) exp(H(w)-conj(H(w))) on |w|=1, |c|=1. (4)

The coefficients of H decay exponentially since r is outside all polynomial roots and G is entire. Let L denote the unilateral shift on H_+, A_0=T_H (analytic multiplication), B_0=A_0*=T_conj(H). For symbols a,b, T_a T_b=T_ab whenever a is coanalytic or b analytic: in the projection expansion the omitted term P_+ M_a P_- M_b P_+ vanishes. Therefore, discarding the harmless phase c,

    T=e^(-B_0) L^(2m) e^(A_0).

The two exponentials are bounded invertible, so T is bounded below and its range is closed of codimension 2m (multiplication by the invertible left factor maps the shift range onto it). Set V=T(T*T)^(-1/2); it is an isometry onto ran T, and

    I-TT* = projection onto (ran T)^perp + V(I-T*T)V*. (5)

Thus the squared singular spectrum of K_+ above any threshold in (0,1] is the corresponding spectrum of K_- plus exactly 2m unit modes. This includes the zero-free case, in which all nonzero squared singular values pair exactly. Combining (1)-(5), with N_-(eta)=number of squared singular values of K_- >=1-eta, proves

    N_-(eta) >= [J(1-ell_J/eta)^2/R_J - 2m]_+,
                    0<=ell_J<eta<1.                     (6)

All counts are finite because the Hankel operators are compact and the threshold is positive. This strengthens a trace pressure bound by controlling how close the modes must be to the norm-one barrier.

## 3. Exact determinant cost from first principles

We prove directly that for U_0=exp(H-conj(H)) (without its winding shift),

    sum_j -log(1-sigma_j(K_-(U_0))^2)
         = sum_(n>=1) n|h_n|^2 = Q.                      (7)

No determinant theorem from outside the repository is used. Here and below log is the real log of a positive eigenvalue. By the projection multiplication identity,

    C=[B_0,A_0]=P_+ M_H P_- M_conj(H) P_+ >=0,
    tr C=sum_(j>=0) sum_(n>j)|h_n|^2=Q.

The factor P_- M_conj(H) P_+ is Hilbert-Schmidt by the displayed finite sum bound, so C is trace class. For 0<=s<=1 set U_s=exp(s(H-conj(H))) and

    M(s)=T_(U_s)* T_(U_s)
        =e^(sB_0)e^(-sA_0)e^(-sB_0)e^(sA_0).

M(s) is positive invertible, uniformly bounded below for s in the compact interval by bounded norms of the factor inverses, and M(s)<=I by contraction of the Toeplitz compression. M(s)-I=-K_-(U_s)*K_-(U_s) is trace class and differentiable in trace norm. Indeed U_s and its s derivative are uniformly smooth in the angle; integration by parts gives uniformly summable squared weighted Fourier coefficients and their derivative bounds. The product of two Hilbert-Schmidt operators is trace class, with norm bounded by the product of their Hilbert-Schmidt norms.

For completeness log M(s) is trace class and its trace derivative equals tr(M(s)^(-1) M'(s)). To verify, use the positive-operator resolvent identity
    log M= integral_(x>=0) [(1+x)^(-1) I-(M+xI)^(-1)] dx.
The integrand difference has trace norm bounded by ||M-I||_1/[(1+x)(lambda+x)], lambda a common positive lower bound. This follows from the resolvent difference formula. The formula for log follows on each spectral value by elementary integration. Differentiating the inverse gives integrand (M+xI)^(-1) M' (M+xI)^(-1), dominated in trace norm by ||M'||_1/(lambda+x)^2. Cyclicity of trace then integrates (M+xI)^(-2) to M^(-1). This justifies the derivative without invoking a Fredholm determinant formula.

For shortness write A=A_0, B=B_0, C=[B,A]. Differentiate the four exponentials and multiply by M(s)^(-1). Group the two B terms and the two A terms to obtain

    M' M^(-1)
      = e^(sB)(B-e^(-sA) B e^(sA))e^(-sB)
        + e^(sB)e^(-sA)(e^(-sB) A e^(sB)-A)e^(sA)e^(-sB).

Each difference in parentheses is trace class: the first is the negative of the integral of e^(-uA) C e^(uA) over 0<=u<=s; the second is the integral of e^(-uB) [A,B] e^(uB). Their traces are both -s tr C by invariance under bounded invertible conjugation of trace-class operators. All cancellations were grouped before taking traces; the individual unbounded-dimensional A,B traces are not taken. Hence

    d/ds tr log M(s)=-2s Q,      tr log M(0)=0.

Integration gives tr log M(1)=-Q. By (1) and the spectral decomposition of the compact defect I-M, this is exactly (7). The eigenvalues are strictly below 1 since T_(U_0) is bounded below. This argument is a written analytic proof, using elementary Hilbert-space spectral/trace identities with the specific trace-class and differentiation hypotheses checked here.

For U=w^(2m)U_0 up to a phase, T_U=T_(U_0)L^(2m), so I-T_U*T_U is the compression L*^(2m)(I-T_(U_0)*T_(U_0))L^(2m). Its decreasing eigenvalue sequence is bounded above termwise by the original sequence (the Rayleigh subspaces embed isometrically by the shift). Applying the increasing function -log(1-x), then taking increasing finite sums, gives

    Q >= sum_j -log(1-sigma_j(K_-)^2)
      >= N_-(eta) log(1/eta).                            (8)

Equality in the first inequality holds when m=0. Equations (6) and (8) establish the main unconditional supporting inequality

    Q >= [J(1-ell_J/eta)^2/R_J - 2m]_+ log(1/eta).        (9)

This couples exact Taylor autocorrelation and lower-prefix energy to the stabilized logarithmic moments. The logarithmic amplification is absent from #101's trace bound.

## 4. Global adaptive doubling and exponentially small leakage

Write t=log r, p_n=|b_n|^2, mu(t)=sum n p_n. Entire convergence at larger radii justifies termwise differentiation, so (log E)'=2mu and mu'=2 Var(n). The function mu increases strictly and tends to infinity (compare every finite coefficient prefix to any higher nonzero term). For all sufficiently large dyadic j define t_j uniquely by mu(t_j)=2^j. Fix 0<alpha<1. Remove the intervals [t_j,t_j+2^(-alpha j)] and [t_(j+1)-2^(-j),t_(j+1)], for all these j. Their total length is finite by geometric summation. At every remaining sufficiently large t, with mu in [2^j,2^(j+1)), d=ceil(mu), h=mu^(-alpha), we have

    mu(t-h)>=mu/2,   mu(t+1/d)<=2mu,
    E(t+1/d)<=e^4 E(t).

Put J=floor(mu/4); for mu>=9, J>=d/8. Integrating (log E)' and bounding the lower-prefix mass by a tilted energy gives

    ell_J <= sum_(n<J)p_n
          <= exp(2hJ) E(t-h)/E(t)
          <= exp(-mu^(1-alpha)/2).                     (10)

This is exponential leakage suppression, not just a fixed variance bound. More generally the left excluded interval can have length h_j for any preassigned positive summable sequence, using h=h_j within that dyadic range; the right interval is unchanged. Then the last bound is exp(-mu h_j/2), useful whenever mu h_j->infinity. No uniform growth-order restriction.

Let delta_d=sup_(N>=d-1) A_F(N)/(N+1) for the ACTUAL support count. By weighted Cauchy-Schwarz,

    ||f||_infty^2
     <= [E(t+1/d)/E(t)] sum_(n in S) exp(-2n/d)
     <= B delta_d d/(1-exp(-2))^2
     <= 2B delta_d d,       B=E(t+1/d)/E(t).

For the second inequality partition n into integer blocks [ld,(l+1)d-1], bound each count by delta_d(l+1)d, and sum the geometric derivative series. Parseval of |f|^2 gives R_J<= integral |f|^4<=||f||_infty^2. The bound uses the full entire support, not a cutoff density. For sufficiently large mu take eta=2ell_J (strictly positive once J includes a nonzero coefficient). Then eta<1, and (6)-(10) give, uniformly on the remaining radii,

    N_-(2ell_J) >= [1/(64 e^4 delta_d) - 2m]_+,
    Q >= [1/(64 e^4 delta_d) - 2m]_+
                    (mu^(1-alpha)/2-log 2).             (11)

For the more general h_j replace mu^(1-alpha) by mu h_j. In particular, under global Fabry sparsity, for every fixed 0<alpha<1 outside a set of finite log-radius measure, the number of exponentially near-unit negative modes diverges and Q/mu^(1-alpha)->infinity. Unlike #101 this records both a multiplicity and a logarithmic distance from the unit spectral barrier. For non-Fabry F the inequality still holds; the displayed divergence conclusion requires delta_d->0. It is NOT a contradiction: Q can grow much faster than mu, and neither this proof nor the density premise currently gives the required upper estimate.

## 5. Nested sections and controls

At fixed r the Fourier log energy Q is computed from h_n in (4). If k0=ord_0 F and T_N is its actual Taylor section, the logarithmic jets of F/z^k0 and T_N/z^k0 agree through N-k0. Factoring the polynomials and expanding log(1-z/beta) near zero yields

    n g_n = -sum_(beta root of T_N/z^k0) beta^(-n)
               +sum_(alpha nonzero root of P) alpha^(-n),
                         1<=n<=N-k0.

This is exact stabilization, so (9) is a simultaneous positive test on the nested reciprocal-root data and actual Taylor difference autocorrelations. At a fixed exterior r, the Q tail after M is bounded by
    2 max_|z|=R |G(z)|^2 sum_(n>M) n(r/R)^(2n)
      + 2m^2 sum_(n>M) (max|alpha|/r)^(2n)/n
for any R>r. The second sum is zero if m=0. This follows by Cauchy bounds and |x+y|^2<=2|x|^2+2|y|^2. A finite jet does not control the tail without such estimates.

Adversarial dilation: F_p(z)=exp(a z^p), a>0 fixed, at r=1. U_p(theta)=U_1(p theta). In the negative Hankel matrix with entries u_(-1-i-j), group domain i=pa+i0 and range j=pb+j0. Nonzero entries require i0+j0+1=p, then equal the corresponding entry of K_-(U_1) with a+b+1. Thus K_-(U_p) is unitarily equivalent to p copies of K_-(U_1) after permuting residue subspaces. Both the complete negative spectral count and determinant cost scale by p exactly (Q=p a^2), while actual upper support density is 1/p. This precludes a support-independent bound on the spectral count at any threshold where the original has a mode, and shows the inverse-density scaling cannot uniformly be improved at fixed normalized model. It has exact blank windows of length p-1, but p fixed is not Fabry.

Same-function blank-window control: reuse the already explicit own #99 section 5 compact construction. It preserves arbitrarily long exact sparse horizons at cofinal genuine energy-regular radii R_j, with G=g_j+p_j(z/R_j)^p_j+e_j, sup |g_j| on 2R_j <=p_j^(1/2)/j and sup |e_j|=O(2^-j); upper density one due to locked dense recovery. There mu~p_j^2 and log E(log R_j+u)=2p_j exp(p_j u)+O(p_j^(1/2)+log p_j) for |p_j u|<=1. At h=1/p_j and J=floor(mu/4), the same lower-prefix estimate gives ell_J<=exp(-c p_j) for some c>0: exponent 2hJ+log E(t-h)-log E(t)=(1/2+2/e-2+o(1))p_j<0. Also Q=(1+o(1))p_j^3 by Cauchy on 2R_j for the earlier polynomial and correction, using the triangle inequality for the weighted coefficient norm. Hence exponentially small lower-prefix leakage and large logarithmic energy coexist with exact long local sparsity on a SINGLE zero-free entire function. This is consistent with (9); neither local sparsity nor the mere near-unit threshold can contradict finite fibers. We do not claim that the selected circles satisfy every broad regularity condition of section 4, or that this construction has zero upper density.

## 6. Verification and residual

Exact finite replay: node research/reflection-scattering-517/check.js. The same function was executed before commit in the tool runtime: 10,800 Gram trace/PSD/inertia checks, 14,180 exact Hermitian-pencil count comparisons (real integer coefficient fixtures), 2,560 commutator diagonal trace checks, and 80,910 residue-block comparisons, 108,450 total. Inertia uses exact integer congruence/positive-scaled Schur complements, including zero pivots. The finite checks do not certify the infinite spectral calculus or any analytic theorem. Lean/Lake absent locally; no Lean declarations changed and no new kernel or transitive axiom audit claimed. Dedicated finite checker CI requested; ordinary proof workflow unchanged.

The decisive remaining gap is an upper bound on Q relative to the same function's actual mu and delta_d, or a summable charge for the log-determinant recovery cost across all intermediate scales. The exterior phase winding and trace-class determinant relation are now exact in writing, but they do not bound how rapidly the entire logarithm grows. No reduction certified in Lean, no external submission, no merge, and no solved-status change.
