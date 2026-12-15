# Multi-modulus centered curvature and a shared prediction budget

**WRITTEN supporting theorem and explicit limitations. Unrestricted Erdős 517 remains open.**

## 1. Spec and selected gap

Read canonical Svyable/formal-conjectures AGENTS.md on main, blob 0e9ed03d43828254182649b4f99e02c3832305dd, and exact FC 517 source, blob 41f277cb76d31a525d257cbb79e27149207ec11a. Read entire own #113 at 547ccc70ec820366a3a6d3db02f8beac6853fd25 and #115 at c26ee64cfd8279a6d93bda3f6002d8061a7b180b; scanned current own PR inventory through #115 and targeted own entropy/covariance work. Both #115 exact-head workflows succeeded (49402062372 finite, 49402062284 ordinary Lean). They do not certify the analytic argument. No external search or GRH premise.

Apex: for strictly increasing natural exponents n_k with n_k/k -> infinity, nonzero complex a_k, and HasSum (a_k z^(n_k)) (f z) for every complex z, every complex fiber of f is infinite. Existing written equivalent target: exclude nonpolynomial F=P exp G, P nonzero polynomial, G entire, with zero upper density of actual Taylor support. Normal convergence follows by comparison at a larger radius; a finite fiber after subtracting its value gives the factorization by removing its finite zeros and integrating the entire logarithmic derivative. Conversely enumerate the infinite Taylor support of such F. No new kernel certification of the equivalence.

Backward ledger: global finite-fiber contradiction; simultaneous incompatible actual recovery and prediction budgets; a joint quantitative test that combines multiple good comparable moduli without summing the same prediction deficit several times. #115 controls bounded log-product moments at each modulus with an absolute trace-norm error of order sqrt(J tau), which can dominate small-tilt nonlinear pressure. Select the last gap. Derive a centered curvature estimate from weighted least squares, a simultaneous support mask for the first and second powers of a tilt, and a deterministic tuple average. The resulting single shared quadratic budget amplifies the Dirichlet moment defect on several frequencies at once. No conclusion that the remaining global extraction follows.

## 2. Exact curvature and tilt transport

Use normalized circle L², with both positive and negative frequencies. Let Phi:C^J -> L² be an isometry spanning the actual shifted Taylor columns of F(rw), Pi=Phi Phi*, and J>=1. The normalized squared determinant of its column functions divided by J! gives the positive angular law as in #113/#115: determinant expansion and orthonormality show normalization, and for any real bounded continuous X,

    f(t)=log E exp(t sum_(l=1)^J X(z_l))
        =log det G_t, G_t=Phi* exp(t X) Phi.

Here X denotes multiplication, and G_t is positive definite. Its normalized tilted column map is Phi_t=exp(t X/2) Phi G_t^(-1/2), with Pi_t=Phi_t Phi_t*. Differentiating the finite matrix determinant (multiply by its inverse, differentiate at the identity), and differentiating G_t entrywise by boundedness of X, gives

    f'(t)=tr(Phi_t* X Phi_t),
    f''(t)=tr(Phi_t* X² Phi_t)-tr((Phi_t* X Phi_t)²)
          =||(I-Pi_t) X Phi_t||_HS².                         (1)

This is the exact variance of the summed tilt under the tilted determinant law, not an independence formula. All operators on the column domain are finite-dimensional and X is bounded.

Let a=inf X, b=sup X, omega=b-a. Since projection is least squares and multiplication by X commutes with exp(tX/2),

    f''(t) = min_B ||exp(t X/2)(X Phi-Phi B) G_t^(-1/2)||_HS²
           >= exp(-t omega) min_B ||X Phi-Phi B||_HS²
           = exp(-t omega) f''(0), t>=0.

Indeed B runs over all J-by-J complex matrices (the change of column coordinates is invertible). Left multiplication has lower squared norm factor exp(ta); right multiplication has lower squared norm factor exp(-tb) because G_t<=exp(tb)I. This argument also works for any positive weight bounded between constants, with their ratio replacing exp(-t omega). Integrating twice on [0,1] proves

    log E exp(sum X)-E sum X >= c(omega) Var(sum X),
    c(omega)=integral_0^1 (1-t) exp(-t omega) dt
            =(omega-1+exp(-omega))/omega² for omega>0,
    c(0)=1/2.                                                 (2)

In particular c(omega)>=exp(-omega)/2. The centering is exact and the bound does not subtract a linear trace-norm error. For a scaled tilt the quadratic pressure is retained even as the amplitude tends to zero.

## 3. Joint mask for multiple frequencies

Fix a finite actual retained row set U contained in [0,N], meaning the rows of the shifted Taylor matrix that may be nonzero in that interval. For a finite set of distinct positive integers B={p_1,...,p_k}, let T be all nonzero frequencies in (B union -B) union ((B union -B)+(B union -B)). Remove from U every row having a distinct row in U with difference in T. Let L_good be the remaining rows and R be the orthogonal projection onto their span in L². Put

    tau=tr(Phi*(I-R)Phi), delta=tau/J.

Tau includes all tail leverage and all removed prefix leverage, and 0<=delta<=1. We do NOT require tau<1 or normalize the retained columns. Consider any polynomial V(w)=sum_(p in B) v_p w^p and the real tilt X=2 Re V on the circle. Its Haar mean is zero, sigma²=integral X²=2 sum |v_p|², and L=||X||_inf<=2 sum |v_p|. By Fourier orthogonality,

    R X R=0, R X² R=sigma² R.

The second identity uses the mask of sums and differences, not merely the mask of individual frequencies. Thus X R Phi is supported in the complement of R and ||X R Phi||_HS=sigma sqrt(J-tau). Also

    ||X (I-R)Phi||_HS<=L sqrt(tau),
    ||Pi X R Phi||_HS=||Phi* (I-R) X R Phi||_HS
                        <=||Phi*(I-R)||_HS ||X R Phi||_op
                        <=L sqrt(tau).

Apply triangle inequality to (I-Pi)X Phi to obtain

    sqrt(Var(sum X)) >= (sigma sqrt(J-tau)-2 L sqrt(tau))_+.   (3)

In particular the relative, not absolute, discarded leverage controls the variance. No cross-frequency independence, no separate budgets per mode, and no full-rank assumption on R Phi. Using L/sigma<=sqrt(2k) when sigma>0,

    Var(sum X) >= 2J sum |v_p|²
       (sqrt(1-delta)-2 sqrt(2k delta))_+².                   (4)

For V=0 this holds directly.

## 4. Shared nonlinear prediction budget and explicit optimizer

For the finite-fiber hypothesis F=P exp G at exterior radius r>rho=max root modulus, take the same normalized exterior logarithm H=sum h_n w^n as #113 and #115, h_n=g_n r^n-conj(s_n)/(n r^n), s_n=sum roots alpha^n. Its boundary modulus equals the actual normalized F. Define Q=sum n|h_n|², A_J=Q-log D_J(H), and M_n=E sum_l z_l^n. We use the written determinant envelope log D_J(H)<=Q(H) from #104 (60a907f3a503e4b42578faca12305bf0b4965825, section 2), whose proof is the Hilbert-Schmidt reciprocal graph, trace-norm determinant limit and positive trace-class commutator path. It applies to H+V too because both are analytic past the circle. This is an existing written dependency, not a kernel-certified theorem.

Put d_n=n conj(h_n)-M_n. The exact determinant ratio in #113, also obtained by the expansion in section 2, gives

    A_J >= -2 Re sum_(p in B) v_p d_p -sum_(p in B) p|v_p|²
             +c(omega) Var(sum X).                           (5)

This is obtained by substituting the centered log-mgf bound (2) into log D_J(H+V)<=Q(H+V). All terms refer to the same A_J. There is no summation of individually valid A_J bounds. All finite roots are included in h_n, and U uses original Taylor support.

Fix b0>0 and restrict sum |v_p|<=b0, so omega<=4b0. Define

    gamma=exp(-4b0) (sqrt(1-delta)-2 sqrt(2k delta))_+².

Equations (4)-(5) yield the simultaneous budget

    A_J >= -2 Re sum v_p d_p -sum (p-gamma J)|v_p|².         (6)

If every p>gamma J and sum |d_p|/(p-gamma J)<=b0, set v_p=-conj(d_p)/(p-gamma J) to obtain

    A_J >= sum_(p in B) |d_p|²/(p-gamma J).                   (7)

Otherwise use the same direction scaled by a factor in [0,1] satisfying the amplitude cap, or optimize directly over the ball; (6) remains valid even if some quadratic coefficients are nonpositive. In particular for k=1, A_J>=max_(0<=t<=b0) [2 |d_p| t-(p-gamma J)t²]. This amplifies #113's |d_p|²/p when p is near the cutoff J, provided the collision and tilt budgets permit. One cannot extrapolate that improvement to p near J under sparsity alone. Equation (6) is a centered nonlinear correction, not a uniform improvement over all possible #115 tests.

## 5. Deterministic multi-modulus extraction

For p_1,...,p_k independently enumerated over the finite integer interval [d,2d-1], use the mask T of section 3, allowing duplicates for this counting step. For a fixed nonzero row difference m, any specified signed form +/-p_i, +/-p_i +/-p_j (including i=j) can equal m in at most d^(k-1) tuples: fix all variables except one with nonzero integer coefficient, then at most one value remains. Forms identically zero do not contribute. At most 2k+4k²<=6k² forms occur. Hence for each fixed row in U, union bound over other s-1 rows (s=|U|) gives a fraction at most 6k²(s-1)/d of tuples at which it is removed. Weight by the actual row leverage, whose sum is J, and add eta=tail leverage:

    mean_tuple(delta) <= eta/J + 6k²(s-1)/d.                 (8)

Duplicate frequencies occur on at most k(k-1)/(2d) of tuples, by the same fixing argument. No independence of Taylor coefficients or determinant angles is used; enumeration of a product index set is the only probability in this counting bound. For any u>0, the fraction of distinct tuples with delta>u is at most the right side of (8) divided by u. Thus the first and second powers of an arbitrary tilt on most tuples have the exact good-row compression, simultaneously for every choice of tilt coefficients.

Cofinal consequence under global zero upper support density: fix arbitrary prescribed sequences J_l,k_l>=1 and eps_l>0 tending to zero (take eps_l<=1). Choose actual consecutive supported degrees n0<n1 with g=n1-(n0+J_l-1)>0 arbitrarily large, N=n0+J_l-1, d=ceil((N+1)/2). For fixed J_l,k_l at this stage, s<=J_l |supp F intersect [0,N]| and zero upper density lets us require 6 k_l²(s-1)/d <=eps_l³/(2k_l) and k_l(k_l-1)/(2d)<=eps_l. Large gaps exist beyond any cutoff since bounded gaps would give positive lower density.

Here are the actual radial bounds, following the #115 extraction. The unscaled shifted columns have rows weighted by r^i. Prefix Gram B_r is positive definite (triangular minor on n0,...,n0+J_l-1); tail Gram E_r is positive definite because a polynomial times a transcendental entire F cannot be polynomial. For the largest generalized eigenvalue lambda(r)=max_u u*E_r u/(u*B_r u), row scaling gives lambda(r')>= (r'/r)^(2g) lambda(r) for r'>r; continuity and this bound give a unique crossing at lambda=1. At fixed radius l+1 the tail tends to zero and prefix converges to full positive Gram as n0 increases, so require lambda(l+1)<1 and crossing R_l>l+1. At r_l=R_l exp(-1/sqrt(g)), prefix/tail scaling gives eta/J_l<=exp(-2 sqrt(g)). Require this <=eps_l³/(2k_l) by choosing a large enough gap. Hence r_l->infinity and radial retreat tends to zero. From (8), except for fraction at most 2 eps_l (including duplicates), delta<=eps_l²/k_l. On those tuples the factor in (4) tends uniformly to one, for all coefficient choices, because sqrt(k_l delta)<=eps_l. If b0_l->0 the factor gamma in (6) tends to one too.

This proves simultaneous curvature recovery for growing but preassigned prediction lengths and tuple sizes, using relative leverage rather than the absolute tau*J budget of #115. It does NOT guarantee that the tuple contains large logarithmic defects or that J_l is comparable to d_l. That remains the main alignment gap.

## 6. Adversarial tests and rank wall

(a) Genuine entire weak-amplitude, growing-frequency control. Let J tend through positive integers, p=2J, A=J^(-1/4), H=A w^p and F=exp H. The J shifted columns have disjoint residue classes and identical norm squared I(A)=sum A^(2n)/(n!)². With N=J-1 all prefix rows are good for B={p}; delta=1-1/I(A)=A²+O(A⁴). The actual angular first moment M_p=J(A+O(A³)): integrate the product exp(A z^p) exp(A z^-p), whose p-th coefficient is A+O(A³), and normalize by I(A). Thus d_p=J A+O(J A³), while the exact prediction deficit is A_J=p A²-J log I(A)=J A²+O(J A⁴). Choose b0=A and v_p=-A in (6), gamma->1, yielding A_J >= (1-o(1)) J A², asymptotically sharp. In comparison the isolated #113 linear moment bound is |d_p|²/p=(1/2+o(1)) J A². The previous #115 absolute log-product error bound is of the same order J A² for this small tilt and does not certify an asymptotically sharp pressure. Here tau~sqrt(J) diverges; a small absolute discarded leverage is unnecessary. The Taylor support has positive density 1/p for each family member and an initial blank window of length p-1. Large A in the same model instead concentrates the squared Taylor weights near n=A by the ratio A²/(n+1)², and delta approaches one; no false uniform recovery from the initial gap.

(b) Genuine multimode model: H=A(w^(2J)+w^(3J)), same A, N=J-1. All nonzero signed frequencies and their nonzero sums/differences are multiples of J and hence do not collide on the retained rows. Again disjoint shift residues give D_J=I_2(A)^J, where I_2(A)=integral exp(2 Re A(z²+z³))=1+2A²+O(A³) by uniform exponential Taylor expansion. Its angular moments M_(2J),M_(3J) each equal J(A+O(A²)); d_(2J)=J A+O(J A²), d_(3J)=2J A+O(J A²). The exact A_J=3J A²+O(J A³). With b0=2A and both tilt coefficients -A, (6) gives (3-o(1))J A², using a single deficit budget, not two separate inequalities. The support is contained in multiples of J and contains all sufficiently large multiples since 2,3 generate all integers >=2 and the coefficients of the exponential are nonnegative. Upper density 1/J for each family member, not a Fabry counterexample.

(c) Rank wall near a modulus: whenever p is among the tested frequencies and the good rows are chosen residue-injective modulo p (as in #115), their span has dimension at most p, so tau=J-tr(Phi* R Phi)>=J-p for J>p. More generally even for the present first/second-frequency mask without full residue injectivity, if the retained row interval lies in [0,p-1], rank is at most p. Therefore relative collision smallness cannot be inferred merely by forcing an arbitrary J>p cutoff in such extraction. For #105's existing single-function sparse-horizon control with deliberate dense recovery, the above row-count and radial inequalities remain compatible with the control wherever their hypotheses hold. No new assertion of a contradictory budget at its selected radii is made.

## 7. Verification and exact residual

Finite exact rational tests check the variance identity, weighted least-squares comparison (for arbitrary positive rational weights), the first/second frequency mask, squared versions of (3)-(4), and the deterministic tuple average (8). The checker uses finite polynomial rows, includes negative-frequency output of the Laurent multiplier, and uses no floating-point tolerance. These are finite arithmetic checks; the full analytic proof relies on the actual infinite column functions and the written determinant envelope, not a finite-jet extrapolation. Local command -v lean and command -v lake returned no executable. No Lean declarations changed, no new transitive axiom audit or kernel-certified proof. Dedicated exact-head finite replay follows the earlier pinned checkout.

Residual: find an actual sparse-gap radius/cutoff with a tuple carrying sufficient logarithmic defects and with sufficiently small amplitude and relative collision cost to make (6) incompatible with a sufficient prediction budget, or a summable inter-scale contradiction. The strengthened joint centered budget and tuple extraction do not establish the alignment. No unconditional #517 resolution, outside research, GRH premise, external submission, third-party contact, priority claim or merge.
