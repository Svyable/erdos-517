# Cross-cut injection and determinant repair budget for Erdős 517

2026-12-19 (Chicago). **WRITTEN supporting theorem; unrestricted #517 remains open.**

## Scan, specification, gap ledger

Canonical Svyable/formal-conjectures AGENTS.md main blob 19f84f57875843da5acdab4b03d264e073ba605c; exact FormalConjectures/ErdosProblems/517.lean main blob 41f277cb76d31a525d257cbb79e27149207ec11a. Research base 7fc62508983f3710b4a150b4ac5e51ad5965a3ca. Read main README, latest PR inventory and #134 in full; scoped own PR searches for recurrence, overlap, reciprocal-root and Hankel results. #134 head fe487c4ce564ffd17969f8c9e560b21c866d21bb: both exact-head workflows succeeded, which is not analytic certification. No external literature search or GRH premise.

Apex (exact quantifiers): for HasFabryGaps n, a_k nonzero for all k, and HasSum (a_k z^(n_k)) (f z) at every complex z, every fiber of f is infinite. If a fiber at w is finite, the entire F=f-w has finitely many zeros. Divide by their polynomial with multiplicities and integrate the entire logarithmic derivative of the quotient on the plane to get F=P exp G. Subtracting a constant and dividing out an initial monomial preserve nonpolynomiality and upper support density zero. Conversely a nonpolynomial entire function with finite zero fiber and zero upper Taylor support density gives a counterexample by enumerating its nonzero coefficients: k/n_k tends to zero. The current work addresses the full finite-P differential recurrence, with a sharper infinite-tail statement for P=1.

Backward gaps: (1) exclude a single globally upper-sparse F=P exp G; (2) obtain cofinal actual energy-bearing cuts with impossible quantitative repair budgets; (3) separate prefix-to-tail injection from internal tail amplification, retaining actual support geometry and avoiding #134's common K and binomial path count. This note proves (3). It does not establish (2). In particular the finite-fiber correction is retained in the finite-band theorem; the simpler infinite-tail corollary for zero-free F cannot stand in for (1).

## Exact band theorem

After removing an initial monomial, assume P_0 != 0. Write a_n=[z^n]F, H=zG', h_j=[z^j](P H), and S={n:a_n!=0}. Fix r>0 and integers 0<=C<D. Let S0=S intersect [0,C], S1=S intersect (C,D], m=|S1|>=1. Denote S1 by n_1<...<n_m and n_0=max S0. The exact recurrence at n>=1, from P DF=(DP+PH)F with D=z d/dz, is

    a_n r^n = sum_(v<n) K_(n,v) a_v r^v,
    K_(n,v) = [(n-2v) P_(n-v)+h_(n-v)] r^(n-v)/(n P_0).

Let c:[0,infinity)->[0,infinity) be finite convex, nondecreasing, c(0)=0; for instance c(x)=log(q) max(0,x-d0) with q>=1. Put b_i=sum_(s=1..i)c(n_s-n_(s-1)), w_v=1 on S0 and w_(n_i)=exp(b_i). The exact complex weighted vector on S0 is x_v=a_v r^v; on S1 it is y_n=w_n a_n r^n. Define matrices by

    L_(n,v) = K_(n,v) w_n,              n in S1, v in S0;
    T_(n,v) = K_(n,v) w_n/w_v,          n,v in S1, v<n;
    T_(n,v) = 0 otherwise.

These are matrices of the ACTUAL supported coefficients, not a surrogate log jet. Set
A=||L||_F^2, B=||T||_F^2, E0=||x||_2^2>0, J=||Lx||_2^2/E0. The two Frobenius charges distinguish cross-cut injection from internal repair; J retains all signed/complex interference in the actual injection.

Define psi(B) as the unique nonnegative solution of psi+exp(-psi)-1=B; psi(0)=0. For every 1<=j<=m, if eta=sum_(i=j..m)|a_(n_i)|^2 r^(2 n_i)/E0 then

    eta exp(2 b_j) <= exp(psi(B)) J <= exp(psi(B)) A.       (1)

In particular if eta>0, A>0 and

    2 b_j + log(eta/A) <= psi(B) <= B+1.                  (2)

The last bound may be replaced by log of the exact finite rational multiplier

    R_m(B) = ((m+B)/(m-1))^(m-1)   (m>=2); R_1(0)=1,

in (1). One may also take min(exp(psi(B)),R_m(B)). Unlike the earlier convex path count, (1) needs no prefix cardinality loss, and zero source cannot be repaired by internal amplification. It incorporates actual coefficient phases through J and actual degree denominators through K.

## Proof of (1)

Coefficient comparison of the exact entire identity gives the displayed K. All sums at degree n are finite. After restricting to the true support and multiplying by w_n, the recurrence is exactly y=Lx+Ty. Since T is strictly lower triangular, M=I-T is invertible and det M=1. Its Gram M* M is positive definite; let its positive eigenvalues be lambda_1,...,lambda_m with s=min lambda_i. Their product is 1 and their sum is m+B: the cross trace vanishes because T has zero diagonal. Thus s<=1. If m=1, T=0 and y=Lx. Otherwise

    1/s = product of the other m-1 eigenvalues
        <= ((m+B-s)/(m-1))^(m-1)
        <= R_m(B).

Taking logs and using log(1+u)<=u for u>=0 gives -log s <= B+1-s. Set v=-log s>=0, obtaining v+exp(-v)-1<=B. The left side starts at zero, is strictly increasing on positive v and tends to infinity. Hence v<=psi(B), and also psi(B)<=B+1. The elementary minimum-eigenvalue inequality ||My||^2>=s||y||^2 now yields ||y||^2<=exp(psi(B))||Lx||^2. Cauchy on each row of L gives ||Lx||^2<=A E0. Since b_i is nondecreasing, ||y||^2 dominates exp(2b_j) times the actual tail-band energy. This proves all stated inequalities, with the finite rational variant directly from AM-GM. This is finite-dimensional determinant algebra, not a new external analytic input or an independence assumption.

## Shift incidence and infinite-tail consequence (P=1)

Convexity and c(0)=0 imply c(u)+c(v)<=c(u+v): compare each value to its chord from 0 to u+v. Monotonicity and telescoping along the supported gaps therefore imply w_n/w_v<=exp(c(n-v)) for every edge, including a prefix edge v<=C. This also follows directly for the hinge costs. For zero-free F, let H_d=[z^d]H and

    W_d=|H_d|^2 r^(2d) exp(2c(d)), U=sum_(d>=1) W_d.

Then the actual kernel is H_(n-v) r^(n-v)/n. Consequently

    A <= Ah = sum_(d>=1) W_d sum_(n in S1, n-d in S0) 1/n^2;
    B <= Bh = sum_(d>=1) W_d sum_(n in S1, n-d in S1) 1/n^2.  (3)

These are positive weighted differences of actual supports, not products of independently estimated marginals. The crossing gap g=n_1-n_0 forces every cross edge length d>=g. For a fixed d, there are at most min(d,k_C) possible crossings, k_C=|S0|: each source is in (C-d,C] and each source gives a unique target. Thus

    A <= X_C := (C+1)^(-2) sum_(d>=g) min(d,k_C) W_d.       (4)

For the internal charge, each fixed n has at most one predecessor for a given d, so B<=U sum_(n in S,n>C)1/n^2. With the actual upper-density envelope delta_C=sup_(t integer>=C) |S intersect [0,t]|/(t+1), the latter sum is at most

    delta_C [2/(C+1)+1/(C+1)^2] <= 3 delta_C/(C+1).

Indeed write 1/n^2=integral_n^infty 2 t^(-3) dt and sum nonnegative integrands; for t>=C+1 the count is at most delta_C(floor(t)+1)<=delta_C(t+1). This proves

    B <= Y_C := 3 delta_C U/(C+1).                           (5)

Suppose U is finite. For fixed r this is automatic for the hinge costs because H is entire: exp(c(d))<=q^d and the weighted squares are summable by Cauchy on any circle of radius >qr. For every finite D use (1), (4), (5), then send D to infinity by monotone convergence of the nonnegative true Taylor energies. The weights on any fixed support index and n_1 do not depend on D. This proves the genuine infinite-tail estimate

    [sum_(n>C)|a_n|^2 r^(2n)/E0] exp(2c(g))
        <= X_C exp(psi(Y_C)).                               (6)

The left is not a finite-jet proxy. At an actual half-energy radius of a zero-free candidate the bracket is 1, so X_C must be positive and

    2 c(g) - log X_C <= psi(Y_C).                            (7)

Thus the next joint extraction target is to find a cofinal cut and radius violating (7), or its sharper actual-incidence form (1). In particular, a tiny cross-cut injection is not enough: it must beat the internal squared-symbol overlap budget. The dimensionless internal budget uses the upper-density envelope, never lower density. No uniform control of U along actual median radii is assumed; arbitrary entire G can make U large. For general P, use (1) with its exact kernel; the bound (5) does not automatically apply because the polynomial term lacks the degree denominator.

## Adversarial controls

* Lattice exponentials exp(beta z^p) (beta>0) have support p times the nonnegative integers. With c(p)=0 only nearest supported predecessors contribute. At cutoff C=kp the crossing charge is exactly (beta r^p/(k+1))^2 when the first next support is included. At beta r^p=k+1 that charge is one despite arbitrarily small positive density 1/p. This prevents an upper bound on X_C from density alone uniform in the family. It is not one globally density-zero function.
* For H0>=2, let G=sum_(d=1..H0)(-1)^(d+1) z^d/d, F=exp G. Direct formal multiplication by the truncated logarithm identity shows F=1+z+(-1)^(H0+1)z^(H0+1)/(H0+1)+O(z^(H0+2)). The first jet is fixed and the blank window is exact. With C=1,D=H0+1,c=0 only the source v=1 contributes to the first new coefficient. At r=1, A=1/(H0+1)^2, J=eta=A/2, B=0, so the exact-injection inequality (1) is attained. At r=(H0+1)^(1/H0), A=1 and eta=r^2/(1+r^2)>1/2: the first coefficient after the arbitrary blank can already bear comparable energy. This kills a proposed uniform small-injection bound based merely on the length of the blank or fixed first jet.
* Deleting the prefix injection from a finite triangular system forces the whole tail to vanish regardless of its internal charge. This is the pertinent source/internal perturbation test.

All controls are consistent with the full problem remaining open.

## Verification and residual

The exact BigInt rational checker check.js was executed in a JavaScript runtime: 120,352 counted assertions, 18 entire polynomial-log fixtures (including signed finite polynomial factors), 324 differential recurrence checks, 10,413 gauged signed recurrence checks, 81,333 convex gauge checks, 1,566 determinant energy and source Cauchy checks each, 10,413 band energy and injection checks each, 1,296 each shift incidence/crossing/inverse-square checks, and 192 independent signed triangular fixtures and 192 zero-source perturbations, plus blank controls. Command for independent replay: node research/cross-cut-injection-517/check.js. Finite arithmetic checks do not certify the analytic infinite-tail theorem. Lean/Lake absent from the local PATH; no new Lean declaration, warning-free build or transitive axiom audit for this result. Dedicated exact-head arithmetic workflow; its outcome must be checked at the final head.

Next flip: jointly control the ACTUAL low-to-high squared symbol injection and internal overlap at an energy-bearing band of one fixed globally upper-sparse finite-fiber entire F, including finite P. Without that, the result is a written supporting theorem, not a certified reduction or resolution. No external submission, priority claim or GRH premise.
