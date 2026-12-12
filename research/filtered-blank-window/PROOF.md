# Filtered blank-window repair: simultaneous logarithmic moment lower bounds

Status: unconditional written necessary condition for every finite-fiber candidate, exact rational regression, not a kernel-certified analytic result or solution of unrestricted #517.

## Scan / pin / backward gap ledger

Canonical Svyable/formal-conjectures main AGENTS.md blob 0e9ed03d43828254182649b4f99e02c3832305dd read before research. Exact source FormalConjectures/ErdosProblems/517.lean blob 41f277cb76d31a525d257cbb79e27149207ec11a: for strict increasing exponents n_k with n_k/k -> infinity, nonzero a_k and a sum at every complex z, every value has infinitely many distinct preimages. Own main 5cf834053745f20239324e5d5ca9f10b33d66ce3, Challenge.lean blob a8f5f31c4ca8ac8cf3e0569374ecec127e31af83 (the challenge currently includes an order restriction; this note does not change it).

Backward skeleton: negate the exact source -> subtract the value, divide by initial monomial and normalize constant to 1 -> F=P exp G, P(0)=1, G(0)=0 -> show positive upper density for every transcendental such F. Finite-zero factorization follows by factoring the finitely many zeros with multiplicities and integrating the entire logarithmic derivative of the zero-free quotient on C. Changing finitely many initial coefficients and shifting indices preserves zero support density. The source Fabry ratio is equivalent to zero density of the complete Taylor support, not merely sparse cutoffs. Whole target remains open.

Read own main BOREL-RESIDUE-RIGIDITY, RECIPROCAL-REFLECTION-DEFECT, DYADIC-ANNULUS-WALL, coefficient-tail-obstruction, antidecay-growth and block-decay notes; screened live PRs #13, #18, #38, #41–43. The existing adjacent-resultant route measures original root radii; adaptive log transport measures high-frequency phase variance. Here choose a different gap: exact root-of-unity filtering of the entire logarithmic jet on a blank window, including all true finite zeros with no approximation or loss from near-root mismatch. This yields a simultaneous, nonprobabilistic anti-decay requirement for G and a quantitative upper bound on the blank-window length relative to actual escape radius and growth. No Borel theorem, external claims or GRH assumptions are used.

## Theorem

Let F=P exp G be normalized as above, D=deg P, and let T be an exact Taylor section of degree n>D. Suppose F and T agree through degree M>=n (so every coefficient in (n,M] is zero). Write G(z)=sum_{m>=1} g_m z^m. Let r be the (D+1)-st smallest modulus of the n roots of T, counted with multiplicity. Assume r>=2A where A is the largest modulus of a root of P (A=0 if D=0). These hypotheses eventually hold at every sufficiently large exact section of a finite-fiber function: uniform Taylor convergence and Rouche on fixed circles enclosing P show exactly D roots remain bounded and the remaining roots escape every fixed disk.

For EVERY positive integer q with q*n<=M define

    B_q(r)=prod_{alpha:P(alpha)=0} ((r/|alpha|)^q+1)/((r/|alpha|)^q-1),
    C_q=1+B_q(r),   C_D=1+3^D.

Roots in the product are repeated according to multiplicity. Empty product =1. Then C_q<=C_D and there exists j in {1,...,n} such that

    |q*j*g_(q*j)| r^(q*j) > C_q^(-j) >= C_D^(-j).             (1)

The q-lattice witness is valid for each q separately, not just on average or with an exceptional modulus set. No lower bound on near-root separations within P or T is required, and no matching of near roots between the two polynomials is performed.

### Proof

Write T(z)=prod_{i=1}^n (1-b_i z), P(z)=prod_{i=1}^D (1-c_i z), with reciprocal roots b_i,c_i nonzero. Put omega=exp(2 pi i/q). The elementary factor identity prod_{l=0}^{q-1}(1-u omega^l)=1-u^q follows by comparing the q roots and constant terms. Thus with x=z^q,

    T_q(x)=prod_i (1-b_i^q x)=prod_l T(omega^l z),
    P_q(x)=prod_i (1-c_i^q x)=prod_l P(omega^l z).

Multiplying the exact jets modulo z^(M+1) preserves agreement; each factor is a unit at zero. Geometric-sum orthogonality gives sum_l G(omega^l z)=q sum_{j>=1}g_(q*j) x^j. Since q*n<=M, the degree-n polynomial T_q is exactly the degree-n Taylor truncation of P_q exp L_q where L_q(x)=q sum_{j>=1}g_(q*j)x^j. This also follows from the nested power sum identity q*j*g_(q*j)=sum_i c_i^(q*j)-sum_i b_i^(q*j) for these indices. It includes the exact P contribution; near-root error multiplied by high powers is never discarded.

Set s=r^q and t=1/C_q in (0,1). Suppose every j<=n violates the strict conclusion (1), i.e. |j [x^j]L_q| s^j<=t^j. Write exp L_q=sum e_j x^j, e_0=1. Differentiation gives

    j e_j = sum_{h=1}^j h [x^h]L_q * e_(j-h).

Inductively |e_j| s^j<=t^j through n: the triangle inequality gives at most j t^j for the right-hand side after scaling. This proof needs no information on coefficients beyond n.

Writing P_q=sum p_i x^i, coefficient multiplication and the triangle inequality on |x|=s give

    |T_q-P_q| <= (sum_{i=0}^D |p_i|s^i) sum_{j=1}^n t^j.

Also sum_i |p_i|s^i <= prod_i(1+|c_i|^q s) and |P_q(x)|>=prod_i(|c_i|^q s-1)>0. The ratio is at most B_q(r). Since the finite geometric sum is STRICTLY smaller than t/(1-t), we obtain

    |T_q-P_q| / |P_q| < B_q(r) * t/(1-t) = 1.

Rouche gives exactly D roots inside |x|=s, and strict inequality precludes a zero on the circle. But by construction T_q has at least D+1 roots in the CLOSED disk, because the moduli of its roots are the q-th powers of those of T (multiplicities retained even if powers coincide). Contradiction, proving (1). The bound C_q<=C_D follows from (v+1)/(v-1)<=3 for v>=2. In fact at fixed D the exact constant tends to 2 as q or r/A grows. No external analytic estimate is needed.

## Growth and marginal completion across moduli

Define H(z)=z G'(z) and M_H(R)=max_|z|=R |H(z)|. With lambda>1, (1) supplies a Taylor coefficient at m=q*j whose magnitude on radius lambda*r exceeds (lambda^q/C_D)^j. For lambda^q>=C_D this is >=lambda^q/C_D. Cauchy's coefficient integral gives M_H(lambda*r)>lambda^q/C_D in this case. If lambda^q<C_D, the following weaker bound is automatic. Taking q=floor(M/n) and using q<= (log C_D+log^+ M_H(lambda*r))/log lambda yields the explicit necessary inequality

    M/n < 1 + (log C_D + log^+ M_H(lambda*r))/log lambda.       (2)

Here log^+x=max(0,log x), with value 0 at x=0. M is the last blank cutoff, not the next nonzero exponent. This is a function-dependent bound; it cannot be made uniform merely from fixed initial moments.

For the marginal completion, suppose Q>=1, (2Q-1)n<=M and lambda^Q>=C_D. Choose one witness j(q) from (1) for each integer q in [Q,2Q). Set m(q)=q*j(q). Any particular integer m can be hit by at most n moduli: for each j in {1,...,n} there is at most one q=m/j. Therefore the image contains at least ceil(Q/n) distinct indices in [Q,(2Q-1)n], all with |m g_m|(lambda*r)^m > lambda^Q/C_D. The exact finite second-moment lower bound is

    sum_{m=Q}^{(2Q-1)n} |m*g_m|^2 (lambda*r)^(2m)
       > ceil(Q/n) * lambda^(2Q) / C_D^2.                     (3)

Orthogonality of circle characters (or Parseval proved by integrating finite Taylor sums then using uniform convergence of H on the circle) makes this a lower bound on the full circular mean square of H. No independence, random phase, or residue occupancy premise is used. The image multiplicity may be improved using exact divisor counts, but doing so does not address the main wall. This lower bound transports low-jet agreement to high logarithmic-derivative coefficients, rather than claiming high coefficients of F itself.

## Falsifiers and verification

Sharp exponential growth scale: T=1-z, P=1, G_M=-sum_{j=1}^M z^j/j. Then exp G_M agrees with T through M exactly, n=r=1, q=M. For every lambda>1,

    M_H(lambda)=sum_{j=1}^M lambda^j
                =lambda*(lambda^M-1)/(lambda-1).

Equality for the maximum follows by evaluating at the positive real point and the triangle inequality. Hence log M_H(lambda)=M log lambda+O_lambda(1) as M->infinity: no uniform sublogarithmic growth price in (2) can hold even with fixed n,r and first logarithm coefficient. This is a family of entire zero-free functions, not one fixed sparse-support function. The prior nested-cascade wall remains relevant for a single function. Cutoff necessity: T=1-z and F=exp(-z) agree only through M=1; q=2 violates q*n<=M and the predicted witness g_2 is zero. Thus the cutoff is not dispensable. Nothing here implies that qualitative occupancy supplies a bounded return.

Exact rational checker check.py was run locally in both normal and optimized Python: 192 fixtures (arbitrary repeated and signed reciprocal roots, D=0..3), 856 filtered moduli, 64 sharp blank jets, cutoff falsifier. It checks factor-product coefficients against the independent logarithmic derivative recurrence, exact C_q bounds, strict witness, growth and deterministic collision capacity. It does not certify analytic Rouche or the infinite conjecture. Local Lean/Lake unavailable; finite recurrence-majorant candidate and its audit gate are separate, not a claim of kernel certification.

## Residual

This genuinely constrains the entire logarithmic derivative at the *same* escaping section even for finite fibers of arbitrary multiplicity. But zero support density of F does not control M/n: it allows consecutive supported-degree ratios tending to 1 (e.g. n_k=k^2). For such supports q is often only 1, while the high-frequency window in (3) does not force positive Taylor-support density. Nor does a large coefficient of G imply a nonzero coefficient of F at the same index. The exact next high-leverage obligation is to replace the long blank hypothesis q*n<=M by a quantitative defect inequality for sparse nonzero repair terms over the entire interval (n,M], controlling the error in the filtered product at s=r^q; or to demonstrate a sharp obstruction to such a replacement. Full Fabry rigidity remains open. No submission, third-party monitoring, external literature search, priority claim, or solved-status change.
