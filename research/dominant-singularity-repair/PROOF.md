# Dominant logarithmic singularities: a spectral repair-support budget

Status: WRITTEN unconditional supporting inequality, exact rational regression; not unrestricted Erdős 517, not a kernel-certified analytic theorem.

## Specification and gap ledger

Own main 5cf834053745f20239324e5d5ca9f10b33d66ce3; canonical Svyable/formal-conjectures AGENTS.md on main blob 0e9ed03d43828254182649b4f99e02c3832305dd and exact unrestricted FormalConjectures/ErdosProblems/517.lean blob 41f277cb76d31a525d257cbb79e27149207ec11a read. Own Challenge.lean blob a8f5f31c4ca8ac8cf3e0569374ecec127e31af83 is restricted to variants. Full target: strict increasing n, n_k/k -> infinity, every a_k nonzero, series sums at every complex z => every complex fiber infinite. A finite fiber gives F=P exp G by removing its finitely many zeros with multiplicity and integrating the zero-free quotient's logarithmic derivative on the simply connected plane. Remove any initial monomial and normalize P(0)=1, G(0)=0, which preserves positive upper-support-density questions. Conversely any transcendental P exp G with zero upper Taylor-support density is a counterexample (zero fiber). Thus the open apex is precisely exclude such zero-density supports, not merely bound the lower density.

Screened main reciprocal reflection, dyadic annulus wall, Borel residue rigidity, adjacent gap density, rank truncation, and all open PR descriptions through #46. Read #46 proof at 89ff811c04fc96e33a529a66244c80bc518085ee. It bounds one repair per degree-width block using backward recurrence. Here we exploit exact singularity amplitudes, replacing that counting scale by an explicit positive fraction of individual repair indices when the residual energy and phase interference are controlled. No external result (including Borel independence), GRH assumption or unmerged theorem used as a proof premise. No priority claim.

Backwards skeleton: full #517 <- positive upper density of P exp G <- a uniform lower fraction of required repairs on sufficiently many actual doubling windows. This iteration proves a conditional-on-finite-data quantitative inequality, with no extra mathematical assumptions. Missing: force its right-hand side to stay positive uniformly for the moving sections of a single hypothetical counterexample, rather than only at a fixed section. Angular cancellation and delayed asymptotic onset are explicit barriers. No finite window is assumed to imply an infinite density statement.

## Exact singularity expansion

Let T(z)=sum_(i=0)^d t_i z^i, d>deg P, T(0)=P(0)=1. Let alpha run over distinct nonzero roots of T or P, with signed multiplicity c_alpha=ord_alpha T-ord_alpha P; discard those with c_alpha=0. This set is nonempty because d>deg P. Put s_alpha=ord_alpha T (0 allowed), and

    r=min |alpha| over retained roots,
    s=min s_alpha among retained roots on |alpha|=r,
    H={alpha: |alpha|=r, s_alpha=s},
    v_alpha=-c_alpha alpha^s T^(s)(alpha) for alpha in H,
    omega_alpha=r/alpha,
    E=sum_H |v_alpha|^2, W=sum_H |v_alpha|.

E,W>0 by exact multiplicity. Write h=T log(T/P)=sum b_m z^m as the logarithmic germ normalized at 0. For m>d, using falling factorial (m)_j=m(m-1)...(m-j+1), (m)_0=1, we have the exact identity

    b_m = -sum_alpha c_alpha alpha^(-m)
                 sum_(j=0)^d alpha^j T^(j)(alpha)/(m)_(j+1).       (1)

Proof: normalized factorization gives log(T/P)=-sum_alpha c_alpha sum_(k>=1) (z/alpha)^k/k on a sufficiently small disk. Multiply by T and collect degree m>d. The inner sum before simplification is sum_i t_i alpha^i/(m-i) = integral_0^1 x^(m-1) T(alpha/x) dx. Expand T about alpha, a finite exact Taylor expansion. The j-th integrand is alpha^j T^(j)(alpha)/j! times x^(m-1-j)(1-x)^j. Integrating by parts j times gives integral = j!/(m)_(j+1): the boundary terms vanish at both endpoints when j>0, and the j=0 base integral is 1/m. This proves (1), also when a root belongs to P only or when T,P share roots.

Define A_m=sum_H v_alpha omega_alpha^m, and normalized defect y_m=(m)_(s+1) r^m b_m. For any integers B>=A>d let I=[A,B], L=B-A+1. Set

    e_j = B^(s-j) if j<s, and (A-d)^(-(j-s)) if j>=s,
    eps=sum_(alpha,j not leading or identically zero)
                 |c_alpha alpha^j T^(j)(alpha)| (r/|alpha|)^A e_j.

In this sum omit j<=s at |alpha|=r: for j<s all derivatives vanish, and j=s supplies exactly the leading A_m (or zero). At farther roots retain all j=0,...,d. For m in I, |y_m-A_m|<=eps. Indeed the ratio (m)_(s+1)/(m)_(j+1) is at most B^(s-j) if j<s; otherwise its denominator consists of j-s factors each >=A-d. Since |r/alpha|<=1 the radial bound holds. In particular for each fixed T,P, the exact error y_m-A_m tends to zero as m tends to infinity: use the same estimate with A=B=m, since the farther-root exponential factor beats every fixed power of m. This assertion is not uniform in a changing T.

## Deterministic second moment and support bound

Distinct alpha in H give distinct unit phases omega_alpha. Put

    D=sum_(alpha != beta in H) 2 |v_alpha v_beta| / |1-omega_alpha conjugate(omega_beta)|

(sum over ordered pairs, zero if H has one element). Expanding the square and summing the geometric series gives, on every I,

    sum_I |A_m|^2 >= L E-D,       |A_m|<=W.                        (2)

No independence, distribution assumption, or choice of phase origin is used. This is an exact finite Fourier second-moment bound.

Suppose F=P exp G agrees with T through M>=d. Let I be any nonempty subinterval of [M+1,2M+1]. Let K count the supported coefficients of F in I, and define

    u_m=[z^m](T G),
    U=sum_I |(m)_(s+1) r^m u_m|^2.

Then the following repair-support inequality is unconditional:

    K W^2 >= L E-D-(sqrt(U)+sqrt(L) eps)^2.                      (3)

A weaker rational-testable form replaces the final square by 2U+2L eps^2.

Proof: near zero log(F/T)=log(1+(F-T)/T) equals (F-T)/T modulo degree 2M+2 because the omitted square has order >=2M+2. Its normalized germ is G-log(T/P). Thus for every m in the repair window, [z^m]F=u_m-b_m. On every absent repair index, u_m=b_m, hence |A_m|<=|(m)_(s+1) r^m u_m|+eps. Sum the squares on absent indices using the Euclidean triangle inequality (obtained by Cauchy-Schwarz), and use |A_m|<=W on the K other indices. Compare to (2). This proves (3) and the weaker form. It allows arbitrary nonzero repairs and counts each actual index just once. No proof or theorem about subsequent nonlinear windows is inferred.

Consequences: if D/L<=E/4, U/L<=E/16 and eps<=sqrt(E)/4, then K/L>=E/(2W^2)>=1/(2|H|). The last inequality is Cauchy-Schwarz. Thus under explicit checkable conditions the required repair count is proportional to window length rather than merely one per degree-width block. For H a singleton, if the normalized u_m and eps are both <|v_alpha|/2, every repair index is nonzero. The strict inequalities matter.

For each fixed T,P the defect h itself has lower asymptotic support density at least E/W^2: for any eta>0, take A so large that |y_m-A_m|<=eta for all m>=A. On absent h coefficients |A_m|<=eta; on supported indices |A_m|<=W. Apply (2) on [A,B] and let B tend to infinity, then eta to zero. This is a theorem about h, not the entire F. Also for fixed T and fixed entire G, Cauchy at any S>r bounds |u_m|<=max_(|z|=S)|TG| S^(-m), so its normalized coefficients tend to zero. Both limits are fixed-section statements. No use of the invalid premise that a fixed T agrees with one transcendental F through arbitrarily large M.

## Adversarial boundaries

1. T=1-z^d, P=1: r=1,s=1, |H|=d and equal leading amplitudes v=d. The normalized spectral sequence is exactly d^2 at multiples of d and zero elsewhere. Direct expansion gives b_(jd)=1/[j(j-1)] for j>=2 and all other sufficiently large coefficients zero. Its density 1/d attains E/W^2. Degree-independent fraction cannot follow from (2) alone.
2. Even fixing the first Taylor/log coefficient and requiring escaping roots and sparse sections does not uniformly bound E/W^2 below. For integer R>=2 put

       T_R=(1-(z/R)^n)(1+z/(2R))^(2R), P=1,

   with n>2R+1 and n>=3^(4R). Then T_R'(0)=1, every root has modulus R or 2R, the support count is <=2(2R+1) and degree n+2R. Its nearest-root set has n simple roots alpha=R omega, and v_alpha=n(1+alpha/(2R))^(2R). Consequently

       E/W^2 <= max|v|/W <= 3^(2R)/n -> 0.

   Both support density and the guaranteed spectral fraction tend to zero. Every T_R is an exact finite jet of a zero-free entire function exp([log T_R]_<=degree T_R), with the fixed first derivative. This family varies the entire function; it is neither a fixed-F nested counterexample nor a falsifier of a bound that uses all scales. It kills attempts to uniformly lower-bound this particular leading spectral ratio from those local conditions alone. It does not assert that the actual h-tail density is small (subleading poles can produce further support).
3. Arbitrarily long blank windows are possible by G=[log(T/P)]_<=2M+1. Then u=b over the window and the energy term pays for all cancellations. This does not satisfy a small-U hypothesis.

## Replay and status

Independent exact Fraction coefficient division for logarithms, polynomial multiplication, derivative expansion, interval energy and support checks: python3 research/dominant-singularity-repair/check.py and python3 -O thereof. Both local runs passed 96 exact jets and 1632 normalized coefficient rows, plus cancellation and P-only controls. The tests include negative/positive rational roots, shared and repeated roots, fixed P, and arbitrary signed repairs. The first run exposed float division in a constant-polynomial zero coefficient; repaired by explicit Fraction casting and reran both modes. Tested checker blob c321d91124826b9bf34927b3c0323f24f6bda0bd. The complex phase proof is written, not inferred from real-root tests.

Finite counting Lean candidate and scoped CI gate provided; no local Lean executable and no kernel/axiom certification claimed before exact-head checks. No change to Challenge.lean, comparator, solved status or publication. Next flip: group all radial layers rather than only the nearest layer, and prove that the sum of their normalized repair-support constraints cannot be repeatedly canceled by small entire-log tails at the actual moving cutoffs. This needs genuinely synchronized quantitative control, not a lower bound on the single-layer ratio (falsified above). Unrestricted rigidity remains open.
