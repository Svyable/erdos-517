# Bilateral gap positional rigidity for a fixed polynomial logarithm

Status: algebraic coefficient-level theorem candidate; exact-head independent
replay required. The full analytic bridge below is written, including the
older spectral blank-window transport. No unrestricted Erdős #517 claim.

## Exact finite target

Let F = P exp Q with complex polynomials P,Q, P≠0, d=deg Q≥1,
m=deg P. Remove the power of z from P (this only translates support and
reduces m), so P(0)≠0. The polynomial case Q constant has finite support
and is excluded from the transcendental/fiber argument. Put D=z d/dz,
B=D P+P D Q and p=min{j>0:B_j≠0}, the first nonconstant Taylor index of
F; p is well-defined for a nonpolynomial F. Denote the ordered actual
Taylor support by s_0<s_1<..., its gaps by g_i=s_(i+1)−s_i. Assume
M=max(m,p)≤d. The explicit bound for every integer L≥0 is

    s_(3L) ≤ s_0 + L(2d+M) + d(d−M) + m.

Consequently every index i≤3L with the RHS ≤N is an actual support
point in [0,N], and lower support density is at least 3/(2d+M),
strictly stronger than the elementary 1/d when M<d. This is a finite
defect bound, not a claim of the strongest known asymptotic density.

## Algebraic spine

The normalized recurrence is the coefficient identity P D F = B F:

    P_0 n a_n = Σ_(j≥1) [B_j−(n−j)P_j] a_(n−j).

Its width is d+m, P_j=0 for j>m and B_j=0 for j>d+m. The Lean
statement uses an arbitrarily padded finite sum through d+m+p and a
zero extension to integer indices. It assumes the exact recurrence and
support enumeration. These are the written standard Taylor identities
of the actual polynomial-log model, not an extra analytic assertion.

Consider actual consecutive gaps x,y,z, with n the support point
between y and z. If x+y>d+m and z>p, there is only one earlier
support n−y in the recurrence at n, and only n−y,n in the recurrence
at n+p. If y≤d and x≤d, the condition implies y>m. Thus

    P_0 n a_n = B_y a_(n−y),
    0 = (B_p−nP_p) a_n+B_(p+y) a_(n−y).

The first equation implies B_y≠0. Eliminate the actual nonzero
coefficient to obtain

    n(P_0 B_(p+y)−P_p B_y)+B_p B_y=0.

The constant B_p B_y≠0, so for a fixed y there can be at most one
natural n. Among disjoint triples with all three gaps ≤d, there are at
most d−m offending triples (unique middle gap in {m+1,...,d}).
This is an effective absolute-position lock, unlike a bare gap mask.

For regular triples not offending, x+y≤d+m or z≤p, hence their sum
≤2d+M. An offending regular triple has excess ≤d−M. For irregular
triples E=(x−d)_+ +(y−d)_+ +(z−d)_+≥1, and their total excess over
2d+M is at most (d−M+1)E.

The older #3 spectral blank-window theorem says at most m starts of
d consecutive zero coefficients (including overlapping windows).
It has a kernel-checked abstract block-matrix root-count lemma
Erdos517.SpectralGap.upper_triangular_block_bound and recurrence
window_nonzero in Erdos517/SpectralGap.lean. The identification with
actual complex Taylor coefficient windows is written in
research/distinct-fiber-gap-bound/SPECTRAL-BLANK-WINDOWS.md, not
kernel-transported. Each complete gap g>d supplies exactly g−d
distinct blank starts, so the theorem gives Σ(g_i−d)_+≤m. The new
Lean finite_span_bound explicitly takes that budget as hypothesis.
Sum the charges: (d−M)(d−m)+(d−M+1)m = d(d−M)+m.
The finite section witness follows by monotonicity. No asymptotic
limit transport or unconditional analytic closure is hidden in Lean.

## Entire-function bilateral tariff (written, not required for the finite proof)

For F=P exp G entire with P of degree m, roots alpha_i and
H=D G=Σ h_j z^j, use the actual #136 Laurent recurrence at r>max|alpha_i|:

    (n−m)a_n = Σ_(j≥1) h_j a_(n−j) + Σ_(j≥1) b_j a_(n+j),
    b_j=Σ_i alpha_i^j.

At an actual maximum term n for r with predecessor gap g and successor
gap G_+, blank n+l (1≤l<G_+) forces

    |h_l|r^l ≤ Σ_(j≥l+g)|h_j|r^j
      + Σ_i (|alpha_i|/r)^(G_+−l)/(1−|alpha_i|/r).

This is a simultaneous two-sided constraint at one radius;
it follows by division by |a_n|r^n and the actual max-term bound
on all other coefficients. It is not a uniform high-harmonic upper
bound. A genuine entire equality client is exp(z^m−z^(2m)/2):
at r=1, n=m has prior gap m and successor gap 2m, and the h_m and
h_(2m) charges have equal magnitudes. In variable u=z^m the exact
recurrence k c_k=c_(k−1)−c_(k−2) shows |c_k|≤1 by induction and
c_0=c_1=1,c_2=0,c_3=−1/3. This is not a globally sparse Fabry
counterexample.

Dropping isolated-predecessor condition is false even for true
exp Q. Take H=z+z²−2z³, Q=z+z²/2−2z³/3:
a0=a1=a2=1, a3=0, a4=−1/4. At n=2,g=p=1 dropping the third
actual predecessor would falsely impose 2=−1. The actual earlier
a0 lies inside the recurrence window and is load-bearing.

## Classical literature boundary

The exact asymptotic density for the fixed polynomial-log case is
also a classical composition, stronger than this elementary finite
estimate. Bézivin (1989), with regular singularity conditions, and
Methfessel (2000), general polynomial recurrence version, establish
zero-set decompositions into arithmetic progressions and a set of
zero density, as surveyed in Bell–Burris–Yeats
(arXiv:1105.6078, pp. 2, 10). A modern stronger zero-Banach-density
form is Bell–Ghioca–Tucker, Recurrence in Algebraic Dynamics,
Theorem 3.5.1. P exp Q is D-finite by its first-order differential
identity. Let g be the gcd of positive exponents of Q, and let R be
the residue classes modulo g represented in supp P. The support
density is |R|/g: a root-of-unity projection mod t onto residue a
is a finite sum of polynomials times exp(Q(omega^j z)); group equal
exponents, whose stabilizer has size gcd(t,g). Linear independence
of polynomial multiples of exponentials of distinct polynomials
(mod constants), proved by choosing a ray with strictly ordered
leading real differences and removing the dominant term, shows the
projection is polynomial iff identically zero iff P has no term
of degree a mod gcd(t,g). Hence every eventual-zero arithmetic
progression is contained in a residue class formally absent from
P exp Q, with all other zero coefficients in a density-zero set.
This composition is not used in the finite theorem, not claimed
novel, and not Lean certified here. It supplies no comparable
explicit finite defect; that is the point of the positional argument.

Unrestricted #517 still asks about an entire logarithm of unbounded
degree. The new bound scales as 1/d; no claim that a growing-degree
approximation preserves it relative to actual support. The residual
is an actual simultaneous high-symbol tail budget on cofinal
max-term radii (or an exact global alternative), not another fixed
model count. See #82 and #76 for quotient-mask and same-function
zero-defect obstructions, #134–136 for existing path and Laurent
recurrence estimates, and FC 517.lean blob
41f277cb76d31a525d257cbb79e27149207ec11a. No upstream, main or registry
action.
