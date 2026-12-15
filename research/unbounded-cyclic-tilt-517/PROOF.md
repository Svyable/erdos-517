# Unbounded cyclic tilts by superlevel compression

**WRITTEN supporting theorem; unrestricted Erdős 517 remains open.** The new
superlevel bound is proved directly below. The prediction-deficit application
uses the existing written (not kernel-certified) determinant envelope.

## Pinned specification and gap

Read canonical Svyable/formal-conjectures AGENTS.md on main, blob
19f84f57875843da5acdab4b03d264e073ba605c, and the exact
FormalConjectures/ErdosProblems/517.lean, blob
41f277cb76d31a525d257cbb79e27149207ec11a. Base of this branch:
d6ae34672959b5bdfbde02d8bf57d4b0fc60a74e. Read current own PR inventory
and #115 in full; reviewed #65, #66, #88, #119 and the recent prediction
frontier summaries. The local repo has no root AGENTS.md at main (404).
No external literature, external claims or GRH assumptions.

Apex: for strictly increasing natural exponents n_k with n_k/k -> infinity,
nonzero complex coefficients a_k, and HasSum (a_k z^(n_k)) (f z) for every
complex z, each complex fiber of f is infinite. The working written equivalent
is that no nonpolynomial entire F=P exp G, P a nonzero polynomial and G entire,
has actual Taylor-support upper density zero. Subtraction of a finite-fiber
value affects at most the constant coefficient; remove the finite zero divisor
with multiplicity and integrate the entire logarithmic derivative of the quotient.
Conversely enumerate the actual infinite zero-density support of such F.
Absolute local convergence of the original series follows by bounding terms on
a larger circle. No new kernel certification of this reduction.

Backwards ledger:
1. Contradict finite-fiber global zero upper support density.
2. Extract incompatible actual-shift recovery and logarithmic pressure on
   the same circles and cutoffs.
3. #115 supplies good comparable moduli via actual row collision and tail
   leverage, but its nonlinear product-moment error uses L/m_W, exponential
   in the size of a residue logarithm. Large pressure can therefore be
   inaccessible to the bounded-tilt theorem. This cycle replaces that
   dependence by a uniform large-amplitude superlevel estimate.

Step 3 is discharged in the written sense for single-mode tilts and more
generally for potentials with controlled near-maximum superlevel measure.
Step 2 stays open; no claim of alignment or global contradiction.

## 1. Actual shift geometry and a superlevel spectral count

Retain the notation of #115 (research/joint-cyclic-angular-recovery-517/PROOF.md).
Fix a radius r>0 and J>=1. For an entire nonzero F=sum a_n z^n use columns
C_(ij)=a_(i-j) r^i, j=0,...,J-1, a_k=0 for k<0. They belong to H^2 and
are linearly independent because a nonzero analytic F cannot annihilate a
nonzero polynomial. Let Phi=C(C* C)^(-1/2) be the isometry from C^J to H^2,
identified with its Fourier coefficient space. Use a finite row cutoff N and
a positive integer p. Remove tail rows i>N and all retained nonzero rows
that collide modulo p with another retained nonzero row. Let R be projection
onto the remaining rows L_p; they have pairwise distinct residues modulo p.
Write tau=tr(Phi*(I-R)Phi), so 0<=tau<=J. All support and leverage come from
the actual F rather than its outer factor.

Let E be any measurable set on the unit circle of normalized Haar measure
alpha>0 and T_E multiplication by 1_E(z^p). On the good-row subspace,
R T_E R=alpha R: the Fourier coefficients of 1_E(z^p) vanish away from
multiples of p by cyclic orthogonality, and no distinct good rows differ
by a multiple of p. The identity is valid also for indicators since the
good subspace has finite row support.

Set B=Phi* T_E Phi. It is a positive contraction. Choose an orthonormal
eigenbasis x_i of B with eigenvalues b_i; set a_i=||(I-R)Phi x_i||^2.
Then sum a_i=tau. Since T_E is an orthogonal projection in full L^2,
the reverse triangle inequality gives

    sqrt(b_i) = ||T_E Phi x_i||
       >= (sqrt(alpha(1-a_i))-sqrt(a_i))_+.

If a_i<=alpha/16, the first square root is at least
(3/4)sqrt(alpha) and the second is at most (1/4)sqrt(alpha).
Consequently b_i>=alpha/4. Hence the number k of eigenvalues strictly
below alpha/4 satisfies

    k <= min(J, 16 tau/alpha).                                      (1)

This is a deterministic spectral count. No independence, sign assumptions
on Taylor coefficients or quantitative first-return bounds enter it.

## 2. A lower bound uniform in the tilt amplitude

For any positive bounded circle weight W_0 with global lower bound m>0 and
with W_0>=w>=m on E, write W(z)=W_0(z^p) and K=Phi* W Phi. In quadratic
form order,

    K >= m I+(w-m)B.

Positive determinant monotonicity follows by congruence with the inverse
square root of the smaller positive matrix: the resulting eigenvalues
are all >=1. Thus

    det K >= m^k max(m,w alpha/4)^(J-k),

and, by taking logs and dropping the favorable k log(4/alpha) term,

    log det K >= J log w - J log(4/alpha)
                           - min(J,16 tau/alpha) log(w/m).          (2)

In particular this avoids any exponential factor 1/m in the error.
For the actual shift angular law from #115, expansion of the two
determinants and Fubini gives det K = E prod_(l=1)^J W_0(z_l^p).
This is a joint product moment, not an independence assumption.

More generally, for W_0=exp(t V), t>0 and continuous real V, put
v_max=max V, v_min=min V. Choose delta between zero and v_max-v_min
such that the superlevel E={V>=v_max-delta} has measure alpha>0
(the constant case is exact). Taking m=exp(t v_min) and
w=exp(t(v_max-delta)) in (2) gives

    log det K/(Jt) >= v_max-delta-log(4/alpha)/t
                       -min(1,16 tau/(J alpha))(v_max-v_min).       (3)

The upper bound is v_max, since K<=exp(t v_max)I. For a fixed continuous
shape V and arbitrary moving J,p,r,F with tau/J->0 and t->infinity,
first choose delta>0 and its positive alpha, then take the limit and
send delta to zero. Thus the normalized log product moment tends to
v_max. For varying shapes, the exact near-max measure alpha and
oscillation remain in (3); no uniformity over arbitrarily thin spikes
is asserted.

## 3. Uniform single-mode estimate

Take W_0(e^{i theta})=exp(2t cos(theta-phi)), t>=1. The phase phi is
arbitrary. For the arc |theta-phi|<=pi alpha (circular distance),
m=exp(-2t), w=exp(2t cos(pi alpha)), and
cos(pi alpha)>=1-pi^2 alpha^2/2. Equation (2) gives, for 0<alpha<=1,

    log det K >= 2Jt - pi^2 Jt alpha^2
                    - 64t tau/alpha - J log(4/alpha).             (4)

Set x=tau/J and alpha=max(x^(1/3),(1+t)^(-1/2)).
Then alpha<=1, alpha^2<=x^(2/3)+(1+t)^(-1),
x/alpha<=x^(2/3), and log(4/alpha)<=log(4 sqrt(1+t)).
The resulting bound is

    0 <= 2Jt-log det K
       <= (pi^2+64) Jt x^(2/3)
          + pi^2 Jt/(1+t) + J log(4 sqrt(1+t)).                    (5)

In particular, if x->0 and t->infinity, then log det K/(2Jt)->1,
uniformly in phase and with NO upper restriction on the growth of t
relative to 1/x. The old bounded-tilt estimate from #115 had a factor
L/m_W that can grow exponentially in t. Here the normalized loss is
O(x^(2/3)+log(1+t)/t). For small t one should use #115's bounded-tilt
estimate instead. No optimality of the exponent 2/3 for actual Taylor
columns is claimed.

The cofinal actual-gap extraction in #115 gives tau<=eps^2/J for all
but an eps fraction of the comparable moduli, for arbitrary preassigned
J and eps->0. On those moduli (5) applies to *every* phase and every
t>=1, even if the tilt is chosen only after the radius and modulus.
This does not permit selecting J after the radius.

## 4. Application to the existing finite-divisor prediction budget

On an exterior circle for F=P exp G, let H=sum h_n z^n denote the
normalized outer logarithm in #115 (the root correction is
h_n=g_n r^n-conj(sum roots alpha_i^n)/(n r^n)). The normalized outer
function and the actual F have proportional modulus on the circle.
The actual shift angular law therefore agrees with its law, since the
common scalar cancels in the normalization of the Vandermonde times
prod F angular density.

Let Q(H)=sum n|h_n|^2, D_J the shift Gram determinant of the outer
factor and A_J=Q(H)-log D_J. Use the written determinant envelope
log D_J<=Q(H) from #103/#104 and the tilt comparison of #115.
This is an explicitly retained analytic dependency, not a new
kernel-certified fact. For the analytic tilt -t phase(h_p) z^p, where
phase(h_p)=h_p/|h_p| when nonzero and any unit phase otherwise, the
cross term of Q gives

    A_J >= 2p|h_p|t - p t^2 + log det K.                           (6)

Here the weight is exp(-2t Re(phase(h_p) z^p)), covered by (5) with a
rotated arc. Combining (5)-(6) yields the explicit necessary charge

    A_J >= 2p|h_p|t - p t^2 + 2Jt
           - (pi^2+64) Jt (tau/J)^(2/3)
           - pi^2 Jt/(1+t) - J log(4 sqrt(1+t)).                   (7)

This holds for arbitrary t>=1. For good moduli with |h_p|->infinity,
taking t=|h_p| gives A_J>=p|h_p|^2+(2-o(1))J|h_p|.
More generally set t=|h_p|+J/p whenever t>=1; if t->infinity and
tau/J->0, then

    A_J >= p(|h_p|+J/p)^2 - o(Jt).                                (8)

All comparisons are on one and the same physical circle with the actual
finite-root correction. Do not add (7) over moduli: all use the same
deficit A_J. The remaining extraction is to make this pressure exceed
an independently justified recovery budget at the same (r,J), or to
obtain a globally summable contradiction. Global sparsity alone has not
yet supplied a diverging |h_p| at the good moduli.

## 5. Adversarial controls

(a) The dependence on tau/alpha in the spectral count has an exact
linear-algebra obstruction. In one good/bad pair let R select e_1 and
let T project onto sqrt(alpha)e_1+sqrt(1-alpha)e_2. The unit column
sqrt(1-alpha)e_1-sqrt(alpha)e_2 has b=0 with omitted leverage exactly
alpha. Orthogonal copies give k lost modes at tau=k alpha. This is an
abstract projection control, not a Taylor-support counterexample.

(b) Genuine zero-free concentrated model F(z)=exp(A z^p), A>0, J<p.
As in #115, with row cutoff N=J-1 the pushed joint law is product with
one-coordinate density exp(2A cos theta)/I(A), where
I(A)=integral exp(2A cos theta) dtheta/(2pi).
Here tau/J=1-1/I(A). For the oppositely aligned weight exp(-2t cos theta)
the exact log product moment divided by J is log I(|A-t|)-log I(A).
The elementary arc lower bound
I(s)>=exp(2s-1)/(pi sqrt(1+s)), and upper bound I(s)<=exp(2s),
give log I(s)=2s+O(log(1+s)). If A=2t->infinity, the normalized
log product moment/(2Jt) tends to -1, not +1. Thus no uniform
large-amplitude recovery follows merely from zero-freeness, an
arbitrarily long blank window or energy concentration without tail
control. This moving model has upper density 1/p, not zero.

(c) Concentration and a long blank window are not themselves excluded
by (5). Let F=exp(A z^q), choose J<q, and choose a Taylor cutoff
N=Kq+J-1 with K sufficiently large that the squared exponential
coefficient tail past K is arbitrarily small. Then choose p>N; all
retained rows are residue-injective. Shift columns have disjoint
residues modulo q, so their omitted trace/J is exactly
sum_{k>K} A^(2k)/(k!)^2 divided by I(A), which can be arbitrarily
small even with A very large and q->infinity. The estimate is valid
for tilts of arbitrarily larger amplitude at those moduli.
Nevertheless h_p=0 for p>N>=q and J/p<1, so this control illustrates
why large recovery alone does not supply a pressure witness. This
family again is not Fabry; each fixed q has upper density 1/q.
The fixed-function locked-window controls in #105/#108 have upper
density one and remain admissible tests wherever their actual trace
condition holds; no passage from such local windows to global upper
density zero is inferred.

## 6. Verification and disposition

The exact BigInt finite checker check.js was executed on this run
before commit (same function source written to the repository):
912 rational frames, 4,824 orthogonality checks, 912 positive
contractions, 912 spectral threshold counts, 10,944 determinant
bounds, 180 exact lost-mode controls, 12 cyclic four-root controls.
It uses exact congruence inertia, not numerical eigenvalue thresholds;
the weight ratios include 1,000,000. Replay: node
research/unbounded-cyclic-tilt-517/check.js. Dedicated pinned checkout
CI checks the exact PR head. No Lean or Lake executable in this runtime,
no new Lean declarations, no independent kernel verification of the
analytic proof, and no new transitive axiom audit. The finite checks
do not prove an infinite analytic theorem; the written proof above
provides the explicit analytic passage. No external search, submission,
contact, merge or solved-status change.

Residual flip: extract cofinal good comparable moduli with nontrivial
actual logarithmic pressure and a smaller independently controlled
prediction deficit, or derive a global summed budget. The uniform
large-amplitude tilt loss is no longer the obstruction for single-mode
tests when omitted leverage/J is small. The unrestricted problem stays
open.
