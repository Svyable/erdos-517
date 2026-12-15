# Synchronized exact Taylor gaps at countably many centers

Sven Hardy Benson · AI-assisted research draft, 8 December 2026

**Status.** Written proof of a separate obstruction, not a solution or counterexample
to Erdős #517. Priority for the multicenter strengthening is unclaimed.
The polynomial jet and finite counting lemmas are formalized separately.

## Theorem

Let A be any nonempty countable subset of the complex plane (possibly dense).
Let b : ℕ → ℕ tend to infinity. There is a transcendental zero-free entire F and
common integer sequences N_j < K_j < N_{j+1}, with the following property.
At every a in A, for all sufficiently large j depending on a:

* the coefficients [w^n] F(a+w) vanish for every N_j < n ≤ K_j;
* the number of nonzero coefficients of degrees 0 through K_j is at most b(K_j),
  and their proportion tends to zero;
* the proportion of nonzero coefficients of degrees 0 through N_j tends to one.

Moreover F can be chosen arbitrarily close to any given zero-free entire F₀ on
a prescribed compact disk, while matching any finite list of its finite jets.
The number of centers at which even one coefficient vanishes is always at most
countable for a transcendental entire function. In particular, the cardinality
allowed in the theorem cannot be increased to an uncountable set.

## Proof

Write A as the union of increasing nonempty finite sets A_j. Add any centers
from the optional finite list of old jets to every A_j, with a uniform initial
order K₀ large enough to include all those jets. Write F₀ = exp G₀; a global
logarithm exists since ℂ is simply connected and F₀ is nowhere zero.
At stage j let R_j increase to infinity, contain all the stage's centers in its
interior, and contain the disk on which approximation was requested. Choose
positive summable tolerances ε_j; their sum can be as small as desired.

We use the elementary interpolation fact that if f is holomorphic on a
neighborhood of a closed disk and W = ∏ (z−a)^m for finitely many distinct
interior points a, then f is approximable there by polynomials with exactly
its jets through order m−1 at all those points. Indeed, take the Hermite
interpolant H of the jets; (f−H)/W extends holomorphically over the points.
Its Taylor polynomials about the disk center converge uniformly on the
closed disk, and multiplication by W and addition of H gives the result.

Given entire G_{j−1}, set W = ∏_{a ∈ A_j} (z−a)^(K_{j−1}+1), of degree D.
Use this fact on the disk of radius 2R_j to obtain a polynomial B₀ whose
difference from exp G_{j−1} vanishes to order K_{j−1}+1 at all a ∈ A_j.
Take the approximation close enough that
|B₀ exp(−G_{j−1})−1| is uniformly smaller than a positive δ < 1/4.
Choose N = N_j at least deg B₀, D, and (j+2)(D+1).

Now perturb B₀ inside the finite-dimensional affine space
B₀ + W · {polynomials of degree ≤ N−D}. For any a ∈ A_j and D ≤ n ≤ N,
the condition [w^n] B(a+w) = 0 defines a proper affine hyperplane:
the direction W(z−a)^(n−D) has degree n and is monic, hence its n-th
Taylor coefficient is exactly 1. A finite union of proper complex affine
hyperplanes has empty interior. Therefore choose B arbitrarily close to B₀,
avoiding all these hyperplanes and still satisfying
|B exp(−G_{j−1})−1| < 2δ on the disk. The perturbation preserves all the old
jets. In particular B has degree exactly N, and every coefficient in
degrees D through N is nonzero at every stage center.

On the disk, set h = G_{j−1} + log(B exp(−G_{j−1})), using the analytic
branch determined by the usual log(1+u) at u=0. Then exp h = B, h has the same
old jets as G_{j−1}, and |h−G_{j−1}| ≤ 4δ. Choose δ small enough that this is
less than ε_j/2. Choose K = K_j so large that K ≥ (j+2)(N+1) and b(K) ≥ N+1.
There is no upper constraint on K. Apply the interpolation fact to h on
the smaller disk of radius R_j with divisor ∏_{a ∈ A_j}(z−a)^(K+1).
It gives a polynomial G_j with |G_j−h| < ε_j/2 there and matching h through
order K at all stage centers. Thus exp G_j matches the polynomial B
through order K at those centers, giving both the full block and the exact
blank block. Old jets are unchanged, and ||G_j−G_{j−1}|| ≤ ε_j on that disk.

The G_j converge locally uniformly to entire G. Derivatives converge locally
uniformly by Cauchy's formula. The preserved jets therefore hold for
F = exp G, which has no zeros. F has nonzero Taylor coefficients of unbounded
degrees (at the first center), so is transcendental. At every a in A,
eventually the support count at K_j is at most N_j+1, and the number of
holes at N_j is at most D_j. The choices of endpoints give, respectively,
proportion ≤ 1/(j+2) and ≥ 1−1/(j+2). The approximation and finite-jet
assertions follow from the summed tolerances and preservation of the initial
jets. Finally, for any transcendental entire function, each derivative of
fixed order is nonzero as a function, and its zeros are discrete, hence
countable. The union over all derivative orders is countable. ∎

## What this rules out

No countable list of Taylor centers, even a dense list, guarantees positive
lower support density at one of the chosen centers for every zero-free entire
function. Impossibly sparse-looking snapshots can occur simultaneously at
all the first j centers, with the count at the common cutoff growing no
faster than a preassigned divergent function. The support still has upper
density one at every chosen center. Erdős #517 asks for limiting density
zero at a center: this example does not meet that hypothesis. It also does
not rule out center choices made after seeing the function.

## Prior art and verification boundary

Cinna Davis's [single-center obstruction and proof](https://itsdavis.com/solved-conjectures/docs/fejer-polya-density-obstruction/)
already uses exact dense and blank blocks to attain lower/upper densities
0 and 1. Credit that antecedent, not this note, for the one-center result.
The change here is common blocks on any preassigned countable set using
Hermite approximation on increasing finite center sets; it also gives an
arbitrary divergent cap at the sparse endpoints and finite-jet approximation.
Related [Ostrowski-gap work](https://afst.centre-mersenne.org/articles/10.5802/afst.1312/)
treats small-coefficient gaps and overconvergence. A targeted search did not
turn up this exact zero-free, exact-zero, synchronized statement; it does not
establish priority.

[Erdős #517 formal statement](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/517.lean).
The polynomial jet preservation and both finite support counts are checked in
`Erdos517/SynchronizedGaps.lean`. Hermite approximation, locally uniform
limits, and the entire-function theorem are proved above in prose, not yet
checked in Lean or by an independent referee.
