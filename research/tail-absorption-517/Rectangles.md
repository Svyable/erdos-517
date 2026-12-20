# Rectangle-free tails and forced coefficient interactions

**Scope.** The unrestricted Erdős 517 problem remains open. The rectangle-free case closes by reduction to the repository's Biernacki theorem. This is a corollary of the Fejér case with an elementary counting proof. No priority claim.

## Exact statement

For a strictly increasing sequence of natural exponents n, nonzero complex a and a series summing to f on all of ℂ, assume there is L such that no L ≤ i < j < r < s satisfy n_i + n_s = n_j + n_r. Then every fiber of f is infinite. The assumption allows three-term progressions, any finite exceptional prefix and n_0=0. No growth assumption or separate Fabry hypothesis is needed.

## Counting from both sides

For k≥0 take m=floor((k+2)/2), and count all pairs of indices in the product of the half-open intervals [L,L+m) and [2L+m,2L+2m). Group them by d=n_j−n_i. The separation prevents shared endpoints across the two intervals. At a fixed difference the upper index increases strictly with the lower index. Two distinct pairs therefore give exactly the forbidden four indices.

More generally, bound each group by M(k). There are at most n_{k+2L+2} possible differences, hence

    k² ≤ 4m² ≤ 4 M(k) n_{k+2L+2}.

Summability of M(k)/k² for k≥1 implies Fejér gaps (in Lean the term at zero is zero). In particular a constant bound suffices, including M=1 for rectangle-free tails. The analytic step invokes Erdos517.infinite_preimage_of_fejer_gaps directly.

## The contrapositive with actual coefficients

For each pair define the two positive ratios

    r = |a_j| / |a_i|,    t = ((n_j+1)/(n_i+1)) r.

They are the modulus ratios for the series and for f+zf′. With d fixed, t/r=1+d/(n_i+1) recovers n_i, and thus the pair. Therefore a difference group has at most (# distinct r)(# distinct t) elements. The same counts persist at every positive radius since each ratio in a group scales by the same factor.

A finite fiber would force, for every L and every nonnegative integer allowance m(k) with Σ m(k)²/k² finite, some k and d>L with more than m(k)² pairs and more than m(k) distinct ratios in at least one of the two lists. For constant m, choose one representative per distinct ratio. Every two representatives then give a rectangle with a nonzero determinant in the same list, since equal cross-products imply equal modulus ratios. This last interpretation is written mathematics. The cardinality statements and injection are in Lean.

## Boundary of the argument

These interactions are compulsory but compatible with the coefficient identity for f+zf′. Indeed the counting proof works for every choice of nonzero coefficients on a nonsummable support. For instance take n_k=ceil(k log(k+2)) for k≥1 and n_0=0, and a_k=1/n_k!. The support is Fabry with divergent reciprocal sum and the series is entire. Both ratios at fixed positive d decrease strictly as the base exponent increases. Consequently neither bounded ratio counts nor simultaneous rank one follow from Fabry sparsity. To contradict a finite fiber still requires a restriction specific to the actual finite-zero representation f−w=P exp G.

## Verification

The seven audited declarations in Erdos517/Rectangles.lean are in namespace Erdos517.Rectangles. Run lake build Erdos517.Biernacki, then lake env lean -DwarningAsError=true Erdos517/Rectangles.lean with the repository toolchain and dependencies.
