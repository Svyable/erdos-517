# Fixed-degree reversal: connecting the sharp derivative and root-escape proofs

## Pinned scope

The exact unrestricted Erdős #517 target is the statement in Challenge.lean (blob a8f5f31c4ca8ac8cf3e0569374ecec127e31af83) with the finite-order hypothesis removed: for every strictly increasing Fabry exponent sequence, nonzero coefficients and entire series, every complex value has infinite fiber. Canonical Svyable/formal-conjectures main AGENTS.md blob 6f3b9eab03dd442afa5014603b950a9f7841450e read. No external research or contact.

This branch is based on M4 #23 head 9d9fa54d197a4ef9d70ba9d6336468594b023f76, already containing M1 #22 head c44f3cb559a80edc62bbb73606a3cd4d7854daeb. It reuses M3b #24 head 784f2e283c40ff06d2c94a2fc04ccdd6889739de, copying Erdos517/MahlerDerivativeSharp.lean verbatim (blob 25f220e7e3ce00dabbc07c5cfffbc4fc98d8b0d3) to compose the two branches without editing either contributor's branch. Existing CI runs 48586617739, 48594916041, 48596983113 passed their configured jobs; the new combined check explicitly replays the new declarations and the sharp derivative proof. No claim that a previous general CI run separately audited every named declaration.

## Backward skeleton

Full theorem remains open. The Biernacki/Fejer lane requires entire-function assembly via polynomial Rouché, uniform approximation and a root-escape bound. The polynomial bound in RootEscape.lean explicitly depends on hcontr, the Mahler contraction for elimStep. M3b proves the sharp derivative inequality, so the highest-value missing interface is its algebraic connection to hcontr. This PR implements that composition, not a new proof of M3b, nor the entire-function assembly already assigned to M5.

## Definition and exact identity

For any polynomial P and n >= deg P, set
    R_n(P) = X^(n-deg P) * P.reverse.
This is fixed-degree reversal, not reversal at the possibly smaller actual degree after cancellation. Its coefficient at j<=n is P.coeff(n-j), and zero above n. Its Mahler measure equals M(P), by the existing reversal and monomial invariance, including the zero polynomial. The degree is at most n.

For n=deg Q>0 let E_n Q=Q-X Q'/n. By coefficient comparison,
    R_n(E_n Q) = (1/n) X (R_n(Q))'.
Indeed coefficient j is (j/n) Q.coeff(n-j) on both sides. The constant coefficient vanishes and all j>n vanish. This formulation remains correct when Q has zero constant coefficient, when E_n Q loses more than one degree, and when E_n Q is zero. The n=0 case is E_0 Q=Q in the existing Lean definition (inv 0=0).

By sharp derivative inequality and degree bound,
    M(E_n Q) = M(R_n(E_n Q))
             = (1/n) M((R_n Q)')
             <= (deg R_n Q / n) M(R_n Q)
             <= M(Q).
This discharges hcontr exactly, with no new analytic premise. Two wrapper theorems state M1's tagged coefficient bound and M4's polynomial root-escape bound without hcontr. Neither removes the intrinsic hypotheses on P, its roots, or the reciprocal support sum.

## Verification and residual target

Local exact rational regression: all 2184 nonzero-leading polynomials of degrees 1..6 with coefficients -1,0,1 passed the reflection identity, including 728 zero constant cases and 12 monomials; degree-zero test passed. Reproduce with python3 research/padded-reversal-check.py. An initial script used Python's floating division when the derivative coefficient was an integer and failed on thirds; repaired by converting every derivative coefficient to Fraction before division, then reran successfully.

Local Lean/lake and local Mathlib sources unavailable. The eight new Lean declarations are candidates until the dedicated build and transitive axiom audit pass. The combined dependency closure must be verified on the exact new head. Next: coordinate the M5 entire-function assembly, then attack the remaining unrestricted gap (Fejer summability cannot be inferred from Fabry density zero). Do not represent this polynomial result or a Fejer result as the exact unconditional #517.
