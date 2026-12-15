# Why repair counts need residue ranks

This finite bridge tests an input to the interval assignment theorem in #78.
It does not replace that theorem and does not claim the analytic Fabry step.

Let ζ^q=1. For any exponent j, ζ^j=ζ^(j mod q). Thus if every allowed exponent
lies in one residue lane a, rotating z to ζz multiplies its entire coefficient
response by one scalar ζ^a, independent of the coefficient choices. Two
even exponents 2,4 have an injective assignment to two requests, but no integer
coefficients on them produce the target values 1 at 1 and -1 at -1.
All three statements and the two-slot obstruction are checked in Lean.

## Entire negative control (written)

For any q≥2, put t=z^q and F(z)=exp(-t+t²/2+t³/2). Its degree-q Taylor section
is 1-z^q, and its only repair in (q,2q] is +z^(2q). At every root of 1-z^q the
exponential and its repaired section each equal 1. Inferring one independent
request per physical root is therefore invalid, even with exact repair at
every root. The example is not Fabry. If h_n are coefficients of exp(-t+t²/2+t³/2),
differentiation gives n h_n=−h_(n−1)+h_(n−2)+(3/2)h_(n−3). Three successive
zeros force an eventually zero series, impossible by its exponential growth on
the positive axis. The support of F has lower density at least 1/(3q).

## Missing composition

For a symmetric root packet z^q=s≠0 and multiplicity m, the written rank formula
is Σ_a min(m, |J∩(a+qℕ)|). Split the quotient modulo (z^q−s)^m by residues.
In lane a, the columns for a+qk are the truncated binomial expansion of t^k
at s. The first r=min(m, lane size) rows give a Vandermonde minor, after nonzero
scalings and a triangular change from falling factorials to powers.
This rank formula, the extension to nonsymmetric packets, and global extraction
from actual Fabry sparsity are not Lean-endpoints in this increment.
