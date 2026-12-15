# Erdős #517 — finite-fiber gap + Taylor-section bound (REDUCTION)

Status: internal research, **REDUCTION / conditional finite core**. Does
NOT prove Erdős #517 (unrestricted Fabry gaps), does NOT prove the
finite-lower-order factorization `g = P exp Q` or the identity
`D(z) z g'(z) = B(z) g(z)`, and claims no priority. No
Palomar/upstream/external submission.

## What is proved in Lean (`FiniteFiberSection.lean`, zero sorry)

The "Lean next step" of `research/DISTINCT-FIBER-GAP-BOUND.md`: package
the coefficient recurrence for independent `D, B` with a common degree
bound.

- `exists_nonzero_in_window`: `D₀ ≠ 0`, `m < n`, `c n ≠ 0`, and
  `D₀ (n-m) c n = Σ_{j=1}^K e j n · c (n-j)` force a nonzero
  coefficient in the preceding `K` places.
- `support_gap_le` / `finite_fiber_gap`: consecutive support points
  above `m` differ by `≤ K`; with `K = d + s` this is the finite-fiber
  bound `a_{i+1} - a_i ≤ d + s`, conditional on the recurrence input
  (from `deg B = d + s` in the written proof).
- `support_le_linear`, `section_count`, `section_density_finite`:
  iterating, `a i ≤ a 0 + iK`; the Taylor section `[0,N]` contains
  support indices up to `⌊(N-a 0)/K⌋`, i.e. at least
  `⌊(N-a 0)/K⌋ + 1` points — finite form of lower density `≥ 1/(d+s)`,
  no limit taken.

## Residual exact missing pieces

- Factorization `g = P exp Q` with `deg Q = d`, `P` having `s` distinct
  nonzero roots, and derivation of the recurrence from
  `D z g' = B g` with `D(0) ≠ 0`, `deg B = d + s`: written proof in
  `DISTINCT-FIBER-GAP-BOUND.md`, not kernel-checked here.
- Spectral blank-window strengthening (at most `m` blank `d`-windows,
  `SPECTRAL-BLANK-WINDOWS.md`): not proved here; this is the elementary
  `d+s` gap and its section consequence.
- Unrestricted Fabry-gap #517: open, unchanged.

Bridge intersections: math.CV (finite lower order, value distribution)
× math.CA (Taylor sections, support density) × 68V15 (Lean finite
core). Clone inherits the proof plan only; status does not transfer
to the unrestricted problem.
