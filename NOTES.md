# Erdős 517: what this repository proves and what stays open

**Proved (no sorry, axioms propext, Classical.choice, Quot.sound):**
`Erdos517.erdos_517.variants.finite_order`. A lacunary entire series `f(z) = Σ aₖ z^{nₖ}` with every
`aₖ ≠ 0`, Fabry gaps (`nₖ/k → ∞`) and finite order takes every value infinitely often. This is
Pólya's 1929 theorem; no novelty is claimed for the mathematics. As far as we found (Formal
Conjectures, Alexeev's lean-proofs, LtS, Palomar search on Dec 8 2026), it had not been formalised.

The working lemma `Erdos517.Polya.infinite_preimage` is stronger: it needs only strictly increasing
exponents with unbounded differences `n_{k+1} − n_k`, not Fabry gaps.

**Consequence:** any counterexample to Erdős 517 must have infinite order.

**Open:** Erdős 517 itself (no order hypothesis), as marked on https://www.erdosproblems.com/517 and
in Formal Conjectures. Also not done here: the Fejér-gap variant (`Σ 1/nₖ < ∞`), which Formal
Conjectures states as solved but leaves as sorry.

**Not checked by us:** Pólya's paper itself (we cite it through later literature); the publication branch queues a fresh Comparator replay. A configured job is not a passing receipt.

## Files
- `Challenge.lean`: the statement with sorry, and `HasFabryGaps` copied verbatim from Formal Conjectures.
- `Solution.lean` → `Erdos517/*.lean`: the proof (Recurrence, Coeff, Order, Factor, Identity, Main).
- `fc-snippet/517-finite-order.md`: the theorem in Formal Conjectures style, to add to
  `FormalConjectures/ErdosProblems/517.lean` once a Palomar entry or proof link exists.
- `formalization.yaml`: Palomar metadata (validates against schema v0.4).

## Finite-lower-order follow-up

The separate finite-lower-order branch proves the exact theorem proposed in
Formal Conjectures PR #9698. The proof uses
maximum modulus, Borel–Carathéodory, Cauchy estimates and the existing
coefficient recurrence. This is a formalization of the known Sons case,
not a solution of unrestricted #517. The new proof was written with OpenAI
assistant help; the original finite-order proof was written with Claude Code.
