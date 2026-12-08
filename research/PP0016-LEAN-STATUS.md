# PP-0016: checked algebraic core

[Erdős #517 quantitative Postprint record](https://github.com/Svyable/postprint/tree/eae18a330e14f77623c4e6e5125db1155d0000c9/docs/papers/erdos-517-taylor-gaps) is the mathematical statement and prose proof.

This branch adds `Erdos517/GapRecurrence.lean`. The nine explicit axiom audits passed with warnings as errors on Lean 4.33.1 and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`, with only standard axioms. A dedicated CI job retests the same file at this repository's Lean 4.35.0-rc2 pin.

| Checked declaration | Scope |
| --- | --- |
| `holds_of_convolution` | Restricts the full coefficient convolution to the bounded-width recurrence. |
| `gap_le_width` | A nonzero coefficient cannot follow a gap longer than the recurrence width. |
| `isolated_lag`, `adjacent_exception`, `exceptional_index_unique` | The specific overlap of two gaps forces the lag equation, with at most one exceptional index. |
| `charge_right_pair`, `charge_left_pair`, both window bounds and `endpoint_cost` | The finite integer potential inequalities give the two telescoping bounds with bounded endpoint error. |

To reproduce at the repository pin, install the pinned Mathlib cache, then run:

    lake env lean -DwarningAsError=true Erdos517/GapRecurrence.lean

Still written only: deriving the squarefree differential identity of the actual entire function, proving the Taylor convolution from that identity, the asymptotic density conversion, sharp examples and the monomial residue classification. The pre-existing finite-lower-order factorization is independently checked, but these quantitative components are not yet assembled into an end-to-end Lean theorem. No novelty or peer-review claim.
