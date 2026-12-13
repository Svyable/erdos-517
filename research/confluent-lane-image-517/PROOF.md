# Erdős #517: confluent value+derivative lane image — repair rank replaces one-slot-per-root

**Label: unconditional exact finite reduction + falsifier. Not a resolution
of unrestricted Erdős #517** (Fejér/finite-order variant proved on main;
main statement open). No Palomar/upstream/external action.

Builds on live PRs without duplicating them: #78 (interval Hall cuts for
single-use repair transport), #79 (value-only residue-lane obstruction:
two even monomials, two slots, no opposite values at `±1`; explicitly
"only treats values, not confluent jet ranks"), #80 (multi-packet
confluent rank formula in writing; its Lean candidates are the cubic
relation, dual transport, unit-phase chord, and incidence charge — not
the confluent image). This increment Lean-certifies the exact confluent
(value **and** derivative) image for the two-even-powers control and the
derivative equivariance behind it.

## Setup

Repair model: coefficient vector `c` supported on exponents `J` (the
repair indices), value response `V(z) = ∑_{j∈J} c_j z^j`, derivative
response `D(z) = ∑ c_j · j · z^{j-1}`. A root packet at `±1` with
multiplicity (confluent jets) imposes four requests
`(V(1), V(-1), D(1), D(-1))`. One-slot-per-root Hall counting (#78)
assigns distinct repair indices to requests; #79 showed two even
exponents `{2,4}` fill two slots yet cannot meet value requests
`(1,-1)`. The question is the exact rank/image when derivative requests
are added — does the derivative restore independence?

## Theorems (Lean, field `K`, `CharZero K`)

1. **Derivative equivariance** (`deriv_equivariant`): if every `j ∈ J`
   lies in one residue lane `j ≡ a (mod q)` and `ζ^q = 1`, then
   `ζ · D(ζz) = ζ^a · D(z)`. The derivative response rotates by the same
   lane scalar as the value response; the factor `ζ` absorbs the
   exponent shift `j ↦ j-1`. A single lane supplies no independent
   derivative requests at rotated roots.
2. **Exact two-even image** (`two_even_image_exact`): for distinct even
   `a < b`, targets `(v, v', d, d')` are realizable on `{a,b}` iff
   `v' = v` and `d' = -d`. Repair rank exactly **2** — not 4
   (slot-per-root-per-jet) and not 1 (value-only diagonal of #79: the
   derivative adds one genuine dimension).
3. **Singleton lock** (`one_even_image_exact`): one even exponent `a`
   realizes exactly `(v, v, a·v, -a·v)`. Value and derivative requests
   in a singleton lane satisfy `d = a·v` (Euler homogeneity
   `z·D = n·V`, `euler_singleton`); assigning them separate slots
   overcounts by one. This strengthens the singleton-lane obstruction
   of #80 §4b from values to confluent jets.
4. **Exact repair coefficients** (`two_exponent_coefficients_unique`):
   coefficients achieving `(v,d)` at `1` are unique:
   `c_a = (b·v - d)/(b-a)`, `c_b = (d - a·v)/(b-a)`. Repair-cost
   denominator is exactly the exponent gap — Fabry gaps make confluent
   repair *cheap* in coefficient size once the lane image constraint
   `v' = v, d' = -d` is met, and impossible at any cost when it is not.
5. **Falsifier** (`two_slots_confluent_rank_two`): `{2,4}` admits an
   injective two-request assignment and realizes `(0,0,1,-1)`, but
   neither `(1,-1,0,0)` (value-opposite, #79) nor `(0,0,1,1)`
   (derivative-equal, new) is realizable. The two-even-powers control
   kills Hall-alone counting for confluent requests too.

Written corollary (checker-verified, not a Lean endpoint): for a general
exponent set at `±1`, confluent rank
`= min(2, #distinct even) + min(2, #distinct odd)`, since even/odd lanes
contribute independent 2-dimensional images `(v,v,d,-d)` and
`(v,-v,d,d)`. Exact rational Gaussian elimination confirms this on all
638 subsets of `{0,…,9}` of size `≤5`, including rank `2` for
`{0,2,4,6}` (four even exponents, four slots, rank two).

## Verification

| Check | Result |
|---|---|
| Lean `v4.35.0-rc2` (repo pin), `-DwarningAsError=true` | exit 0 (see PR for exact head) |
| `#print axioms` (6 named theorems) | only `propext`, `Classical.choice`, `Quot.sound` |
| `sorry`/`admit`/`native_decide`/custom axioms | none |
| Independent checker, normal + `python3 -O` | exit 0 both; 638 rank subsets, 300 exact two-even image trials, 20 singleton locks, negative controls `{2,4}` rank 2, `{2}` rank 1, `{0,2,4,6}` rank 2 |
| Exact-head CI | dedicated workflow `confluent-lane-image-517.yml` (status in PR) |

## Exact residual and next attack

**Residual:** the finite repair rank is now exact for the confluent
two-root packet, but unrestricted #517 still needs the analytic step:
extract, from one fixed globally Fabry-sparse entire `F = P·e^G`, an
actual root packet (or partial packet / non-cyclic dual, per #80 §4b)
whose confluent target violates the lane-image constraints above, with a
positive target minor under global upper sparsity. Rank alone does not
supply the target; #80's determinant budget (4) is the written bridge.

**Next attack (decisive):** partial-packet confluent dual: for a packet
with `q - |H|` missing nodes (#80 eq. (10)), prove the surviving
confluent requests still force a lane-image violation unless the repair
support has a second exponent in the constant lane with gap-controlled
coefficient cost (Theorem 4 denominator), then charge that second
exponent against Fabry sparsity across moduli (#80 eq. (5)). Falsifier
branch: an entire zero-free control with singleton constant lane and
confluent targets satisfying `d = a·v` at every packet — the lock of
Theorem 3 is then saturated and the route dies.
