import Lean

namespace Erdos517.GeometricRepair

/-- The number of empty blocks. -/
def emptyCount : List Bool → Nat
  | [] => 0
  | b :: bs => (if b then 1 else 0) + emptyCount bs

/-- A block at index j costs 4^j when empty. -/
def emptyCost : List Bool → Nat
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 4 * emptyCost bs

/-- Among e empty blocks, the smallest possible geometric bill is
attained by the first e indices. -/
theorem geometric_floor (bs : List Bool) :
    4 ^ emptyCount bs ≤ 1 + 3 * emptyCost bs := by
  induction bs with
  | nil => decide
  | cons b bs ih =>
    cases b with
    | false =>
      simp only [emptyCount, emptyCost, Bool.false_eq_true, if_false, Nat.zero_add]
      omega
    | true =>
      simp only [emptyCount, emptyCost, if_true]
      rw [Nat.add_comm 1 (emptyCount bs), Nat.pow_succ]
      omega

/-- Zero empty blocks pay nothing. -/
theorem boundary : emptyCost [false, false, false] = 0 := by decide

/-- The first two empty blocks attain the lower bound exactly. -/
theorem sharp : 4 ^ emptyCount [true, true, false] =
    1 + 3 * emptyCost [true, true, false] := by decide

/-- A displaced empty block has a strictly greater cost. -/
theorem displaced : emptyCost [true, false, true] >
    emptyCost [true, true, false] := by decide

#print axioms geometric_floor
#print axioms boundary
#print axioms sharp
#print axioms displaced

end Erdos517.GeometricRepair
