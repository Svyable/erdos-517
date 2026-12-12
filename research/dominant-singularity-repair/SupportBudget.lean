import Lean

namespace Erdos517.DominantSingularity

def total : List (Bool × Nat) → Nat
  | [] => 0
  | x :: xs => x.2 + total xs

def paidCount : List (Bool × Nat) → Nat
  | [] => 0
  | x :: xs => (if x.1 then 1 else 0) + paidCount xs

def unpaid : List (Bool × Nat) → Nat
  | [] => 0
  | x :: xs => (if x.1 then 0 else x.2) + unpaid xs

/-- Finite support charge: the marked rows have bounded energy,
while every unmarked row is charged its actual energy. -/
theorem energy_partition (xs : List (Bool × Nat)) (cap : Nat)
    (h : ∀ x ∈ xs, x.1 = true → x.2 ≤ cap) :
    total xs ≤ paidCount xs * cap + unpaid xs := by
  induction xs with
  | nil => simp [total, paidCount, unpaid]
  | cons x xs ih =>
    have ht : ∀ y ∈ xs, y.1 = true → y.2 ≤ cap :=
      fun y hy => h y (List.mem_cons_of_mem x hy)
    have hb := ih ht
    by_cases hx : x.1 = true
    · have hc := h x (by simp) hx
      simp [total, paidCount, unpaid, hx, Nat.add_mul]
      omega
    · have hf : x.1 = false := by
        cases he : x.1 <;> simp_all
      simp [total, paidCount, unpaid, hf]
      omega

/-- The split budget transports any independently established lower energy. -/
theorem support_budget (xs : List (Bool × Nat)) (cap demand extra : Nat)
    (h : ∀ x ∈ xs, x.1 = true → x.2 ≤ cap)
    (hd : demand ≤ total xs + extra) :
    demand ≤ paidCount xs * cap + unpaid xs + extra := by
  have hb := energy_partition xs cap h
  omega

theorem sharp_split : total [(true, 5), (false, 9), (true, 5)] =
    paidCount [(true, 5), (false, 9), (true, 5)] * 5 +
    unpaid [(true, 5), (false, 9), (true, 5)] := by decide

#print axioms energy_partition
#print axioms support_budget
#print axioms sharp_split

end Erdos517.DominantSingularity
