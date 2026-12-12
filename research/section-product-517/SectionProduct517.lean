/- 517 section-bound finite core.
   If J sections each contribute a factor ≤ ρ (Nat model), the total
   factor is ≤ ρ^J. The bound is sharp and J-dependent: no J-free
   uniform bound exists (falsifier ρ=2, J arbitrary), which is exactly
   why the per-owner section bound in the liminf=1 programme must
   control the number/growth of sections, not just each section.
   Main unrestricted 517 untouched; no Palomar action. -/
namespace Section517

theorem prod_le_pow (ρ : Nat) : ∀ (l : List Nat), (∀ a ∈ l, a ≤ ρ) →
    l.prod ≤ ρ ^ l.length
  | [], _ => by simp
  | a :: l, h => by
      have ha : a ≤ ρ := h a (by simp)
      have hl : l.prod ≤ ρ ^ l.length :=
        prod_le_pow ρ l (fun b hb => h b (by simp [hb]))
      calc (a :: l).prod = a * l.prod := rfl
        _ ≤ ρ * ρ ^ l.length := Nat.mul_le_mul ha hl
        _ = ρ ^ (l.length + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
        _ = ρ ^ (a :: l).length := rfl

/-- Falsifier: no section-count-free bound even with each factor = 2. -/
theorem no_uniform_bound : ∀ B : Nat, ∃ J : Nat, B < 2 ^ J := by
  intro B
  refine ⟨B, ?_⟩
  induction B with
  | zero => simp
  | succ n ih =>
      have h : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
      omega

/-- Boundary: ρ=1 sections are free at any count. -/
theorem one_sections_free (l : List Nat) (h : ∀ a ∈ l, a ≤ 1) : l.prod ≤ 1 := by
  have := prod_le_pow 1 l h
  simpa using this

end Section517
#print axioms Section517.prod_le_pow
#print axioms Section517.no_uniform_bound
