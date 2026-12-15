/-!
Finite natural-number core for the uniform radial Fourier envelope.
The continuum and complex analysis are written in README.md, not formalized here.
-/
namespace RadialUniform517

theorem distant_pair_quarters {N i j : Nat} (hj : j ≤ N)
    (hgap : N < 2 * (j - i)) :
    (4*i ≤ N ∧ 2*N < 4*j ∧ 4*j ≤ 3*N) ∨
    (4*i ≤ N ∧ 3*N < 4*j) ∨
    (N < 4*i ∧ 4*i ≤ 2*N ∧ 3*N < 4*j) := by
  by_cases hi : 4*i ≤ N
  · by_cases hh : 4*j ≤ 3*N
    · exact Or.inl ⟨hi, by omega, hh⟩
    · exact Or.inr (Or.inl ⟨hi, by omega⟩)
  · exact Or.inr (Or.inr ⟨by omega, by omega, by omega⟩)

/-- All exponents in a quarter-pair admit the same group crossover. -/
theorem envelope_02 {N i j a b : Nat}
    (hi : 4*i ≤ N) (hjlo : 2*N < 4*j) (hjhi : 4*j ≤ 3*N)
    (ha : 4*a ≤ N) (hb : 2*N < 4*b) :
    2*a ≤ i+j ∧ i+j ≤ 2*b := by omega

theorem envelope_03 {N i j a b : Nat}
    (hi : 4*i ≤ N) (hjlo : 3*N < 4*j) (hjhi : j ≤ N)
    (ha : 4*a ≤ N) (hb : 3*N < 4*b) :
    2*a ≤ i+j ∧ i+j ≤ 2*b := by omega

theorem envelope_13 {N i j a b : Nat}
    (hilo : N < 4*i) (hihi : 4*i ≤ 2*N)
    (hjlo : 3*N < 4*j) (hjhi : j ≤ N)
    (ha : 4*a ≤ 2*N) (hb : 3*N < 4*b) :
    2*a ≤ i+j ∧ i+j ≤ 2*b := by omega

/-- A long-gap residue collision cannot share an intermediate endpoint. -/
theorem no_double_gap {N q i j k : Nat}
    (hq : N < 2*q) (hk : k ≤ N) (hij : j = i+q)
    (hjk : k = j+q) : False := by omega

/-- Counting the three possible group pairs costs at most twice the support. -/
theorem group_budget (k0 k1 k2 k3 : Nat) :
    (k0+k2)+(k0+k3)+(k1+k3) ≤ 2*(k0+k1+k2+k3) := by omega

example : 2*(5-1) > (7 : Nat) := by decide
example : 2*(5-1) ≤ (8 : Nat) := by decide
example : 2*(8-0) > (8 : Nat) := by decide

end RadialUniform517

#print axioms RadialUniform517.distant_pair_quarters
#print axioms RadialUniform517.envelope_02
#print axioms RadialUniform517.envelope_03
#print axioms RadialUniform517.envelope_13
#print axioms RadialUniform517.no_double_gap
#print axioms RadialUniform517.group_budget
