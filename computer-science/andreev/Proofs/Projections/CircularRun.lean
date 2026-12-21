import ShiftOrbit

namespace Andreev.Direct

def InRun (n a b i : ℕ) : Prop :=
  (a ≤ i ∧ i < b) ∨ (a ≤ i+n ∧ i+n < b)

def Circular (n : ℕ) (P : ℕ → Prop) : Prop :=
  ∃ a b : ℕ, a < n ∧ a ≤ b ∧ b ≤ a+n ∧ ∀ i, i < n → (P i ↔ InRun n a b i)

theorem circular_false {n : ℕ} (hn : 0 < n) (P : ℕ → Prop) (h : ∀ i, i < n → ¬ P i) :
    Circular n P := by
  refine ⟨0,0,hn,le_rfl,by omega,fun i hi => ?_⟩
  simp [InRun,h i hi]

theorem circular_true {n : ℕ} (hn : 0 < n) (P : ℕ → Prop) (h : ∀ i, i < n → P i) :
    Circular n P := by
  refine ⟨0,n,hn,by omega,by omega,fun i hi => ?_⟩
  simp [InRun,h i hi,hi]

#print axioms circular_false
#print axioms circular_true

end Andreev.Direct
