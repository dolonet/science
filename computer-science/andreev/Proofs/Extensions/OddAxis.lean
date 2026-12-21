import ExtraSites

namespace Andreev.OddPack

variable {F : Type} [Field F] {θ : F} {T : ℕ}

def Axis (T : ℕ) (θ : F) : Prop :=
  (T = 1 ∧ θ = 0) ∨ ∀ a b : ℤ, (a : F) + θ*b = 0 → (a : F) = 0 ∧ (b : F) = 0

theorem Axis.compare (h : Axis T θ) (a b c d : ℤ)
    (e : (a : F) + θ*b = (c : F) + θ*d) :
    (a : F) = c ∧ (T = 1 ∨ (b : F) = d) := by
  rcases h with ⟨rfl,rfl⟩|indep
  · exact ⟨by simpa using e, Or.inl rfl⟩
  have z : ((a-c : ℤ) : F) + θ*((b-d : ℤ) : F) = 0 := by
    push_cast
    linear_combination e
  have out := indep _ _ z
  simp only [Int.cast_sub, sub_eq_zero] at out
  exact ⟨out.1,Or.inr out.2⟩

#print axioms Axis.compare

end Andreev.OddPack
