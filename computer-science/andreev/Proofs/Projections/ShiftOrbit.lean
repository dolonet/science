import TourCard

namespace Andreev.Direct

abbrev Bits (d : ℕ) := Fin d → Bool

def Shift {d : ℕ} (u v : Bits d) : Prop :=
  ∀ i j : Fin d, j.val = i.val + 1 → v j = u i

def Visits {V : Type} (f : Equiv.Perm V) (a x : V) : Prop :=
  ∃ n : ℕ, (f : V → V)^[n] a = x

theorem visits_self {V : Type} (f : Equiv.Perm V) (a : V) : Visits f a a := ⟨0,rfl⟩

theorem visits_next {V : Type} {f : Equiv.Perm V} {a x : V} (h : Visits f a x) :
    Visits f a (f x) := by
  obtain ⟨n,rfl⟩ := h
  exact ⟨n+1,Function.iterate_succ_apply' _ _ _⟩

#print axioms visits_self
#print axioms visits_next

end Andreev.Direct
