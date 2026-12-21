import OddRules

namespace Andreev.OddPack

open Andreev.Bit

variable {F : Type} [Field F] {s d p : ℕ} [CharP F p] [DecidableEq F]

theorem Layout.assignment_iff (g : Layout F p s d) (big : 2*s < 2^d) (w : Panel d)
    (x : Fin s → Bool) (z : Records d) :
    g.accepts big w (assignment x z) ↔ PassRecords big w (x,z) := by
  constructor
  · intro h a
    have localCheck := h (.inr a)
    rw [g.reads_assignment big x z a] at localCheck
    rcases localCheck with ⟨r,b₀,b₁,i,hr,hb,rule⟩
    have recordEq := code_inj (F := F) g.digits hr
    obtain ⟨child₀Eq,child₁Eq,inputEq⟩ := bundle_inj (F := F) g.digits hb
    subst r
    subst b₀
    subst b₁
    subst i
    simpa only [makeView_signal, observed] using rule
  · intro h j
    cases j with
    | inl i =>
      rw [g.reads_input]
      exact ⟨⟨x i, rfl⟩, rfl⟩
    | inr a =>
      rw [g.reads_assignment big x z a]
      refine ⟨z a, z (a.next false), z (a.next true), privateInput x a, rfl, rfl, ?_⟩
      simpa only [makeView_signal, observed] using h a

#print axioms Layout.assignment_iff

end Andreev.OddPack
