import Grid.NumericSign

/-! The syntactic hypotheses of Theorem 16 may also be read on
the lengths of the two lists as supplied, before normalization. -/
namespace Grid.Physical
open Finset Succinct SuccinctCost Scan
open ScanDigits (SignedRow signedSum)
variable {d B : ℕ} {n : Fin d → ℤ}
variable {X : Finset (Point (Fin d))} {l : List (Raw (Fin d) B)}
variable {D : Tape X l} {k i j : ℕ}
variable {E : Tape (screen n) l}

theorem listed_upper (hn : ∀ i, 1 ≤ n i) (F : Book E) :
    (∀ p q, (∀ t ∈ l, t.pos.length ≤ p ∧ t.neg.length ≤ q) →
        AllFive F (signedMethod p q)) ∧
    ((∀ t ∈ l, t.pos.length + t.neg.length ≤ 2) → AllFive F (.inr .two)) ∧
    AllFive F (.inr .general) ∧
    Checks F .plain figureProgram (IsFigure (screen n) (models (screen n) (input l))) := by
  refine ⟨?_,?_,(width_upper hn F).2⟩
  · intro p q hp
    apply signed_upper hn F
    intro t ht
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp (mem_filter.mp ht).1)
    exact ⟨u.pos.toFinset_card_le.trans (hp u hu).1,u.neg.toFinset_card_le.trans (hp u hu).2⟩
  · intro hw
    apply (width_upper hn F).1
    intro t ht
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp (mem_filter.mp ht).1)
    exact (Nat.add_le_add u.pos.toFinset_card_le u.neg.toFinset_card_le).trans (hw u hu)

theorem deterministic (F : Book D) (p : Program) (b : Engine)
    (h : b = .plain ∨ ∃ a, b = .horn a) (u v : Choices X l b) :
    program F p b u = program F p b v := by
  have he : u = v := by
    funext r f
    rcases h with rfl|⟨a,rfl⟩
    all_goals exact Subsingleton.elim (α:=Unit) _ _
  rw [he]

end Grid.Physical
