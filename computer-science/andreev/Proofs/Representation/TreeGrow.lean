import FirstCrossing

namespace Andreev.Bit

open Andreev.Network Andreev.Routing

variable {A X : Type}

/-- Every edge has a cut separating its endpoints and no other edge crosses it. -/
def CutTree (s t : A → X) (F : Finset A) : Prop :=
  Linked s t F ∧ ∀ e ∈ F, ∃ P : X → Prop,
    ¬ (P (s e) ↔ P (t e)) ∧ ∀ a ∈ F, a ≠ e → (P (s a) ↔ P (t a))

def NewLeaf (s t : A → X) (F S : Finset A) (a : A) : Prop :=
  a ∈ F ∧ ¬ (AtVertex s t S (s a) ↔ AtVertex s t S (t a))

variable [DecidableEq A]

noncomputable def plantStep (ord : Numbering A) (s t : A → X)
    (F S : Finset A) : Finset A := by
  classical
  exact if h : ∃ a, NewLeaf s t F S a then insert (ord.first _ h) S else S

noncomputable def plant (ord : Numbering A) (s t : A → X)
    (F : Finset A) (b : A) : ℕ → Finset A
  | 0 => {b}
  | j+1 => plantStep ord s t F (plant ord s t F b j)

#print axioms CutTree
#print axioms NewLeaf
#print axioms plantStep
#print axioms plant

end Andreev.Bit
