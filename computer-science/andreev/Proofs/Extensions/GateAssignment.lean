import MatrixWire
import PairSymbol

namespace Andreev.MatrixGate

open DG285.Grid Matrix Function

variable {F : Type} [Field F] {n s : ℕ} (c : Circuit n s) (u : F)

def Pass (d : Fin s → F) := ∀ j, rule c u j (d j) ((mat c u *ᵥ d) j)

theorem legal_rows (d : Fin s → F) (pass : Pass c u d) (j : Fin s) :
    ∃ t : Record, Legal (c.node j) t ∧ d j = (t.result.toNat : F) ∧
      (mat c u *ᵥ d) j = pack u t.left t.right ∧ (j = c.output → t.result = true) := by
  rcases pass j with h|⟨⟨i,rfl⟩,_,_,one⟩
  · exact h
  · exact (zero_ne_one ((input_zero c u d i).symm.trans one)).elim

theorem to_valid (good : Good u) (d : Fin s → F) (pass : Pass c u d) :
    ∃ v : Valid c, d = vector F v.val.row := by
  choose t h using legal_rows c u d pass
  let row (j : Fin s) := (t j).result
  have eq : d = vector F row := funext (fun j => (h j).2.1)
  have record (j : Fin s) : t j = makeRecord j row (c.node j) := by
    have pair := (h j).2.2.1
    rw [eq,wire_apply] at pair
    obtain ⟨hl,hr⟩ := pack_inj good pair
    have result : (makeRecord j row (c.node j)).result = (t j).result := by
      cases c.node j <;> rfl
    revert hl hr result
    generalize t j = a
    generalize makeRecord j row (c.node j) = b
    cases a
    cases b
    simp
    aesop
  refine ⟨⟨⟨row,t⟩,?_⟩,eq⟩
  intro i j
  refine ⟨?_,?_,?_⟩
  · rintro rfl
    exact ⟨(h i).1,rfl⟩
  · change Compare j i (row i) (t j) (c.node j)
    rw [record j]
    exact make_compare j i row _
  · exact fun hi _ => (h i).2.2.2 hi

theorem from_eval (x : Fin n → Bool) (hx : accepted c x) :
    Pass c u (vector F (eval c x)) := by
  intro j
  have legal := (layout_valid c x hx j j).1 rfl
  refine Or.inl ⟨(layout c x).record j, legal.1, ?_,wire_apply c u _ j,?_⟩
  · exact congrArg (fun b : Bool => (b.toNat : F)) legal.2
  · intro eq
    rw [← legal.2,eq]
    exact hx

#print axioms Pass
#print axioms legal_rows
#print axioms to_valid
#print axioms from_eval

end Andreev.MatrixGate
