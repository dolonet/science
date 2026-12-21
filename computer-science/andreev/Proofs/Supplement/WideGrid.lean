import FullLines
import GridTheorem

namespace Andreev.Bit

open DG285.Plane Andreev.Lines DG285.Membership.FieldInput

attribute [local instance] GridInput.fieldFin

/-- On the larger gap the same scheme can keep all the points of the plane. -/
theorem GridInput.prepareFull {I : Type*} (i : I → GridInput)
    (gap : ∀ j, (i j).P^2 ≤ Q (i j).f - (i j).k) :
    ∃ (F : I → Type) (_ : ∀ j, Field (F j)) (_ : ∀ j, Fintype (F j))
      (f : ∀ j, Numbering (F j))
      (t : ∀ j, Tower (F j) (AdjoinRoot (i j).f))
      (u : ∀ j, Scheme (F j) (i j).s)
      (g : ∀ j, KeptGrid (t j) (u j) (i j).k),
      GridTime (fun j => (i j).word) f (fun j => (i j).number) g ∧
      (∀ j, Fintype.card (F j) = (i j).P) ∧ ∀ j, (g j).U = rows (t j) := by
  classical
  obtain ⟨F,field,fin,f,t,u,g,time,card⟩ := GridInput.prepare
  letI : ∀ j, Field (F j) := field
  letI : ∀ j, Fintype (F j) := fin
  have h := time.pull i (WordTime.self (fun j => (i j).word))
  obtain ⟨G,tm,all⟩ := h.tower.fullLines h.scheme h.cap
    (fun j => by rw [card]; exact (i j).low)
    (fun j => by rw [card,card_residue]; exact gap j)
  exact ⟨_,inferInstance,inferInstance,_,_,_,G,tm,fun j => card (i j),all⟩

#print axioms GridInput.prepareFull

end Andreev.Bit
