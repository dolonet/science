import CatalogueOpen
import ListProjection

namespace Andreev.Cost.Catalogue

open DG285.ProgramCost Andreev.Projection DG29.NW

variable {K : Type} [Field K] {s b k B : ℕ} (t : Catalogue K k s b B)

def jointAddress : (Fin b ⊕ Fin s) ↪ K where
  toFun := Sum.elim t.switch (t.read (fun _ => false)).address
  inj' := by
    intro x y h
    cases x with
    | inl j =>
      cases y with
      | inl l => exact congrArg Sum.inl (t.switch.injective h)
      | inr i => exact (t.separate _ i j h.symm).elim
    | inr i =>
      cases y with
      | inl j => exact (t.separate _ i j h).elim
      | inr l => exact congrArg Sum.inr ((t.read _).address.injective h)

theorem joint_address_data (u : Input b) (i : Fin s) :
    t.jointAddress (.inr i) = (t.read u).address i :=
  DFunLike.congr_fun (t.address (fun _ => false) u) i

def jointLists : LabeledLists t.jointAddress t.openTable.marked where
  symbols := Sum.elim t.lists (t.read (fun _ => false)).symbols
  partition ix y := by
    cases ix with
    | inl j =>
      change (∃ u, (t.read u).matrix (t.switch j) y = true) ↔
        y ∈ t.lists j false ∨ y ∈ t.lists j true
      constructor
      · rintro ⟨u, h⟩
        have hmem := (t.control u j y).mp h
        cases hu : u j with
        | false => exact Or.inl (hu ▸ hmem)
        | true => exact Or.inr (hu ▸ hmem)
      · rintro (h | h)
        · exact ⟨fun _ => false, (t.control (fun _ => false) j y).mpr h⟩
        · exact ⟨fun _ => true, (t.control (fun _ => true) j y).mpr h⟩
    | inr i =>
      change (∃ u, (t.read u).matrix (t.jointAddress (.inr i)) y = true) ↔
        y ∈ (t.read (fun _ => false)).symbols i false ∨
          y ∈ (t.read (fun _ => false)).symbols i true
      constructor
      · rintro ⟨u, h⟩
        rw [t.joint_address_data u i] at h
        rw [t.labels (fun _ => false) u]
        exact ((t.read u).partition i y).mp h
      · intro h
        exact ⟨fun _ => false, ((t.read (fun _ => false)).partition i y).mpr h⟩
  disjoint
    | .inl j => t.disjoint j
    | .inr i => (t.read (fun _ => false)).disjoint i

theorem joint_switch (j : Fin b) (a : Bool) :
    t.jointLists.symbols (.inl j) a = t.lists j a := rfl

theorem joint_data (u : Input b) (i : Fin s) (a : Bool) :
    t.jointLists.symbols (.inr i) a = (t.read u).symbols i a :=
  congrFun (congrFun (t.labels (fun _ => false) u) i) a

#print axioms jointAddress
#print axioms joint_address_data
#print axioms jointLists
#print axioms joint_switch
#print axioms joint_data

end Andreev.Cost.Catalogue
