import Grid.SuccinctCostSets

/-!
# Whole figures. Polynomial recognition with arbitrary DNF width

Every test scans explicit terms, prescribed cells or pairs of cells.
Equality of the support list and all feasible translates is verified in
both directions. The choice of support is tried over the input terms.
-/

namespace Grid.SuccinctCost
open Finset Succinct
open Isolation (Term)
variable {G : Type} [AddCommGroup G] [DecidableEq G]
variable {X A : Finset G} {D : Finset (Term G)}

def compares (X : Finset G) (D : Finset (Term G)) (A : Finset G) :=
  (∀ t ∈ D, ∃ z ∈ displacements X, shift A z = t.pos) ∧
  (∀ z ∈ displacements X, shift A z ⊆ X → ∃ t ∈ D, shift A z = t.pos)

theorem compares_iff (hc : Clean X D) (hs : A ⊆ X) (ha : A.Nonempty) :
    compares X D A ↔ D.image Term.pos = figure X A := by
  constructor
  · rintro ⟨toFig,toD⟩
    ext E
    constructor
    · intro he
      obtain ⟨t,ht,rfl⟩ := mem_image.mp he
      obtain ⟨z,_,e⟩ := toFig t ht
      exact (mem_figure ha).mpr ⟨(hc _ ht).1,z,e⟩
    · intro he
      obtain ⟨sub,z,rfl⟩ := (mem_figure ha).mp he
      have hd := fit_disp hs ha ((fits_iff ha).mpr sub)
      obtain ⟨t,ht,e⟩ := toD z hd sub
      exact mem_image.mpr ⟨t,ht,e.symm⟩
  · intro eq
    constructor
    · intro t ht
      have h : t.pos ∈ figure X A := by rw [← eq];exact mem_image_of_mem _ ht
      obtain ⟨sub,z,ez⟩ := (mem_figure ha).mp h
      exact ⟨z,fit_disp hs ha ((fits_iff ha).mpr (by rwa [ez])),ez⟩
    · intro z _ sub
      have he : shift A z ∈ D.image Term.pos := by
        rw [eq]; exact (mem_figure ha).mpr ⟨sub,z,rfl⟩
      obtain ⟨t,ht,e⟩ := mem_image.mp he
      exact ⟨t,ht,e.symm⟩

theorem figure_criterion (hc : Clean X D) :
    IsFigure X (models X D) ↔
      (∀ t ∈ D, ∀ x ∈ X, x ∈ t.pos ∨ x ∈ t.neg) ∧
      ∃ a ∈ D, a.pos.Nonempty ∧ compares X D a.pos := by
  have covers : (∀ t ∈ D, ∀ x ∈ X, x ∈ t.pos ∨ x ∈ t.neg) ↔
      ∀ t ∈ D, t.pos ∪ t.neg = X := by
    constructor
    · exact fun h t ht => Subset.antisymm (union_subset (hc _ ht).1 (hc _ ht).2.1)
        (fun x hx => mem_union.mpr (h t ht x hx))
    exact fun h t ht _ hx => mem_union.mp (by rwa [h t ht])
  rw [covers]
  constructor
  · rintro ⟨U,hu,hne,e⟩
    obtain ⟨full,he⟩ := (one_figure hc U hne).mp e
    have hu' : U ∈ D.image Term.pos := by
      rw [he];exact (mem_figure hne).mpr ⟨hu,0,shift_zero _⟩
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hu'
    exact ⟨full,a,ha,hne,(compares_iff hc hu hne).mpr he⟩
  · rintro ⟨full,a,ha,hne,h⟩
    exact ⟨_,(hc _ ha).1,hne,(one_figure hc _ hne).mpr
      ⟨full,(compares_iff hc (hc _ ha).1 hne).mp h⟩⟩

namespace Test
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {B : ℕ}
variable {X A : Finset (Point ι)} {D : Finset (Term (Point ι))}

def complete (c : Data B X D) :
    Test B 12 (∀ t ∈ D, ∀ x ∈ X, x ∈ t.pos ∨ x ∈ t.neg) :=
  every D c.terms (P:=fun t => ∀ x ∈ X, x ∈ t.pos ∨ x ∈ t.neg)
    (fun t ht => every X c.cells (P:=fun x => x ∈ t.pos ∨ x ∈ t.neg)
      (fun x _ => ((member c.dim (c.pos ht) x 0).either
        (member c.dim (c.neg ht) x 0)).same (by rw [add_zero])))

def compareList (c : Data B X D) (ha : A.card ≤ B) :
    Test B 21 (compares X D A) := by
  have fwd := every D c.terms (P:=fun t => ∃ z ∈ displacements X, shift A z = t.pos)
    (fun t ht => someDisplacement c.cells (P:=fun z => shift A z = t.pos)
      (fun z => translated c.dim ha (c.pos ht) z))
  have rev := forDisplacements c.cells
    (P:=fun z => shift A z ⊆ X → ∃ t ∈ D, shift A z = t.pos)
    (fun z => (contains c.dim ha c.cells z).imp
      (someIn D c.terms (P:=fun t => shift A z = t.pos)
        (fun _ ht => translated c.dim ha (c.pos ht) z)))
  exact fwd.both rev

def figureVerifier (c : Data B X D) : Test B 27 (IsFigure X (models X D)) :=
  ((complete c).both (someIn D c.terms (P:=fun a => a.pos.Nonempty ∧ compares X D a.pos)
    (fun _ ha => (nonempty (c.pos ha)).both (compareList c (c.pos ha))))).same
    (figure_criterion c.clean).symm

end
end Test
end Grid.SuccinctCost

