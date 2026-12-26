import Grid.ScanMasks

/-! Addressing individual constraints. A local position names one input
row or placement, or a cell of the antecedent to be forced. No list of
implications is part of a path configuration. -/
namespace Grid.Scan
open Finset Succinct SuccinctCost Implication
open Isolation (Term)

variable {G : Type} [AddCommGroup G] [DecidableEq G]
variable {X : Finset G} {D : Finset (Term G)}

def domain (r : Frame X D) (f : Family) := (f.eval r.decode).1
def constraints (r : Frame X D) (f : Family) :=
  force (lookup r.t) ∪ (f.eval r.decode).2

def Family.source : Family → Source
  | .proposed => .proposed
  | _ => .input

def Family.offset (r : Frame X D) : Family → G
  | .translated => -r.decode.z
  | _ => 0

def translateRow (z : G) (t : Term G) : Term G := ⟨shift t.pos z,shift t.neg z⟩

theorem row_translate (r : Frame X D) (f : Family) :
    (rowsAt r f.source).image (fun a => translateRow (f.offset r) (lookup a)) =
      (f.eval r.decode).2 := by
  rw [← Function.comp_def,← image_image,lookup_rows]
  cases f with
  | translated => rfl
  | original | proposed =>
    simp [Family.source,Family.offset,Family.eval,Source.eval,
      show translateRow (0:G) = id by funext t; simp [translateRow]]

theorem domain_sub (r : Frame X D) (f : Family) : domain r f ⊆ X := by
  cases f with
  | original | proposed => exact Subset.rfl
  | translated => exact inter_subset_left ..

def eachClause (r : Frame X D) (f : Family) (P : Term G → Prop) :=
  (Mask.field .t .pos).forEach r (fun x => P ⟨∅,{x}⟩) ∧
  (Mask.field .t .neg).forEach r (fun x => P ⟨{x},∅⟩) ∧
  ∀ a ∈ rowsAt r f.source, P (translateRow (f.offset r) (lookup a))

theorem each_clause_iff (hc : Clean X D) (r : Frame X D) (f : Family) (P : Term G → Prop) :
    eachClause r f P ↔ ∀ t ∈ constraints r f, P t := by
  rw [constraints,← row_translate,eachClause,each_iff hc,each_iff hc]
  simp only [force,forall_mem_union,mem_image,forall_exists_index,and_imp,
    forall_apply_eq_imp_iff₂,Mask.eval,Frame.decode,and_assoc]

def someClause (r : Frame X D) (f : Family) (P : Term G → Prop) :=
  ¬eachClause r f (fun t => ¬P t)

theorem some_clause_iff (hc : Clean X D) (r : Frame X D) (f : Family) (P : Term G → Prop) :
    someClause r f P ↔ ∃ t ∈ constraints r f, P t := by
  simp [someClause,each_clause_iff hc]

def limitedTo (Y : Finset G) (t : Term G) (P : Lit G → Prop) :=
  (∀ x ∈ t.pos, x ∈ Y ∧ P (x,true)) ∧ ∀ x ∈ t.neg, x ∈ Y → P (x,false)

theorem limited_to (Y : Finset G) (t : Term G) (P : Lit G → Prop) :
    limitedTo Y t P ↔ t.pos ⊆ Y ∧ ∀ l ∈ active Y t, P l := by
  constructor
  · rintro ⟨hp,hn⟩
    refine ⟨fun x hx => (hp x hx).1,?_⟩
    rintro ⟨x,b⟩ h
    cases b <;> simp [active,Solver.letters] at h
    · exact hn _ h.1 h.2
    · exact (hp _ h.1).2
  · rintro ⟨hs,h⟩
    exact ⟨fun x hx => ⟨hs hx,h (x,true) (by simp [active,Solver.letters,hx,hs hx])⟩,
      fun x hx hy => h (x,false) (by simp [active,Solver.letters,hx,hy])⟩

end Grid.Scan
