import Grid.ComplexityClauseRoutes
import Grid.ComplexityTableCopy

/-! # Section 7.2. Hardness transfer to four finite grid problems -/

namespace Grid.Complexity.Projection
open Finset ThreeSAT Row Succinct

def blockProblem (d : ∀ s, Form s → Prop) : Problem where
  Data := Form
  Port := Port
  finite _ := inferInstance
  bits := incidences
  faithful := faithful
  yes := d

def blockDNF (s : Shape) (F : Form s) := prune (univ.image (fun i => clauseTerm (F i)))

theorem block_width (s : Shape) (F : Form s) :
    AtMost (blockDNF s F) 3 ∧ (blockDNF s F).card ≤ s.2 := by
  constructor
  · apply prune_width
    intro t ht
    obtain ⟨i,_,rfl⟩ := mem_image.mp ht
    exact clause_width _
  · exact (card_filter_le ..).trans (card_image_le.trans (by simp))

theorem block_eq (s : Shape) (F : Form s) :
    blockDNF _ (emit s F) = dnf F := by
  unfold blockDNF dnf raw
  apply congrArg prune
  ext t
  constructor
  · intro ht
    obtain ⟨i,_,rfl⟩ := mem_image.mp ht
    exact mem_image_of_mem _ (mem_univ (sourceIndex s.1 s.2 i))
  · intro ht
    obtain ⟨i,_,rfl⟩ := mem_image.mp ht
    obtain ⟨j,rfl⟩ := source_surjective _ _ i
    exact mem_image_of_mem _ (mem_univ j)

def unsat := blockProblem (fun _ F => ¬Sat F)

/-- The three search families and the dictionary of whole figures. -/
def membership (mode : Option Mode) :=
  blockProblem fun s F =>
    let g := models (cells s.1) (blockDNF s F)
    match mode with
    | some m => g ∈ Recognition.family (length s.1) m
    | none => Grid.Dictionary (cells s.1) g

theorem clause_correct (mode : Option Mode) (s : Shape) (F : Form s) :
    (membership mode).yes (expand s) (emit s F) ↔ unsat.yes s F := by
  cases mode with
  | none =>
    change Grid.Dictionary (cells (N s.1 s.2))
      (models (cells (N s.1 s.2)) (blockDNF _ (emit s F))) ↔ ¬Sat F
    rw [block_eq,finite_figureDict_unsat]
  | some m =>
    change models (cells (N s.1 s.2)) (blockDNF _ (emit s F)) ∈
      Recognition.family (length (N s.1 s.2)) m ↔ ¬Sat F
    rw [block_eq,finite_search_unsat]

theorem formula_size (s : Shape) (d) :
    span (blockProblem d) s = s.1+s.2+1 + 6*s.2*s.1 := by
  change _ + Fintype.card (Port s) = _
  simp [Port,Slot,Literal,Fintype.card_prod,Fintype.card_option]
  ring

theorem gadget_bound (mode : Option Mode) (s : Shape) :
    span (membership mode) (expand s) ≤ 80 * span unsat s ^ 2 := by
  let t := span unsat s
  have ht : s.1+s.2+1 ≤ t := Nat.le_add_right ..
  have h1 : (expand s).1 ≤ 3*t := by simp only [expand,N]; omega
  have h2 : (expand s).2 ≤ 4*t := by simp only [expand,M]; omega
  have h3 : t ≤ t^2 := by
    rw [pow_two]
    exact Nat.le_mul_of_pos_right _ (by omega)
  rw [membership,formula_size]
  calc
    _ ≤ 8*t + 6*(4*t)*(3*t) := Nat.add_le_add (by omega)
      (Nat.mul_le_mul (Nat.mul_le_mul_left _ h2) h1)
    _ ≤ 8*t^2 + 6*(4*t)*(3*t) := Nat.add_le_add_right (Nat.mul_le_mul_left _ h3) _
    _ = 80 * t^2 := by ring

def clauseCopy (mode : Option Mode) : Copy unsat (membership mode) where
  reduction := {
    shape := expand
    map := emit
    correct := clause_correct mode
    bounded := ⟨80,2,gadget_bound mode⟩
  }
  route := clauseRoute
  realizes := clause_realizes

theorem clause_transfer (mode : Option Mode) {R : Criterion} {K : Problem → Prop}
    (hr : StableAt R (clauseCopy mode)) (h : HardFor R K unsat) :
    HardFor R K (membership mode) := transfer (clauseCopy mode) hr h

end Grid.Complexity.Projection

