import Grid.ComplexityRowRule
import Grid.ComplexityHardness

/-! # Section 7.2. The 3-CNF gadget as a grid DNF

A literal is negated by requiring the opposite bit at its one-based address.
Repeated literals merge. A contradictory conjunction may be deleted.
The cleaned output and its semantics use the same definitions as the
width-two recognition algorithm.
-/
namespace Grid.Complexity.Row
open Finset ThreeSAT Succinct
open Succinct.Solver (combine)
abbrev Cube := Isolation.Term Point

variable {m k n : ℕ}

def atom (l : Literal n) : Cube :=
  if l.2 then ⟨∅,{idx l.1.val}⟩ else ⟨{idx l.1.val},∅⟩

def clauseTerm (c : Clause n) : Cube :=
  combine (atom c.1,combine (atom c.2.1,atom c.2.2))

theorem atom_iff (l : Literal n) (x : Image n) :
    (atom l).holds (support x) ↔ x l.1 ≠ l.2 := by
  obtain ⟨i,b⟩ := l
  cases b <;> simp [atom,Isolation.Term.holds]

theorem combine_iff (p q : Cube) (E : Finset Point) :
    (combine (p,q)).holds E ↔ p.holds E ∧ q.holds E := by
  simp only [Isolation.Term.holds,combine,union_subset_iff,Finset.disjoint_union_left]
  exact and_and_and_comm

theorem clause_iff (c : Clause n) (x : Image n) :
    (clauseTerm c).holds (support x) ↔
      x c.1.1 ≠ c.1.2 ∧ x c.2.1.1 ≠ c.2.1.2 ∧ x c.2.2.1 ≠ c.2.2.2 := by
  simp only [clauseTerm,combine_iff,atom_iff]

theorem atom_width (l : Literal n) : (atom l).width = 1 := by
  unfold atom
  split <;> simp [Isolation.Term.width]

theorem combine_width (p q : Cube) : (combine (p,q)).width ≤ p.width+q.width := by
  apply (Nat.add_le_add (card_union_le _ _) (card_union_le _ _)).trans
  simp only [Isolation.Term.width,combine]
  omega

theorem clause_width (c : Clause n) : (clauseTerm c).width ≤ 3 := by
  refine (combine_width _ _).trans ((Nat.add_le_add_left (combine_width _ _) _).trans ?_)
  simp [atom_width]

def raw (F : Formula m k) := univ.image (fun i => clauseTerm (clauses F i))
def dnf (F : Formula m k) := prune (raw F)

theorem atom_on (l : Literal n) : (atom l).pos ⊆ cells n ∧ (atom l).neg ⊆ cells n := by
  unfold atom
  split <;> simp [l.1.isLt]

theorem raw_on (F : Formula m k) (t : Cube) (ht : t ∈ raw F) :
    t.pos ⊆ cells (N m k) ∧ t.neg ⊆ cells (N m k) := by
  obtain ⟨i,_,rfl⟩ := mem_image.mp ht
  simp only [clauseTerm,combine,union_subset_iff]
  exact ⟨⟨(atom_on _).1,(atom_on _).1,(atom_on _).1⟩,
         ⟨(atom_on _).2,(atom_on _).2,(atom_on _).2⟩⟩

theorem dnf_spec (F : Formula m k) :
    Clean (cells (N m k)) (dnf F) ∧ AtMost (dnf F) 3 ∧
    (dnf F).card ≤ m + 3*k + 4 := by
  obtain ⟨hc,_,hs⟩ := clean_prune (raw_on F)
  refine ⟨hc,prune_width ?_,hs.trans (card_image_le.trans ?_)⟩
  · intro t ht
    obtain ⟨i,_,rfl⟩ := mem_image.mp ht
    exact clause_width _
  · exact le_of_eq (term_count m k)

theorem dnf_eq (F : Formula m k) :
    models (cells (N m k)) (dnf F) = rowTable (target F) := by
  rw [dnf,(clean_prune (raw_on F)).2.1]
  symm
  apply (rowTable_ext (fun _ h => mem_powerset.mpr (mem_models.mp h).1)).mpr
  intro x
  rw [mem_models,and_iff_right (support_sub x)]
  constructor
  · rintro ⟨i,h⟩
    exact ⟨_,mem_image_of_mem _ (mem_univ i),(clause_iff _ _).mpr h⟩
  · rintro ⟨t,ht,hh⟩
    obtain ⟨i,_,rfl⟩ := mem_image.mp ht
    exact ⟨_,(clause_iff _ _).mp hh⟩

theorem finite_search_unsat (mode : Mode) (F : Formula m k) :
    models (cells (N m k)) (dnf F) ∈ Recognition.family (length (N m k)) mode ↔
      ¬ Sat F := by
  rw [dnf_eq,← search_equiv,search_iff_unsat]

theorem finite_figureDict_unsat (F : Formula m k) :
    Grid.Dictionary (cells (N m k)) (models (cells (N m k)) (dnf F)) ↔ ¬Sat F := by
  rw [dnf_eq,← figure_equiv,figureDict_iff_unsat]

end Grid.Complexity.Row

