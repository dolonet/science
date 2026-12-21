import PlanTime
import PlanProgram

namespace Andreev.Bit

open Andreev.Unroll

variable {I : Type*} {A X : Type} [Fintype A] [Fintype X] {x : I → List X}
  {V : I → Type} {e : ∀ i, Numbering (V i)} {n : I → ℕ}
  {p : ∀ i, GatePlan A (n i) (V i)}

theorem PlanTime.program (h : PlanTime x e p)
    (lt : ∀ i u v, (p i).key u < (p i).key v → ((e i).rank u).val < ((e i).rank v).val)
    (a0 : A) :
    ProgramTime x (fun i => (p i).program (e i) (lt i) a0) := by
  classical
  let J := (i : I) × Fin ((e i).size + 1)
  let env := fun j : J => x j.1
  let pos := fun j : J => marks j.2.val
  let word := fun j : J => wordPair (env j) (pos j)
  have old := WordTime.fst env pos
  have idx := WordTime.snd env pos
  let test := fun j : J => j.2.val < (e j.1).size
  have chk : WordTime word (fun j => [truthBit (test j)]) :=
    WordTime.ofDecide (WordTime.lt idx (h.size.pull Sigma.fst old))
  let T := {j : J // test j}
  let s := fun t : T => t.val.1
  let v := fun t : T => (e (s t)).elem ⟨t.val.2.val, t.property⟩
  have data := old.reindex (fun t : T => t.val)
  have arg : ValueTime (fun t : T => word t.val) (fun t => e (s t)) v := by
    refine (idx.reindex (fun t : T => t.val)).congr (fun _ => rfl) ?_
    intro t
    simp [Numbering.rank,v,pos]
  refine ⟨h.inputs, WordTime.add h.size (WordTime.fixed x (marks 1)), ?_, ?_⟩
  · refine chk.truthCases ?_ ?_
    · refine (h.table T s v data arg).congr (fun _ => rfl) ?_
      intro t
      rw [GatePlan.program_table, dif_pos t.property]
    · refine (WordTime.fixed _ [fun u : A → Bool => u a0]).congr (fun _ => rfl) ?_
      intro t
      rw [GatePlan.program_table, dif_neg t.property]
  · intro a
    refine chk.truthCases ?_ ?_
    · have wire := ((h.ports a).pull s data).apply
        ((h.size.planWire h.inputs).pull s data) arg
      refine WordTime.congr wire (fun _ => rfl) ?_
      intro t
      rw [GatePlan.program_ports_val, dif_pos t.property]
    · have out := WordTime.add (h.inputs.add (WordTime.fixed x (marks 1))) h.out
      refine ((old.trans (out.reindex Sigma.fst)).reindex Subtype.val).congr (fun _ => rfl) ?_
      intro t
      rw [GatePlan.program_ports_val, dif_neg t.property]

#print axioms PlanTime.program

end Andreev.Bit
