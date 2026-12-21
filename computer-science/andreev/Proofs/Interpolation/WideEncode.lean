import WideTime
import TimedRepresentation

namespace Andreev.Bit.WideInput

open Andreev.Network Andreev.Network.Native DG285.Membership.FieldInput

attribute [local instance] BuildInput.fieldFin

theorem timed_of_graph {I : Type*} {A : Type} [Fintype A] {x : I → List A}
    {s : I → WideInput} {r : ∀ i, (s i).GraphRep}
    (env : WordTime x (fun i => (s i).word))
    (hr : GraphTableTime x (fun i => vertexNum (s i).a.n (s i).a.m)
      (fun i => Numbering.fin (s i).a.n) (fun i => (s i).a.number) r) :
    ∃ w : ∀ i, (s i).Table, Timed x s w := by
  choose w addresses cells lists encode using fun i => (r i).readable
  have field := BuildInput.field_time.pull (fun i => (s i).a) env.left
  have graph := BuildInput.graphTime.pull (fun i => (s i).a) env.left
  refine ⟨w, ?_, ?_, ?_, ?_⟩
  · refine hr.cells.congr (fun _ => rfl) ?_
    intro i
    apply congrArg (@List.ofFn Bool (Q (s i).a.f * Q (s i).a.f))
    funext j
    simp only [entries, cells]
    rfl
  · refine hr.address.congr (fun _ => rfl) ?_
    intro i
    apply congrArg (@numericTable (s i).a.n (Q (s i).a.f))
    funext j
    simp only [descriptor, PresentedRead.spec, ReadSpec.addr, addresses]
    rfl
  · intro b
    refine (hr.symbols graph.inputs field.size b).congr (fun _ => rfl) ?_
    intro i
    simp only [listBits, lists]
    rfl
  · let arg (z : Accepted s) := wordPair (x z.1) (List.ofFn z.2.val)
    have self := WordTime.self arg
    have old := self.left
    have wide := old.trans (env.reindex (fun z : Accepted s => z.1))
    have base := wide.left
    have colored := WordTime.circuitColor (C := fun z : Accepted s => (s z.1).a.c)
      (a := fun z => z.2) base.left self.right
    have vals := hr.forward (Accepted s) Sigma.fst
      (fun z => (graphEquiv (s z.1).a.c).symm z.2) old colored
    have f := BuildInput.field_time.pull (fun z : Accepted s => (s z.1).a) base
    have cap (z : Accepted s) :
        (s z.1).cap < Fintype.card (AdjoinRoot (s z.1).a.f) := by
      rw [card_residue (s z.1).a.f (s z.1).a.monic]
      exact (s z.1).below
    have tape := (f.values_iff (P := fun z : Accepted s => forwardPoly (w z.1) z.2)
      wide.right cap).mp (by simpa only [encode] using vals)
    simpa only [BuildInput.number, Numbering.ofEquiv] using tape

#print axioms Andreev.Bit.WideInput.timed_of_graph

end Andreev.Bit.WideInput
