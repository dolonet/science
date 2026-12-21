import GraphReadable

namespace Andreev.Bit

open Andreev.Network

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {V E D K : I → Type} [∀ i, Field (K i)]
  {H : ∀ i, Graph (V i) (E i) (D i)} {k : I → ℕ}
  {v : ∀ i, Numbering (V i)} {d : ∀ i, Numbering (D i)} {z : ∀ i, Numbering (K i)}
  {r : ∀ i, GraphTable (H i) (K i) (k i)}

theorem GraphTableTime.symbols (h : GraphTableTime x v d z r)
    (inputs : SizeTime x d) (field : SizeTime x z) (b : Bool) :
    TestTime x (fun i => (d i).prod (z i))
      (fun i p => p.2 ∈ (r i).marked ((r i).address p.1) ∧ (r i).read p.1 p.2 = b) := by
  refine TestTime.build _ (inputs.prod field) ?_
  intro J B _ w s p env hp
  have sz := field.pull s env
  have row := (h.address.pull s env).apply sz (hp.fst sz)
  have cell := (h.cells.pull s env).apply (row.pair (hp.snd sz) sz)
  have bit := (h.bits.pull s env).apply hp
  cases b
  · simpa only [Bool.not_eq_true] using cell.truthAnd bit.truthNot
  · exact cell.truthAnd bit

#print axioms GraphTableTime.symbols

end Andreev.Bit
