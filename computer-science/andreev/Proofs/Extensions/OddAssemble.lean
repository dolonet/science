import OddOutput
import OddForward
import OddZeroTime
import OddRowTime
import SingleTime
import OddBounds

namespace Andreev.OddPack

open Andreev.Bit Andreev.Network Andreev.Two Andreev.Unroll DG29.TraceControls

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {F K : I → Type} [∀ i, Field (F i)] [∀ i, Field (K i)] [∀ i, Algebra (F i) (K i)]
  [∀ i, Fintype (F i)] [∀ i, Fintype (K i)] [∀ i, DecidableEq (K i)]
  {f : ∀ i, Numbering (F i)} {k : ∀ i, Numbering (K i)}
  {s d p m n r : I → ℕ} [∀ i, CharP (F i) (p i)] [∀ i, DecidableEq (F i)]
  {g : ∀ i, Layout (F i) (p i) (s i) (d i)} {q : ∀ i, SquareField (F i) (K i)}
  {C : ∀ i, RawCircuit (n i) (m i)}

theorem Clock.assemble (h : Clock x f g) (big : ∀ i, 2 * s i < 2 ^ d i)
    (ext : QuadraticTime x f k q)
    (circuit : WordTime x (fun i => circuitWord (C i))) (hm : ∀ i, m i ≤ s i)
    (cap : WordTime x (fun i => marks (r i)))
    (fit : ∀ i, 4 * spanSize (s i) (d i) ≤ Fintype.card (F i))
    (low : ∀ i, spanSize (s i) (d i) ≤ r i + 1)
    (gap : ∀ i, r i + spanSize (s i) (d i) + 1 ≤ Fintype.card (K i)) :
    ∃ t : ∀ i, ReadableTable (K i) (r i) (C i).accepted, SingleTime x k t ∧
      ∀ i j b, ((t i).symbols j b).card = 1 := by
  obtain ⟨T,Y,z,S,rows,hs⟩ := h.rows ext fit
  have ht := fun i => (hs i).2.2.2
  obtain ⟨Z,zeros,hd,hk⟩ := span_zeros h.layout rows ext.ext cap (fun i => (hs i).2.1) low gap
  have hn := fun i => circuit_inputs (C i) (hm i)
  choose t spec using fun i => TableSpec.create (g i) (big i) (C i) (hm i) (hn i) (S i)
    (ht i) (Z i) (hd i) (hk i)
  refine ⟨t, ⟨h.output big rows ext.ext zeros circuit hm hn spec, ?_⟩, ?_⟩
  · let E := SingleAccept (fun i => (C i).accepted)
    let u : E → I := Sigma.fst
    have self := WordTime.self (fun e : E => wordPair (x e.1) (List.ofFn e.2.val))
    have env := self.left
    have c := h.pull u env
    exact c.forward (fun e => big (u e)) (rows.pull u env) (ext.pull u env) (zeros.pull u env)
      (env.trans (circuit.reindex u)) (fun e => hm (u e)) (fun e => hn (u e))
      (fun e => spec (u e)) (fun e => ht (u e)) (span_time c.layout)
      (env.trans (cap.reindex u)) (fun e => hk (u e))
      (fun e => by have := gap (u e); omega) (fun e => e.2) self.right
  · intro i j b
    rw [(spec i).one, Finset.card_singleton]

#print axioms Clock.assemble

end Andreev.OddPack
