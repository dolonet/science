import NetTime

namespace Andreev.Bit

open Andreev.Network.Native Andreev.Network Andreev.Unroll

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {n m : I → ℕ} {C : ∀ i, RawCircuit (n i) (m i)}
  {b : ∀ i, Fin (n i) → Bool}

theorem PortTime.block {p : I → Ports Bool}
    (h : PortTime x (fun _ => Numbering.bool) p) {s : I → Slot}
    (hs : ValueTime x (fun _ => (Numbering.fin 3).prod (Numbering.fin 4)) s) :
    ValueTime x (fun _ => Numbering.bool) (fun i => blockEval (p i) (s i).1 (s i).2) := by
  have table : WordTime x (fun i => [(p i).table]) := by
    refine WordTime.assemble ?_
    intro a
    refine WordTime.assemble ?_
    intro b
    exact (h.table a b).toSymbol
  have bits := h.left.toSymbol.two h.right.toSymbol Prod.mk
  have vals := bits.two table (fun z t => fun u : Slot => blockEval ⟨z.1,z.2,t⟩ u.1 u.2)
  exact (vals.two hs.toSymbol (fun v u => v u)).toValue Numbering.bool

theorem WordTime.blockValue (h : WordTime x (fun i => circuitWord (C i)))
    (hb : MapTime x (fun i => Numbering.fin (n i)) (fun _ => Numbering.bool) b)
    (he : MapTime x (fun i => Numbering.fin (m i)) (fun _ => Numbering.bool)
      (fun i => (C i).eval (b i)))
    {g : ∀ i, Gate (m i)} (hg : ValueTime x (fun i => gateNum (m i)) g) :
    ValueTime x (fun _ => Numbering.bool)
      (fun i => assignment (C i) (b i) (.inr (.inr (g i)))) := by
  have width : SizeTime x (fun _ => (Numbering.fin 3).prod (Numbering.fin 4)) :=
    WordTime.fixed x (marks (3*4))
  have pos : WordTime x (fun i => marks (g i).1.val) := hg.fst width
  have ports := h.sourcePortsTime (j := fun i => (g i).1) (const := fun _ => id)
    pos SizeTime.bool (fun a => (WordTime.fixed x [a]).toValue Numbering.bool) hb he
  exact ports.block (hg.snd width)

#print axioms PortTime.block
#print axioms WordTime.blockValue

end Andreev.Bit
