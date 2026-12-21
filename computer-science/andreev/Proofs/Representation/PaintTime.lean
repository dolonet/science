import GraphTime
import GateColors
import PrimeOps
import WordCompare

namespace Andreev.Bit

open Andreev.Network

/-- The three colors numbered by their natural residues. -/
def colorNum : Numbering (ZMod 3) := Numbering.ofEquiv (primeIndex 3)

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {W G D : I → Type} {w : ∀ i, Numbering (W i)} {g : ∀ i, Numbering (G i)}
  {d : ∀ i, Numbering (D i)} {N : ∀ i, Net (W i) (G i) (D i)}

/-- Compute the color table by treating the reference, wire and gadget vertices separately. -/
theorem NetTime.paint (h : NetTime x w g d N) {a : ∀ i, W i → Bool}
    (ha : MapTime x w (fun _ => Numbering.bool) a) :
    MapTime x (fun i => vertNum (w i) (g i)) (fun _ => colorNum)
      (fun i => (N i).paint (a i)) := by
  have refs : SizeTime x (fun _ => Numbering.fin 3) := SizeTime.constFin 3
  have slots : SizeTime x (fun _ => Numbering.fin 4) := SizeTime.constFin 4
  have gates := h.gates.prod slots
  have colors : SizeTime x (fun _ => colorNum) := WordTime.fixed x (marks 3)
  unfold vertNum
  refine MapTime.sumDom refs (h.wires.sum gates) colors ?_ ?_
  · refine MapTime.build _ refs colors ?_
    intro J B _ y s u _env hu
    exact (hu.toSymbol.trans (WordTime.symbol u (fun k => [(k.val : ZMod 3)]))).toValue
      colorNum
  refine MapTime.sumDom h.wires gates colors ?_ ?_
  · refine MapTime.build _ h.wires colors ?_
    intro J B _ y s u env hu
    have bits := (ha.pull s env).apply SizeTime.bool hu
    exact (bits.toSymbol.trans
      (WordTime.symbol (fun j => a (s j) (u j)) (fun b => [bit b]))).toValue colorNum
  · refine MapTime.build _ gates colors ?_
    intro J B _ y s u env hu
    have net := h.pull s env
    have assign := ha.pull s env
    have gate := hu.fst (SizeTime.constFin 4)
    have slot := hu.snd (SizeTime.constFin 4)
    have left := assign.apply SizeTime.bool (net.left.apply net.wires gate)
    have right := assign.apply SizeTime.bool (net.right.apply net.wires gate)
    have args := left.toSymbol.two right.toSymbol Prod.mk
    exact (args.two slot.toSymbol
      (fun p k => gadgetColor p.1 p.2 k)).toValue colorNum

#print axioms colorNum
#print axioms NetTime.paint

end Andreev.Bit
