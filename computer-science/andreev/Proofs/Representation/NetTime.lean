import PortTime
import SymbolNumber
import TableFold

namespace Andreev.Bit

open Andreev.Network Andreev.Network.Native

def gateNum (m : ℕ) : Numbering (Gate m) :=
  (Numbering.fin m).prod ((Numbering.fin 3).prod (Numbering.fin 4))

def wireNum (n m : ℕ) : Numbering (Wire n m) :=
  Numbering.bool.sum ((Numbering.fin n).sum (gateNum m))

variable {I : Type*} {A : Type} {W G D : I → Type} {x : I → List A}

structure NetTime (x : I → List A) (w : ∀ i, Numbering (W i)) (g : ∀ i, Numbering (G i))
    (d : ∀ i, Numbering (D i)) (N : ∀ i, Net (W i) (G i) (D i)) : Prop where
  wires : SizeTime x w
  gates : SizeTime x g
  inputs : SizeTime x d
  left : MapTime x g w (fun i => (N i).left)
  right : MapTime x g w (fun i => (N i).right)
  dest : MapTime x g w (fun i => (N i).dest)
  allowed : ∀ b, TestTime x w (fun i v => (N i).allowed v b)
  input : MapTime x d w (fun i => (N i).input)

variable [Fintype A] {n m : I → ℕ}

theorem SizeTime.fin (h : WordTime x (fun i => marks (n i))) :
    SizeTime x (fun i => Numbering.fin (n i)) := h

theorem SizeTime.bool : SizeTime x (fun _ => Numbering.bool) :=
  WordTime.fixed x (marks 2)

theorem gateSize (hm : WordTime x (fun i => marks (m i))) :
    SizeTime x (fun i => gateNum (m i)) :=
  (SizeTime.fin hm).prod ((SizeTime.fin (WordTime.fixed x (marks 3))).prod
    (SizeTime.fin (WordTime.fixed x (marks 4))))

theorem wireSize (hn : WordTime x (fun i => marks (n i)))
    (hm : WordTime x (fun i => marks (m i))) :
    SizeTime x (fun i => wireNum (n i) (m i)) :=
  SizeTime.bool.sum ((SizeTime.fin hn).sum (gateSize hm))

#print axioms gateNum
#print axioms wireNum
#print axioms NetTime
#print axioms SizeTime.fin
#print axioms SizeTime.bool
#print axioms gateSize
#print axioms wireSize

end Andreev.Bit
