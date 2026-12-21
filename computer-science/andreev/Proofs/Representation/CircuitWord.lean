import BlockSpec

open Andreev.Bit Andreev.Network

namespace Andreev.Unroll

abbrev GateTag := Unit ⊕ Bool ⊕ (Bool × Bool) ⊕ (Bool × Bool × Bool × Bool)

def gateTag {n j : ℕ} : DG285.Grid.Node n j → GateTag
  | .input _ => .inl ()
  | .constant b => .inr (.inl b)
  | .unary _ op => .inr (.inr (.inl (op false, op true)))
  | .binary _ _ op => .inr (.inr (.inr (op false false, op false true, op true false, op true true)))

def leftAddress {n s : ℕ} (C : RawCircuit n s) (j : Fin s) : Fin s :=
  match C.node j with
  | .unary l _ | .binary l _ _ => DG285.Grid.predecessor j l
  | _ => C.output

def rightAddress {n s : ℕ} (C : RawCircuit n s) (j : Fin s) : Fin s :=
  match C.node j with
  | .binary _ r _ => DG285.Grid.predecessor j r
  | _ => C.output

abbrev CircuitAlphabet := (Unit ⊕ Unit ⊕ Unit) ⊕ (GateTag ⊕ Bool ⊕ Bool ⊕ Bool)

/-- Unary input count, gate count and output address, followed by the gate
tags, left and right predecessor tables, and input addresses in input order.
Each address table has width `s`. For a gate without the indicated predecessor,
the corresponding entry is the output address. -/
def circuitWord {n s : ℕ} (C : RawCircuit n s) : List CircuitAlphabet :=
  wordPair (wordPair (marks n) (wordPair (marks s) (marks C.output.val)))
    (wordPair (List.ofFn (fun j => gateTag (C.node j)))
      (wordPair (numericTable (leftAddress C))
        (wordPair (numericTable (rightAddress C)) (numericTable C.input))))

theorem circuitWord_time {I : Type*} {A : Type} [Fintype A] {x : I → List A}
    {n s : I → ℕ} (C : ∀ i, RawCircuit (n i) (s i))
    (hN : WordTime x (fun i => marks (n i))) (hS : WordTime x (fun i => marks (s i)))
    (hO : WordTime x (fun i => marks (C i).output.val))
    (hTag : WordTime (fun k : (i : I) × Fin (s i) => wordPair (x k.1) (marks k.2.val))
      (fun k => [gateTag ((C k.1).node k.2)]))
    (hL : WordTime (fun k : (i : I) × Fin (s i) => wordPair (x k.1) (marks k.2.val))
      (fun k => marks (leftAddress (C k.1) k.2).val))
    (hR : WordTime (fun k : (i : I) × Fin (s i) => wordPair (x k.1) (marks k.2.val))
      (fun k => marks (rightAddress (C k.1) k.2).val))
    (hInput : WordTime (fun k : (i : I) × Fin (n i) => wordPair (x k.1) (marks k.2.val))
      (fun k => marks ((C k.1).input k.2).val)) :
    WordTime x (fun i => circuitWord (C i)) := by
  have tags := WordTime.tabulate (fun i j => gateTag ((C i).node j)) hS hTag
  have left := WordTime.arrayBuild (fun i => leftAddress (C i)) hS hS hL
  have right := WordTime.arrayBuild (fun i => rightAddress (C i)) hS hS hR
  have inputs := WordTime.arrayBuild (fun i => (C i).input) hN hS hInput
  exact (hN.pair (hS.pair hO)).pair (tags.pair (left.pair (right.pair inputs)))

section Projections

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {n s : I → ℕ} {C : ∀ i, RawCircuit (n i) (s i)}
  (hC : WordTime x (fun i => circuitWord (C i)))

theorem circuitWord_inputCount_time : WordTime x (fun i => marks (n i)) :=
  hC.left.left

theorem circuitWord_gateCount_time : WordTime x (fun i => marks (s i)) :=
  hC.left.right.left

theorem circuitWord_output_time : WordTime x (fun i => marks (C i).output.val) :=
  hC.left.right.right

theorem circuitWord_tag_time (j : ∀ i, Fin (s i))
    (hJ : WordTime x (fun i => marks (j i).val)) :
    WordTime x (fun i => [gateTag ((C i).node (j i))]) :=
  WordTime.ofFn (fun i k => gateTag ((C i).node k)) j hC.right.left hJ

theorem circuitWord_leftAddress_time (j : ∀ i, Fin (s i))
    (hJ : WordTime x (fun i => marks (j i).val)) :
    WordTime x (fun i => marks (leftAddress (C i) (j i)).val) :=
  WordTime.arrayEntry (fun i => leftAddress (C i)) j
    hC.right.right.left (circuitWord_gateCount_time hC) hJ

theorem circuitWord_rightAddress_time (j : ∀ i, Fin (s i))
    (hJ : WordTime x (fun i => marks (j i).val)) :
    WordTime x (fun i => marks (rightAddress (C i) (j i)).val) :=
  WordTime.arrayEntry (fun i => rightAddress (C i)) j
    hC.right.right.right.left (circuitWord_gateCount_time hC) hJ

theorem circuitWord_inputAddress_time (a : ∀ i, Fin (n i))
    (hA : WordTime x (fun i => marks (a i).val)) :
    WordTime x (fun i => marks ((C i).input (a i)).val) :=
  WordTime.arrayEntry (fun i => (C i).input) a
    hC.right.right.right.right (circuitWord_gateCount_time hC) hA

end Projections

#print axioms circuitWord
#print axioms circuitWord_time
#print axioms circuitWord_inputCount_time
#print axioms circuitWord_gateCount_time
#print axioms circuitWord_output_time
#print axioms circuitWord_tag_time
#print axioms circuitWord_leftAddress_time
#print axioms circuitWord_rightAddress_time
#print axioms circuitWord_inputAddress_time

end Andreev.Unroll
