import CircuitWord
import BlockCompile
import BlockTime
import FiniteBranch

namespace Andreev.Unroll

open Andreev.Bit Andreev.Network DG285.Grid

def pinLeft {n j : ℕ} (a : ℕ) : Node n j → ℕ
  | .unary i _ | .binary i _ _ => i.val
  | _ => a

def pinRight {n j : ℕ} (a : ℕ) : Node n j → ℕ
  | .binary _ i _ => i.val
  | _ => a

def gateWord {n j : ℕ} (a : ℕ) (u : Node n j) :=
  wordPair [gateTag u] (wordPair (marks (pinLeft a u)) (marks (pinRight a u)))

theorem pinLeft_eq {n s : ℕ} (C : RawCircuit n s) (j : Fin s) :
    pinLeft C.output.val (C.node j) = (leftAddress C j).val := by
  unfold leftAddress
  cases C.node j <;> rfl

theorem pinRight_eq {n s : ℕ} (C : RawCircuit n s) (j : Fin s) :
    pinRight C.output.val (C.node j) = (rightAddress C j).val := by
  unfold rightAddress
  cases C.node j <;> rfl

variable {I : Type*} {X A : Type} [Fintype X] {x : I → List X}
  {n t j a : I → ℕ} {g : ℕ}

theorem translate_time (hg : 0 < g) (i : Fin g) (c : Instruction A i.val)
    (ports : ∀ k, A → Fin (n k+1+t k))
    (e : ∀ k, j k = atGate (n k) g (t k) i.val)
    (hn : WordTime x (fun k => marks (n k)))
    (ht : WordTime x (fun k => marks (t k)))
    (ha : WordTime x (fun k => marks (a k)))
    (hw : ∀ b, WordTime x (fun k => marks (ports k b).val)) :
    WordTime x (fun k => gateWord (a k) (translate hg (ports k) i (e k) c)) := by
  have gtime := WordTime.fixed x (marks g)
  cases c with
  | constant b =>
    exact (WordTime.fixed x [(Sum.inr (Sum.inl b) : GateTag)]).pair (ha.pair ha)
  | port b =>
    exact (WordTime.fixed x [(Sum.inr (.inr (.inl (false,true))) : GateTag)]).pair
      ((wire_time hn gtime (hw b)).pair ha)
  | binary l r f =>
    let tag : GateTag := .inr (.inr (.inr (f false false, f false true, f true false, f true true)))
    have addr (v : Fin i.val) := atGate_time hn gtime ht (WordTime.fixed x (marks v.val))
    exact (WordTime.fixed x [tag]).pair ((addr l).pair (addr r))

#print axioms pinLeft_eq
#print axioms pinRight_eq
#print axioms translate_time

end Andreev.Unroll
