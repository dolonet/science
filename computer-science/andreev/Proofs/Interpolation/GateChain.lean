import GateUses
import GateNeedTime
import ChainTransfer

namespace Andreev.Bit

open Andreev.Network Andreev.Unroll

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {n m s w : I → ℕ} {C : ∀ i, RawCircuit (n i) (m i)}

theorem WordTime.gateUses (circuit : WordTime x (fun i => circuitWord (C i)))
    (bound : WordTime x (fun i => marks (s i))) (width : WordTime x (fun i => marks (w i)))
    (hm : ∀ i, m i ≤ s i) :
    UsesTime x (fun i => Andreev.Bit.gateUses (s i) (w i) (C i) (hm i)) := by
  have sz : SizeTime x (fun i => Numbering.fin (4 * w i)) :=
    (WordTime.fixed x (marks 4)).mul width
  refine ⟨sz, TestTime.build _ (sz.prod sz) ?_⟩
  intro J B _ y t e env arg
  have small := sz.pull t env
  exact WordTime.gateNeed (C := fun j => C (t j))
    (env.trans (circuit.reindex t)) (env.trans (bound.reindex t))
    (arg.fst small) (arg.snd small)

theorem WordTime.gateChain (circuit : WordTime x (fun i => circuitWord (C i)))
    (bound : WordTime x (fun i => marks (s i))) (width : WordTime x (fun i => marks (w i)))
    (hm : ∀ i, m i ≤ s i) :
    MatchTime x (fun i => (Andreev.Bit.gateUses (s i) (w i) (C i) (hm i)).chain) :=
  (WordTime.gateUses circuit bound width hm).chain

#print axioms WordTime.gateUses
#print axioms WordTime.gateChain

end Andreev.Bit
