import WrittenGraph
import WrittenRoot
import AcceptRecords

namespace Andreev.Bit

open Andreev.Network

variable {s d n m : ℕ}

private theorem top_same (σ : Setting s d) (x : Fin s → Bool)
    (R : Fin (portWidth d) → Bool) (j : Fin (portWidth d)) :
    rootSource x ((writePanel σ).program s).op R j =
      rootSource x (decodeProgram σ).op R j := by
  by_cases input : j.val / 4 < s
  · simp only [rootSource,dif_pos input]
  · have hi : j.val / 4 < 2^d := by
      have := j.isLt
      unfold portWidth at this
      omega
    simp only [rootSource,dif_neg input,writePanel_op σ _ (Nat.le_of_not_gt input) hi]

theorem writePanel_correct (σ : Setting s d) (big : 2*s < 2^d) (x : Fin s → Bool) :
    ((writePanel σ).program s).accepts big x ↔ (decodeProgram σ).accepts big x := by
  have read : ((writePanel σ).program s).read x = (decodeProgram σ).read x := rfl
  simp only [RootProgram.accepts,read,writePanel_pad σ big,RootEq,writePanel_graph,top_same]

/-- Every compilation has one passing array for an accepting input with zero
padding, and none otherwise. Uniqueness for every setting is separate. -/
theorem compiled_records (C : RawCircuit n m) (hm : m ≤ s) (hn : n ≤ s)
    (big : 2*s < 2^d) (x : Fin s → Bool) :
    (∃ z, ValidRecords ((writePanel (compileBits d C hm)).program s) big x z) ↔
      C.accepted (fun a => x (Fin.castLE hn a)) ∧ ∀ a : Fin s, n ≤ a.val → x a = false := by
  rw [← valid_records,writePanel_correct,compileBits_correct C hm hn]

#print axioms writePanel_correct
#print axioms compiled_records

end Andreev.Bit
