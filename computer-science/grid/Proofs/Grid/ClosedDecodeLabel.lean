import Grid.ClosedGraphMeaning
import Grid.ClosedWriteSets

/-! The three physical divisions recover the existing mixed-radix
vertex labels. Index zero is reserved for the accepting sink. -/
namespace Grid.Closed.Graph
open Register LogGraph

def Radices (M : LogGraph.Machine q a) (n : ℕ) (v : Values 96) : Prop :=
  v 5 = a ∧ v 6 = workSize M n ∧ v 7 = a^workSize M n ∧
  v 8 = workSize M n*a^workSize M n ∧ v 9 = (n+2)*(workSize M n*a^workSize M n)

theorem decoded_fields (M : LogGraph.Machine q a) (n : ℕ) (label : Fin (configCount M n)) :
    let r := (rawEquiv M n).symm label
    let size := workSize M n
    let p := a^size
    let u := size*p
    let d := (n+2)*u
    r.1.val = label.val/d ∧ r.2.1.val = (label.val%d)/u ∧
      r.2.2.1.val = ((label.val%d)%u)/p ∧ r.2.2.2.val = ((label.val%d)%u)%p := by
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem labelled_decode_changes (M : LogGraph.Machine q a) (n : ℕ)
    (input : Grid.Closed.Tape) (w : ℕ) (v : Values 96) (hv : Fits v w) (hw : 0 < w)
    (hR : Radices M n v) (hf : v 92 < 2)
    (second : Bool) (slot : Slot) (label : Fin (configCount M n)) (hV : v slot = label.val+1) :
    ∃ z, Fits z w ∧ z 92 < 2 ∧ RegistersFor z (fieldBank second) ((rawEquiv M n).symm label) ∧
      (∀ j, j ∉ decodeTouched second → z j = v j) ∧
      Changes (decode (fieldBank second) slot) input w v [] z := by
  obtain ⟨_,_,h7,h8,h9⟩ := hR
  obtain ⟨z,hz,hzF,hzS,hzI,hzH,hzT,hzE⟩ := decode_changes input w v hv hw second slot hf
  obtain ⟨hS,hI,hH,hT⟩ := decoded_fields M n label
  simp only [hV,Nat.add_sub_cancel,h7,h8,h9] at hzS hzI hzH hzT
  exact ⟨z,hz,hzF,⟨hzS.trans hS.symm,hzI.trans hI.symm,hzH.trans hH.symm,hzT.trans hT.symm⟩,
    fun j hj => hzE.unwritten hv hz j (decode_unwritten second _ _ hj),hzE⟩

end Grid.Closed.Graph
