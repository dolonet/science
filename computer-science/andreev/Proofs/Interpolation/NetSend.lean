import NetRules

namespace Andreev.Bit

variable {s d h v : ℕ}

def netSend (s : ℕ) (a : Lane d) (lt : a.h < d) :
    NetRule s d (sourceKey d a.h a.j) where
  wire := ![cfgWire (.inr (.inl (a,false))), cfgWire (.inr (.inl (a,true))),
    srcWire (a.parent lt false), srcWire (a.parent lt true), offWire, offWire]
  table t :=
    let c := readCode (t 0) (t 1)
    if c = 1 then t 2 else if c = 2 then t 3 else false
  earlier := by
    intro i w eq
    fin_cases i <;> cases eq
    · exact a.sourceKey_parent_lt lt false
    · exact a.sourceKey_parent_lt lt true

theorem netSend_run (σ : Setting s d) (x : Fin s → Bool) (z : NetVertex s d → Bool)
    (ht : h+1 ≤ d) (vt : v < 2^(d-(h+1))) (b : Bool) (i : Fin (portWidth h)) :
    (netSend s (atLane (Nat.le_of_succ_le ht) (portPath_valid ht vt b) i) ht).run
      (Fin.append σ x) z =
    (decodeProgram σ).graph.toChild h v (fun j => netS z (atLane ht vt j)) b i := by
  let a := atLane (Nat.le_of_succ_le ht) (portPath_valid ht vt b) i
  have div : portPath v b / 2 = v := by
    cases b <;> simp only [portPath, Bool.toNat_false, Bool.toNat_true] <;> omega
  have left : a.parent ht false = atLane ht vt (halfLeft (portWidth_succ h) i) := by
    apply Lane.ext
    · rfl
    · exact div
    · rfl
  have right : a.parent ht true = atLane ht vt (halfRight (portWidth_succ h) i) := by
    apply Lane.ext
    · rfl
    · exact div
    · rfl
  have select : (decodeProgram σ).graph.send h v b i = getSend σ a := by
    simp only [decodeProgram,dif_pos (show h < d ∧ v < 2^(d-(h+1)) from ⟨ht,vt⟩)]
    rfl
  rw [PortNetwork.toChild,select]
  change (if readCode
    (planValue (Fin.append σ x) z (cfgWire (.inr (.inl (a,false)))))
    (planValue (Fin.append σ x) z (cfgWire (.inr (.inl (a,true))))) = 1
    then netS z (a.parent ht false)
    else if readCode
      (planValue (Fin.append σ x) z (cfgWire (.inr (.inl (a,false)))))
      (planValue (Fin.append σ x) z (cfgWire (.inr (.inl (a,true))))) = 2
    then netS z (a.parent ht true) else false) = xor _ false
  simp only [cfgWire_val, left, right, getSend, sendBit, Bool.xor_false]

#print axioms netSend
#print axioms netSend_run

end Andreev.Bit
