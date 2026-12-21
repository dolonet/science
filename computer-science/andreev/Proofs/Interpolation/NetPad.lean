import NetRules

namespace Andreev.Bit

variable {s d : ℕ}

def netPad (big : 2*s < 2^d) (a : Fin (s+1)) :
    NetRule s d (lastSignal d + 1 + a.val) :=
  Fin.cases
    { wire := fun _ => srcWire (Lane.root (rootOutput big))
      table := fun t => t 0
      earlier := by
        intro _ w eq
        cases eq
        exact Nat.lt_succ_of_le
          (sourceKey_le_bound d d (rootOutput big).val le_rfl (rootOutput big).isLt) }
    (fun i =>
      { wire := ![accWire i.castSucc,cfgWire (.inr (.inr (.inr i))),datumWire i,
          offWire,offWire,offWire]
        table := fun t => t 0 && (!(t 1) || !(t 2))
        earlier := by
          intro k w eq
          fin_cases k <;> cases eq
          exact Nat.lt_succ_self _ })
    a

theorem netPad_iff (big : 2*s < 2^d)
    (σ : Setting s d) (x : Fin s → Bool) (z : NetVertex s d → Bool)
    (eq : ∀ a, netA z a = (netPad big a).run (Fin.append σ x) z) :
    netA z (Fin.last s) = true ↔ netS z (Lane.root (rootOutput big)) = true ∧
      ∀ a, (decodeProgram σ).pad a = true → (decodeProgram σ).read x a = false := by
  let test : Fin s → Bool := fun i => !((decodeProgram σ).pad i) || !(x i)
  have init : netA z 0 = netS z (Lane.root (rootOutput big)) := eq 0
  have step (i : Fin s) : netA z i.succ = (netA z i.castSucc && test i) := by
    rw [eq]
    change (netA z i.castSucc &&
      (!planValue (Fin.append σ x) z (cfgWire (.inr (.inr (.inr i)))) ||
       !planValue (Fin.append σ x) z (datumWire i))) = _
    rw [cfgWire_val,datumWire_val]
    rfl
  rw [boolChain_iff (netA z) test _ init step]
  apply and_congr_right
  intro _
  apply forall_congr'
  intro i
  have val : (decodeProgram σ).read x i = x i := by
    simp [RootProgram.read,decodeProgram]
  rw [val]
  dsimp only [test]
  cases (decodeProgram σ).pad i <;> cases x i <;> decide

#print axioms netPad
#print axioms netPad_iff

end Andreev.Bit
