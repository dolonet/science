import NetRules

namespace Andreev.Bit

variable {s d h v : ℕ}

def netReturnLeafWire (s : ℕ) (ht : 0 ≤ d) (vt : v < 2^(d-0))
    (j : Fin (portWidth 0)) (c : Fin 4) : NetWire s d :=
  if 1 ≤ c.val ∧ c.val ≤ j.val then
    srcWire (atLane ht vt ⟨c.val - 1, by
      change c.val - 1 < 4
      have := c.isLt
      omega⟩)
  else offWire

def netReturnNodeWire (s : ℕ) (ht : h+1 ≤ d) (vt : v < 2^(d-(h+1)))
    (j : Fin (portWidth (h+1))) (c : Fin 4) : NetWire s d :=
  let half := halfIndex (portWidth_succ h) j
  if c = 1 ∧ j.val % 2 = 1 then
    srcWire (atLane ht vt (halfLeft (portWidth_succ h) half))
  else if c = 2 then
    retWire (atLane (Nat.le_of_succ_le ht) (portPath_valid ht vt false) half)
  else if c = 3 then
    retWire (atLane (Nat.le_of_succ_le ht) (portPath_valid ht vt true) half)
  else offWire

/-- The data wire selected by a return code at a given lane. -/
def netReturnCodeWire (s : ℕ) (a : Lane d) (c : Fin 4) : NetWire s d :=
  match a with
  | ⟨0, _, j, ht, vt, jp⟩ => netReturnLeafWire s ht vt ⟨j,jp⟩ c
  | ⟨_+1, _, j, ht, vt, jp⟩ => netReturnNodeWire s ht vt ⟨j,jp⟩ c

/-- Ports 0 and 1 carry the low and high code bits. Ports 2 to 4 carry the data. -/
def netReturnWire (s : ℕ) (a : Lane d) (p : Fin 6) : NetWire s d :=
  match p.val with
  | 0 => cfgWire (.inl (a,false))
  | 1 => cfgWire (.inl (a,true))
  | 2 => netReturnCodeWire s a 1
  | 3 => netReturnCodeWire s a 2
  | 4 => netReturnCodeWire s a 3
  | _ => offWire

/-- Code zero returns false, independently of the data ports. -/
def netReturnTable (bits : Fin 6 → Bool) : Bool :=
  if bits 1 then
    if bits 0 then bits 4 else bits 3
  else if bits 0 then bits 2 else false

private theorem netReturnLeafWire_earlier
    (ht : 0 ≤ d) (vt : v < 2^(d-0)) (j : Fin (portWidth 0)) (c : Fin 4)
    {w : NetVertex s d} (hw : netReturnLeafWire s ht vt j c = .inr (.inr w)) :
    netKey s d w < returnKey d 0 j.val := by
  unfold netReturnLeafWire at hw
  split at hw
  · rename_i valid
    cases hw
    apply sourceKey_lt_returnKey_of_lt
    change c.val - 1 < j.val
    omega
  · cases hw

private theorem netReturnNodeWire_earlier
    (ht : h+1 ≤ d) (vt : v < 2^(d-(h+1))) (j : Fin (portWidth (h+1))) (c : Fin 4)
    {w : NetVertex s d} (hw : netReturnNodeWire s ht vt j c = .inr (.inr w)) :
    netKey s d w < returnKey d (h+1) j.val := by
  dsimp only [netReturnNodeWire] at hw
  split at hw
  · cases hw
    apply sourceKey_lt_returnKey_of_lt
    change 2 * (j.val / 2) < j.val
    omega
  · split at hw
    · cases hw
      exact returnKey_parent_lt d h j.val ht
    · split at hw
      · cases hw
        exact returnKey_parent_lt d h j.val ht
      · cases hw

private theorem netReturnCodeWire_earlier (a : Lane d) (c : Fin 4)
    {w : NetVertex s d} (hw : netReturnCodeWire s a c = .inr (.inr w)) :
    netKey s d w < returnKey d a.h a.j := by
  rcases a with ⟨height, _, j, ht, vt, jp⟩
  cases height
  · exact netReturnLeafWire_earlier ht vt ⟨j,jp⟩ c hw
  · exact netReturnNodeWire_earlier ht vt ⟨j,jp⟩ c hw

def netReturn (s : ℕ) {d : ℕ} (a : Lane d) : NetRule s d (returnKey d a.h a.j) where
  wire := netReturnWire s a
  table := netReturnTable
  earlier := by
    intro p w hw
    fin_cases p
    · cases hw
    · cases hw
    · exact netReturnCodeWire_earlier a 1 hw
    · exact netReturnCodeWire_earlier a 2 hw
    · exact netReturnCodeWire_earlier a 3 hw
    · cases hw

private theorem netReturnCodeWire_zero (a : Lane d) :
    netReturnCodeWire s a 0 = offWire := by
  rcases a with ⟨height, _, j, ht, vt, jp⟩
  cases height
  · simp [netReturnCodeWire, netReturnLeafWire]
  · have one : (0 : Fin 4) ≠ 1 := by decide
    have two : (0 : Fin 4) ≠ 2 := by decide
    have three : (0 : Fin 4) ≠ 3 := by decide
    simp [netReturnCodeWire, netReturnNodeWire, one, two, three]

private theorem netReturn_run (σ : Setting s d) (x : Fin s → Bool)
    (z : NetVertex s d → Bool) (a : Lane d) :
    (netReturn s a).run (Fin.append σ x) z =
      planValue (Fin.append σ x) z (netReturnCodeWire s a (getRet σ a)) := by
  change netReturnTable (fun p => planValue (Fin.append σ x) z (netReturnWire s a p)) = _
  have cfg0 : netReturnWire s a 0 = cfgWire (.inl (a,false)) := rfl
  have cfg1 : netReturnWire s a 1 = cfgWire (.inl (a,true)) := rfl
  have code1 : netReturnWire s a 2 = netReturnCodeWire s a 1 := rfl
  have code2 : netReturnWire s a 3 = netReturnCodeWire s a 2 := rfl
  have code3 : netReturnWire s a 4 = netReturnCodeWire s a 3 := rfl
  simp only [netReturnTable, cfg0, cfg1, code1, code2, code3, cfgWire_val, getRet]
  cases hlo : σ (slot s d (.inl (a,false))) <;> cases hhi : σ (slot s d (.inl (a,true))) <;>
    simp [readCode, hlo, hhi, netReturnCodeWire_zero, offWire, planValue]

private theorem decodeProgram_ret_atLane (σ : Setting s d)
    (ht : h ≤ d) (vt : v < 2^(d-h)) (j : Fin (portWidth h)) :
    (decodeProgram σ).graph.ret h v j = getRet σ (atLane ht vt j) := by
  simp [decodeProgram, ht, vt, atLane]

theorem netReturn_leaf (σ : Setting s d) (x : Fin s → Bool) (z : NetVertex s d → Bool)
    (ht : 0 ≤ d) (vt : v < 2^(d-0)) (j : Fin (portWidth 0)) :
    (netReturn s (atLane ht vt j)).run (Fin.append σ x) z =
      leafBit (fun i => netS z (atLane ht vt i)) j ((decodeProgram σ).graph.ret 0 v j) := by
  rw [netReturn_run, decodeProgram_ret_atLane σ ht vt j]
  change planValue (Fin.append σ x) z (netReturnLeafWire s ht vt j _) = _
  unfold netReturnLeafWire leafBit
  split <;> simp_all only [if_pos, if_neg, planValue, srcWire, offWire, netS]

theorem netReturn_node (σ : Setting s d) (x : Fin s → Bool) (z : NetVertex s d → Bool)
    (ht : h+1 ≤ d) (vt : v < 2^(d-(h+1))) (j : Fin (portWidth (h+1))) :
    (netReturn s (atLane ht vt j)).run (Fin.append σ x) z =
      returnBit (portWidth_succ h) (fun i => netS z (atLane ht vt i))
        (fun b i => netR z (atLane (Nat.le_of_succ_le ht) (portPath_valid ht vt b) i))
        j ((decodeProgram σ).graph.ret (h+1) v j) := by
  rw [netReturn_run, decodeProgram_ret_atLane σ ht vt j]
  change planValue (Fin.append σ x) z (netReturnNodeWire s ht vt j _) = _
  dsimp only [netReturnNodeWire, returnBit]
  split
  · rfl
  · split
    · rfl
    · split <;> rfl

#print axioms netReturn
#print axioms netReturn_leaf
#print axioms netReturn_node

end Andreev.Bit
