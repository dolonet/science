import Grid.CookBitTableCost

/-! Composition of the bit table charge with the existing edge meter.
The edge enumeration and input-shape arithmetic use the word/list model. -/
namespace Grid.Pipeline.Binary
open Complexity.CookTableau MatchCost ThreeMatching

private theorem wordPrice_mono {n N : ℕ} (h : n ≤ N) : wordPrice n ≤ wordPrice N := by
  unfold wordPrice
  gcongr

private theorem slotBitPrice_mono {n N : ℕ} (h : n ≤ N) :
    slotBitPrice n ≤ slotBitPrice N := by
  have hw : 4*n+12 ≤ 4*N+12 := by omega
  have h₁ := Nat.mul_le_mul_left 4 (wordPrice_mono hw)
  have h₂ := Nat.mul_le_mul_left 80 hw
  exact Nat.add_le_add_right (Nat.add_le_add h₁ h₂) 29

private theorem coreReadPrice_mono {n N : ℕ} (h : n ≤ N) :
    coreReadPrice n ≤ coreReadPrice N :=
  Nat.add_le_add_right (Nat.add_le_add (slotBitPrice_mono h) (wordPrice_mono (by omega))) 1

private theorem width_mono {n N : ℕ} (h : n ≤ N) : rowWordWidth n ≤ rowWordWidth N := by
  unfold rowWordWidth
  omega

private theorem scanPart_mono {r R p P s S n N : ℕ} (hr : r ≤ R)
    (hp : p ≤ P) (hs : s ≤ S) (hn : n ≤ N) (k c : ℕ) :
    ((r+k*p+c)*s+2)*n ≤ ((R+k*P+c)*S+2)*N :=
  Nat.mul_le_mul (Nat.add_le_add_right
    (Nat.mul_le_mul (Nat.add_le_add_right (Nat.add_le_add hr (Nat.mul_le_mul_left _ hp)) _) hs) 2) hn

private theorem holeCharge_mono {n N e E : ℕ} (hn : n ≤ N) (he : e ≤ E) :
    holeRowCharge n e ≤ holeRowCharge N E := by
  have hw := width_mono hn
  have hr := coreReadPrice_mono hw
  have hp := Nat.add_le_add_right (Nat.mul_le_mul_left 3 (wordPrice_mono hw)) 3
  have hs : 6*(n+1) ≤ 6*(N+1) := by omega
  unfold holeRowCharge
  dsimp only
  apply Nat.add_le_add_right
  apply Nat.add_le_add_right
  have hb := scanPart_mono hr hp hs hn 1 2
  simp only [Nat.one_mul] at hb
  exact Nat.add_le_add (Nat.add_le_add_right (scanPart_mono hr hp hs he 3 8) 1) hb

private theorem guardedCharge_mono {n N e E : ℕ} (hn : n ≤ N) (he : e ≤ E) :
    guardedRowCharge n e ≤ guardedRowCharge N E := by
  have hw := width_mono hn
  have hr := slotBitPrice_mono hw
  have hp := Nat.add_le_add_right (Nat.mul_le_mul_left 3 (wordPrice_mono hw)) 3
  have hs : 6*(n+1) ≤ 6*(N+1) := by omega
  have hWord := Nat.mul_le_mul_left 4 (wordPrice_mono hw)
  have ha := scanPart_mono hr hp hs he 3 8
  have hb := scanPart_mono hr hp hs hn 1 2
  simp only [Nat.one_mul] at hb
  have hc := Nat.mul_le_mul (Nat.add_le_add_right hr 1) hs
  unfold guardedRowCharge
  dsimp only
  apply Nat.add_le_add_right
  apply Nat.add_le_add_right
  exact Nat.add_le_add (Nat.add_le_add_right
    (Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add hWord ha) 1) hb) 1) hc

private theorem bitTableCharge_mono {n N e E b B : ℕ} (hn : n ≤ N)
    (he : e ≤ E) (hb : b ≤ B) :
    bitTableCharge n e b ≤ bitTableCharge N E B := by
  have hc : coverBitCharge n e ≤ coverBitCharge N E := by
    unfold coverBitCharge
    gcongr
  have hR : fullRowCap n ≤ fullRowCap N := by unfold fullRowCap; gcongr
  have hh := Nat.add_le_add_right (Nat.mul_le_mul hR (Nat.add_le_add_right
    (Nat.add_le_add (holeCharge_mono hn he) (Nat.mul_le_mul_left 10 hR)) 4)) 1
  have hg := Nat.add_le_add_right (Nat.mul_le_mul (Nat.add_le_add_right (guardedCharge_mono hn he) 1) hR) 1
  have ha := Nat.add_le_add_right (Nat.mul_le_mul_left 10 (Nat.add_le_add hb hR)) 2
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hc hh) hg) ha) 16

def matchingBitCharge (N : ℕ) :=
  totalCharge N+bitTableCharge (maxVertices N) ((maxSide N)^3) (maxSide N+1)

theorem solveBitTable_extra_cost (cs : List RawClause) {N : ℕ} (hc : cs.length ≤ N) :
    (solveBitTable cs).2 ≤
      (solveMeter cs).2+bitTableCharge (maxVertices N) ((maxSide N)^3) (maxSide N+1) := by
  let F := inputFormula cs
  let E := edgeMeter F
  let L := setLists E.1
  have hm : width F ≤ maxSide N := (width_bound F).trans (by unfold maxSide; gcongr)
  have he : L.length ≤ (maxSide N)^3 := by
    rw [show L.length = E.1.length from setLists_length _]
    change (edgeMeter F).1.length ≤ _
    rw [edgeMeter_value]
    exact (accepted_length F).trans (Nat.pow_le_pow_left hm _)
  have hl : ∀ S ∈ L, S.length ≤ 3 := fun S hs => le_of_eq (setLists_row_length _ S hs)
  have hb : (ofNat (width F)).length ≤ maxSide N+1 := by
    rw [ofNat_length]
    exact Nat.add_le_add_right ((Nat.log2_le_self _).trans hm) 1
  have ht := (bitTable_cost L (ofNat (width F)) hl).trans
    (bitTableCharge_mono (Nat.mul_le_mul_left 3 hm) he hb)
  have hv : (bitTable L (ofNat (width F))).1 = (tableMeter blockPart L (width F)).1 := by
    rw [bitTable_value,ofNat_value]
  unfold solveBitTable solveMeter
  dsimp only
  change E.2+(bitTable L (ofNat (width F))).2+16*(E.1.length+1)+
      printCharge (bitTable L (ofNat (width F))).1.1.length (bitTable L (ofNat (width F))).1.2 ≤
    E.2+(tableMeter blockPart L (width F)).2+16*(E.1.length+1)+
      printCharge (tableMeter blockPart L (width F)).1.1.length (tableMeter blockPart L (width F)).1.2+
      bitTableCharge (maxVertices N) ((maxSide N)^3) (maxSide N+1)
  rw [hv]
  change _ ≤ bitTableCharge (3*maxSide N) ((maxSide N)^3) (maxSide N+1) at ht
  change _ ≤ E.2+_+16*(E.1.length+1)+_+bitTableCharge (3*maxSide N) ((maxSide N)^3) (maxSide N+1)
  omega

theorem runBitMatching_cost (bits : List Bool) :
    (runBitMatching bits).2 ≤ matchingBitCharge bits.length := by
  unfold runBitMatching matchingBitCharge
  rw [parseMatchingWords_value]
  have h := serialized_time_bound bits
  unfold printed runMeter at h
  cases hb : parseBits bits with
  | none => rw [hb] at h; exact h.trans (Nat.le_add_right ..)
  | some cs =>
    have hk := input_length hb
    have hc : cs.length ≤ bits.length := by omega
    have hm := solveBitTable_extra_cost cs hc
    rw [hb] at h
    dsimp only at h ⊢
    omega

private theorem totalWordCharge_mono {a b : ℕ} (h : a ≤ b) :
    totalCharge a ≤ totalCharge b := by
  unfold totalCharge inputCharge solveCharge maxVertices maxSide maxRows maxBudget
    edgeCharge trialCharge tableCharge coverCharge bitCharge holeCharge allowedCharge pointCharge
  simp only [maxVertices,maxSide]
  gcongr

theorem matchingBitCharge_mono {a b : ℕ} (h : a ≤ b) :
    matchingBitCharge a ≤ matchingBitCharge b := by
  apply Nat.add_le_add (totalWordCharge_mono h)
  apply bitTableCharge_mono
  all_goals simp only [maxVertices,maxSide]; gcongr

def compiledBitCharge (q a r n T : ℕ) :=
  let v := r+a
  let B := band n T
  let W := maxWidth q a v B
  let N := tableauBound q a v T B
  let V := baseVariables q a v T B+N*(W+1)
  compileInputCharge q a r n T + matchingBitCharge (matchingInputBound (N*(3*W+2)) V)

theorem compileBitMatching_cost (P : ListedMachine q a) (zero one : Fin a) (input : List Bool) (T : ℕ) :
    (compileBitMatching P zero one input T).visits ≤ compiledBitCharge q a P.instructions.length input.length T := by
  have h := compileMatchingInput_visits P zero one input T
  have hb := emit_bounds P zero one input T
  dsimp only at hb
  have hr := (runBitMatching_cost (transmit (emit P zero one input T))).trans
    (matchingBitCharge_mono (input_bound _ hb.1 hb.2))
  unfold compileBitMatching compiledBitCharge
  dsimp only
  rw [compileMatchingInput_value]
  exact Nat.add_le_add h hr

end Grid.Pipeline.Binary
