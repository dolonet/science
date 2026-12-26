import Grid.GreedyRunOrdinary

/-! Read the interior literal pairs of a template frame once in input
order. The endpoint pairs and the allowed-start bitmap are framing data
for this conversion and are skipped. -/
namespace Grid.GreedyRun
open ApproxRun Complexity Complexity.Stream MatchCost

private def literalAt (bits : List Bool) (slot label : ℕ) : Option (Bool × ℕ) :=
  if readFlag bits (2*slot) then some (true,label)
  else if readFlag bits (2*slot+1) then some (false,label) else none

def interior : ℕ → ℕ → List Bool → RawTerm
  | 0,_,_ => []
  | k+1,j,bits =>
    let p := bits.headD false
    let q := bits.tail.headD false
    let ts := interior k (j+1) bits.tail.tail
    if p then (true,j)::ts else if q then (false,j)::ts else ts

private theorem at_zero (bits : List Bool) (j : ℕ) :
    literalAt bits 0 j = if bits.headD false then some (true,j)
      else if bits.tail.headD false then some (false,j) else none := by
  rcases bits with _|⟨b,_|⟨q,bs⟩⟩ <;> rfl

private theorem at_tail (bits : List Bool) (i j : ℕ) :
    literalAt bits (i+1) j = literalAt bits.tail.tail i j := by
  have ha : 2*(i+1) = (2*i+1)+1 := by omega
  have hb : 2*(i+1)+1 = (2*i+1+1)+1 := by omega
  simp only [literalAt,readFlag,ha,hb]
  rcases bits with _|⟨p,_|⟨q,bs⟩⟩ <;> rfl

theorem interior_exact (k j : ℕ) (bits : List Bool) :
    interior k j bits = (List.finRange k).filterMap (fun i => literalAt bits i.val (j+i.val)) := by
  induction k generalizing j bits with
  | zero => rfl
  | succ k ih =>
    rw [List.finRange_succ_eq_map,List.filterMap_cons,List.filterMap_map]
    simp only [Function.comp_def,Fin.val_succ,Fin.val_zero,Nat.add_zero,at_zero,at_tail,interior,ih]
    simp only [show ∀ j k : ℕ, j+1+k = j+(k+1) by omega]
    cases (bits.headD false) <;> cases (bits.tail.headD false) <;> rfl

private theorem readFlag_drop (bits : List Bool) (i : ℕ) :
    readFlag (bits.drop 2) i = readFlag bits (i+2) := by
  simp only [readFlag,List.get?_drop,add_comm]

private theorem readFlag_take (bits : List Bool) {i w : ℕ} (h : i < w) :
    readFlag (bits.take w) i = readFlag bits i := by
  simp [readFlag,List.get?_take,h]

def frontFrame (m : ℕ) (bits : List Bool) : List Bool :=
  termBits (outputWidth m) (interior m 0 (bits.drop 2))

theorem frontFrame_exact (m : ℕ) (bits : List Bool) : frontFrame m bits = (printFrameAt m bits 0).1 := by
  unfold frontFrame printFrameAt
  simp only [Nat.mul_zero,List.drop_zero,printFrame_value,interior_exact,Nat.zero_add,literals]
  congr 1
  apply congrArg (List.filterMap · (List.finRange m))
  funext i
  have hi := i.isLt
  simp only [literalAt,readFlag_drop,Complexity.inside,Template.mask,readFrame,
    Fin.val_succ,Fin.coe_castSucc]
  have ha : 2*i.val+2 = 2*(i.val+1) := by omega
  have hb : 2*i.val+1+2 = 2*(i.val+1)+1 := by omega
  have h₁ : 2*(i.val+1) < frameSize (m+2) := by unfold frameSize; omega
  have h₂ : 2*(i.val+1)+1 < frameSize (m+2) := by unfold frameSize; omega
  simp only [ha,hb,readFlag_take _ h₁,readFlag_take _ h₂]
  split <;> try rfl
  split <;> rfl

def streamFrames (m : ℕ) : ℕ → List Bool → List Bool
  | 0,_ => []
  | k+1,bits => frontFrame m bits ++ streamFrames m k (bits.drop (frameSize (m+2)))

theorem streamFrames_exact (m k : ℕ) (bits : List Bool) :
    streamFrames m k bits = (List.finRange k).bind fun i => (printFrameAt m bits i.val).1 := by
  induction k generalizing bits with
  | zero => rfl
  | succ k ih =>
    rw [streamFrames,ih,frontFrame_exact,List.finRange_succ_eq_map,List.cons_bind,List.map_bind]
    simp only [Fin.val_zero,Fin.val_succ,Function.comp_def,printFrameAt,List.drop_drop,Nat.mul_succ,
      add_comm (frameSize (m+2))]

def extractSequential (m : ℕ) (bits : List Bool) : Option (List Bool) :=
  if bits.length % frameSize (m+2) = 0 then
    some (rowHeader m (outputWidth m) ++ streamFrames m (bits.length/frameSize (m+2)) bits)
  else none

theorem extractSequential_exact (m : ℕ) (bits : List Bool) :
    extractSequential m bits = extract m bits := by
  rw [← extractMeter_value]
  by_cases hm : bits.length % frameSize (m+2) = 0
  · simp only [extractSequential,extractMeter,if_pos hm,streamFrames_exact,mapScan_value,List.bind]
  · simp only [extractSequential,extractMeter,if_neg hm]

end Grid.GreedyRun
