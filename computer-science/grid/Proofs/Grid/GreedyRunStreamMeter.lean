import Grid.GreedyRunFrameMeter
import Grid.CookBitSignedRunWords

/-! Stream framed templates through one suffix cursor. Framing is
validated by reading the current frame to its end, without using
quotient or remainder to navigate the input. -/
namespace Grid.GreedyRun
open ApproxRun Complexity Complexity.Stream ScanDigits Pipeline.Binary
open Complexity.CookTableau (Scan)

def enough : ℕ → List Bool → Scan Bool
  | 0,_ => ⟨true,1⟩
  | _+1,[] => ⟨false,1⟩
  | n+1,_::bs =>
    let h := enough n bs
    ⟨h.value,h.visits+1⟩

theorem enough_value (n : ℕ) (bits : List Bool) : (enough n bits).value = true ↔ n ≤ bits.length := by
  induction n generalizing bits with
  | zero => simp [enough]
  | succ n ih => cases bits <;> simp [enough,ih]

theorem enough_visits (n : ℕ) (bits : List Bool) : (enough n bits).visits ≤ n+1 := by
  induction n generalizing bits with
  | zero => exact le_rfl
  | succ n ih =>
    cases bits with
    | nil => exact Nat.succ_le_succ (Nat.zero_le _)
    | cons b bs => exact Nat.succ_le_succ (ih bs)

def scanFrames (m : ℕ) : ℕ → List Bool → Scan (Option (List Bool))
  | _, [] => ⟨some [],1⟩
  | 0, _::_ => ⟨none,1⟩
  | k+1, b::bs =>
    let bits := b::bs
    let check := enough (frameSize (m+2)) bits
    if check.value then
      let a := scanFrame m bits
      let rest := scanFrames m k a.value.2
      let out := rest.value.map (a.value.1 ++ ·)
      ⟨out,check.visits+a.visits+rest.visits+a.value.1.length+4⟩
    else ⟨none,check.visits+2⟩

private theorem frameSize_pos (m : ℕ) : 0 < frameSize (m+2) := by unfold frameSize; omega

private theorem scanFrames_exact_of_le (m k : ℕ) (bits : List Bool) (hk : bits.length ≤ k) :
    (scanFrames m k bits).value = if bits.length % frameSize (m+2) = 0 then
      some (streamFrames m (bits.length/frameSize (m+2)) bits) else none := by
  induction k generalizing bits with
  | zero => cases bits <;> simp [scanFrames,streamFrames] at hk ⊢
  | succ k ih =>
    cases bits with
    | nil => simp [scanFrames,streamFrames]
    | cons b bs =>
      let bits := b::bs
      let W := frameSize (m+2)
      let tail := bits.drop W
      have hw : 0 < W := frameSize_pos m
      change bits.length ≤ k+1 at hk
      by_cases h : W ≤ bits.length
      · have hb := (enough_value W bits).mpr h
        have hs : bits.length = tail.length+W := by
          rw [List.length_drop]
          omega
        have ht : tail.length ≤ k := by omega
        have hmod : bits.length % W = tail.length % W := by rw [hs,Nat.add_mod_right]
        have hdiv : bits.length/W = tail.length/W+1 := by
          rw [hs,show tail.length+W = tail.length+W*1 by simp,Nat.add_mul_div_left _ _ hw]
        change (scanFrames m (k+1) bits).value = _
        simp only [scanFrames,hb,if_true,scanFrame_value,ih tail ht,hmod,hdiv,streamFrames]
        split <;> rfl
      · have hb : (enough W bits).value ≠ true := fun hb => h ((enough_value W bits).mp hb)
        have hmod : bits.length % W ≠ 0 := by
          rw [Nat.mod_eq_of_lt (by omega)]
          exact Nat.succ_ne_zero _
        change (scanFrames m (k+1) bits).value = _
        simp only [scanFrames,hb,if_false,hmod]

def scanStreamCap (m : ℕ) := frameSize (m+2)+1+scanFrameCap m+termOutputBound m+4

theorem scanFrames_visits (m k : ℕ) (bits : List Bool) :
    (scanFrames m k bits).visits ≤ k*scanStreamCap m+1 := by
  induction k generalizing bits with
  | zero => cases bits <;> simp [scanFrames]
  | succ k ih =>
    cases bits with
    | nil => exact Nat.le_add_left _ _
    | cons b bs =>
      let bits := b::bs
      have hc := enough_visits (frameSize (m+2)) bits
      have hh := scanFrame_visits m bits
      have ht := ih (scanFrame m bits).value.2
      have hl : (scanFrame m bits).value.1.length ≤ termOutputBound m := by
        rw [scanFrame_value,frontFrame_exact]
        exact printFrame_length m _
      change (scanFrames m (k+1) bits).visits ≤ _
      simp only [scanFrames,Nat.succ_mul]
      split
      · change (enough (frameSize (m+2)) bits).visits+(scanFrame m bits).visits+
          (scanFrames m k (scanFrame m bits).value.2).visits+(scanFrame m bits).value.1.length+4 ≤
          k*scanStreamCap m+(frameSize (m+2)+1+scanFrameCap m+termOutputBound m+4)+1
        omega
      · change (enough (frameSize (m+2)) bits).visits+2 ≤
          k*scanStreamCap m+(frameSize (m+2)+1+scanFrameCap m+termOutputBound m+4)+1
        omega

def printHeader (m : ℕ) : Scan (List Bool) :=
  let count := signedCountTo m
  let valid := tightSignedWord count.value
  let w := max 1 valid.value.length
  let body := writeIndex w valid.value []
  ⟨unary w ++ body.value,count.visits+valid.visits+body.visits+2*w+4⟩

private theorem width_eq (m : ℕ) : max 1 m.size = outputWidth m := by
  by_cases hm : m = 0
  · subst m; rfl
  · have hs : 1 ≤ m.size := Nat.size_pos.mpr (Nat.pos_of_ne_zero hm)
    rw [max_eq_right hs,← BudgetVerify.binaryWidth_eq,BudgetVerify.binaryWidth,if_neg hm,outputWidth]

@[simp] theorem printHeader_value (m : ℕ) : (printHeader m).value = rowHeader m (outputWidth m) := by
  simp only [printHeader,writeIndex_value,tightSignedWord_length,signedCountTo_value,tightSignedWord_value,
    width_eq,rowHeader,List.append_nil]

theorem printHeader_visits (m : ℕ) : (printHeader m).visits ≤ m*(10*m+4)+9*m+12 := by
  have ha := signedCountTo_cost m
  have hl := signedCountTo_length m
  have hw : outputWidth m ≤ m+1 := Nat.add_le_add_right (Nat.log2_le_self _) 1
  simp only [printHeader,tightSignedWord_cost,tightSignedWord_length,signedCountTo_value,
    writeIndex_visits,width_eq]
  omega

def scanDnf (m : ℕ) (bits : List Bool) : Scan (Option (List Bool)) :=
  let body := scanFrames m bits.length bits
  match body.value with
  | none => ⟨none,bits.length+body.visits+1⟩
  | some out =>
    let head := printHeader m
    ⟨some (head.value ++ out),bits.length+body.visits+head.visits+head.value.length+2⟩

theorem scanDnf_exact (m : ℕ) (bits : List Bool) : (scanDnf m bits).value = extract m bits := by
  rw [← extractSequential_exact]
  by_cases h : bits.length % frameSize (m+2) = 0 <;>
    simp only [scanDnf,extractSequential,scanFrames_exact_of_le m _ _ le_rfl,h,if_true,if_false,printHeader_value]

def scanDnfCap (m L : ℕ) := L*(scanStreamCap m+1)+m*(10*m+4)+11*m+18

theorem scanDnf_visits (m : ℕ) (bits : List Bool) :
    (scanDnf m bits).visits ≤ scanDnfCap m bits.length := by
  have hb := scanFrames_visits m bits.length bits
  have hh := printHeader_visits m
  have hw : outputWidth m ≤ m+1 := Nat.add_le_add_right (Nat.log2_le_self _) 1
  have hl : (printHeader m).value.length ≤ 2*m+3 := by
    simp only [printHeader_value,rowHeader,unary,List.length_append,List.length_cons,
      List.length_replicate,List.length_nil,encode_length]
    omega
  simp only [scanDnf,scanDnfCap]
  rw [show bits.length*(scanStreamCap m+1) = bits.length*scanStreamCap m+bits.length by
    rw [Nat.mul_add,Nat.mul_one]]
  split <;> dsimp only <;> omega

end Grid.GreedyRun
