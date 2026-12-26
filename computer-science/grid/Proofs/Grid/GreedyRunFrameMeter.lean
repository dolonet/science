import Grid.GreedyRunFrame
import Grid.CookCostBitFormat

/-! Measured frame copying and literal output. The literal index is a
little-endian binary register. Its increment uses the proved ripple
adder, and the output writer reverses and pads it to the required width. -/
namespace Grid.GreedyRun
open ApproxRun Complexity Complexity.Stream ScanDigits Pipeline.Binary
open Complexity.CookTableau (Scan)

def writeIndex : ℕ → List Bool → List Bool → Scan (List Bool)
  | 0,_,out => ⟨out,1⟩
  | k+1,word,out =>
    let next := writeIndex k word.tail (word.headD false::out)
    ⟨next.value,next.visits+3⟩

@[simp] theorem writeIndex_value (w : ℕ) (word out : List Bool) :
    (writeIndex w word out).value = encode w (value word) ++ out := by
  induction w generalizing word out with
  | zero => rfl
  | succ w ih => simp only [writeIndex,ih,head_value,tail_value,encode,List.append_assoc,List.singleton_append]

@[simp] theorem writeIndex_visits (w : ℕ) (word out : List Bool) :
    (writeIndex w word out).visits = 3*w+1 := by
  induction w generalizing word out with
  | zero => rfl
  | succ w ih => simp only [writeIndex,ih]; omega

def writeLiteral (w : ℕ) (word : List Bool) (sign : Bool) (out : List Bool) : Scan (List Bool) :=
  let next := writeIndex w word out
  ⟨true::sign::next.value,next.visits+2⟩

@[simp] theorem writeLiteral_value (w : ℕ) (word : List Bool) (sign : Bool) (out : List Bool) :
    (writeLiteral w word sign out).value = literalBits w (sign,value word) ++ out := by
  simp [writeLiteral,literalBits]

@[simp] theorem writeLiteral_visits (w : ℕ) (word : List Bool) (sign : Bool) (out : List Bool) :
    (writeLiteral w word sign out).visits = 3*w+3 := by
  simp only [writeLiteral,writeIndex_visits]

def scanInterior (w : ℕ) : ℕ → List Bool → List Bool → Scan (List Bool × List Bool)
  | 0,_,bits => ⟨([false],bits),2⟩
  | k+1,word,bits =>
    let p := bits.headD false
    let q := bits.tail.headD false
    let inc := add true word []
    let tail := scanInterior w k inc.value bits.tail.tail
    if p || q then
      let a := writeLiteral w word p tail.value.1
      ⟨(a.value,tail.value.2),inc.visits+tail.visits+a.visits+6⟩
    else ⟨tail.value,inc.visits+tail.visits+6⟩

private theorem drop_two (bits : List Bool) : bits.drop 2 = bits.tail.tail := by
  rcases bits with _|⟨a,_|⟨b,bs⟩⟩ <;> rfl

theorem scanInterior_value (w k : ℕ) (word bits : List Bool) :
    (scanInterior w k word bits).value = (termBits w (interior k (value word) bits),bits.drop (2*k)) := by
  induction k generalizing word bits with
  | zero => rfl
  | succ k ih =>
    have he : bits.tail.tail.drop (2*k) = bits.drop (2*(k+1)) := by
      rw [← drop_two,List.drop_drop]; congr 1
    simp only [scanInterior,ih,add_value,value_nil,Nat.add_zero,Bool.toNat_true,
      interior,he,writeLiteral_value]
    cases (bits.headD false) <;> cases (bits.tail.headD false) <;>
      simp [termBits,List.append_assoc]

theorem scanInterior_visits (w k : ℕ) (word bits : List Bool) :
    (scanInterior w k word bits).visits ≤ k*(10*(word.length+k)+3*w+11)+2 := by
  induction k generalizing word bits with
  | zero => simp [scanInterior]
  | succ k ih =>
    let inc := add true word []
    have ha : inc.visits ≤ 10*word.length+2 := by simpa [inc] using add_visits true word []
    have hl : inc.value.length ≤ word.length+1 := by simpa [inc] using add_length true word []
    have ht := ih inc.value bits.tail.tail
    have hb : (scanInterior w k inc.value bits.tail.tail).visits ≤
        k*(10*(word.length+(k+1))+3*w+11)+2 := by
      exact ht.trans (Nat.add_le_add_right (Nat.mul_le_mul_left k (by omega)) 2)
    simp only [scanInterior]
    rw [Nat.succ_mul]
    split
    · simp only [writeLiteral_visits]
      change inc.visits + (scanInterior w k inc.value bits.tail.tail).visits + (3*w+3) + 6 ≤ _
      omega
    · change inc.visits + (scanInterior w k inc.value bits.tail.tail).visits + 6 ≤ _
      omega

def scanSkip : ℕ → List Bool → Scan (List Bool)
  | 0,bs => ⟨bs,1⟩
  | _+1,[] => ⟨[],1⟩
  | k+1,_::bs =>
    let tail := scanSkip k bs
    ⟨tail.value,tail.visits+1⟩

@[simp] theorem scanSkip_value (k : ℕ) (bits : List Bool) : (scanSkip k bits).value = bits.drop k := by
  induction k generalizing bits with
  | zero => rfl
  | succ k ih => cases bits <;> simp [scanSkip,ih]

theorem scanSkip_visits (k : ℕ) (bits : List Bool) : (scanSkip k bits).visits ≤ k+1 := by
  induction k generalizing bits with
  | zero => rfl
  | succ k ih =>
    cases bits with
    | nil => exact Nat.succ_le_succ (Nat.zero_le _)
    | cons b bs => exact Nat.succ_le_succ (ih bs)

def scanFrame (m : ℕ) (bits : List Bool) : Scan (List Bool × List Bool) :=
  let head := scanSkip 2 bits
  let inner := scanInterior (outputWidth m) m [] head.value
  let tail := scanSkip (m+4) inner.value.2
  ⟨(inner.value.1,tail.value),head.visits+inner.visits+tail.visits+3⟩

@[simp] theorem scanFrame_value (m : ℕ) (bits : List Bool) :
    (scanFrame m bits).value = (frontFrame m bits,bits.drop (frameSize (m+2))) := by
  simp only [scanFrame,scanInterior_value,value_nil,scanSkip_value,frontFrame,List.drop_drop]
  rw [show m+4+(2*m+2) = frameSize (m+2) by unfold frameSize; omega]

def scanFrameCap (m : ℕ) : ℕ := m*(13*m+14)+m+13

theorem scanFrame_visits (m : ℕ) (bits : List Bool) : (scanFrame m bits).visits ≤ scanFrameCap m := by
  have hh := scanSkip_visits 2 bits
  have ht := scanSkip_visits (m+4) (scanInterior (outputWidth m) m [] (scanSkip 2 bits).value).value.2
  have hi := scanInterior_visits (outputWidth m) m [] (scanSkip 2 bits).value
  have hw : outputWidth m ≤ m+1 := Nat.add_le_add_right (Nat.log2_le_self _) 1
  have hr : m*(10*(0+m)+3*outputWidth m+11) ≤ m*(13*m+14) := by
    apply Nat.mul_le_mul_left
    omega
  unfold scanFrame scanFrameCap
  change (scanSkip 2 bits).visits + (scanInterior (outputWidth m) m [] (scanSkip 2 bits).value).visits +
    (scanSkip (m+4) (scanInterior (outputWidth m) m [] (scanSkip 2 bits).value).value.2).visits + 3 ≤ _
  simp only [List.length_nil] at hi
  omega

end Grid.GreedyRun
