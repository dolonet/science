import Grid.CookCostDivide

/-! The matching input format can be written and read while addresses
remain binary words. Its parser shift is one Boolean-cell write. -/
namespace Grid.Pipeline.Binary
open Complexity.ThreeSAT Complexity.CookTableau MatchCost

theorem value_bits (n : ℕ) : value n.bits = n := by
  induction n using Nat.binaryRec' with
  | z => simp
  | f b n hn ih =>
    rw [Nat.bits_append_bit n b hn,value_cons,ih]
    cases b
    · change 0+2*n = n+n
      omega
    · change 1+2*n = (n+n)+1
      omega

theorem tail_value (w : List Bool) : value w.tail = value w/2 := by
  cases w with
  | nil => rfl
  | cons b bs =>
    have h := toNat_bound b
    change value bs = (b.toNat+2*value bs)/2
    omega

theorem head_value (w : List Bool) : w.headD false = decide (value w%2 = 1) := by
  cases w with
  | nil => rfl
  | cons b bs =>
    cases b <;> simp [value_cons]

def writePrefix : ℕ → List Bool → List Token → Scan (List Token)
  | 0, _, rest => ⟨rest,1⟩
  | k+1, word, rest =>
    let next := writePrefix k word.tail (.digit (word.headD false) :: rest)
    ⟨next.value,next.visits+3⟩

@[simp] theorem writePrefix_value (k : ℕ) (word : List Bool) (rest : List Token) :
    (writePrefix k word rest).value = prefixDigits k (value word) rest := by
  induction k generalizing word rest with
  | zero => rfl
  | succ k ih =>
    rw [writePrefix,prefixDigits]
    dsimp only
    rw [ih,head_value,tail_value]

theorem writePrefix_visits (k : ℕ) (word : List Bool) (rest : List Token) :
    (writePrefix k word rest).visits = 3*k+1 := by
  induction k generalizing word rest with
  | zero => rfl
  | succ k ih => simp only [writePrefix,ih]; omega

abbrev WordLit := List Bool × Bool
abbrev WordClause := WordLit × WordLit × WordLit

def asRaw (l : WordLit) : RawLiteral := (value l.1,l.2)

def wordLit (l : Literal n) : WordLit := (l.1.val.bits,l.2)

def wordClause (c : Clause n) : WordClause := (wordLit c.1,wordLit c.2.1,wordLit c.2.2)

def writeLiteral (w : ℕ) (l : WordLit) (rest : List Token) : Scan (List Token) :=
  let step := writePrefix w l.1 (.sign l.2 :: rest)
  ⟨step.value,step.visits+1⟩

theorem writeLiteral_value (l : Literal n) (rest : List Token) :
    (writeLiteral (n.size+1) (wordLit l) rest).value = putLit l rest := by
  simp [writeLiteral,wordLit,value_bits,putLit]

theorem writeLiteral_visits (w : ℕ) (l : WordLit) (rest : List Token) :
    (writeLiteral w l rest).visits = 3*w+2 := by
  simp [writeLiteral,writePrefix_visits,Nat.add_assoc]

def writeWords (w : ℕ) : List WordClause → Scan (List Token)
  | [] => ⟨[],1⟩
  | c :: tail =>
    let rest := writeWords w tail
    let third := writeLiteral w c.2.2 rest.value
    let second := writeLiteral w c.2.1 third.value
    let first := writeLiteral w c.1 second.value
    ⟨first.value,rest.visits+third.visits+second.visits+first.visits+1⟩

theorem writeWords_value (cs : List (Clause n)) :
    (writeWords (n.size+1) (cs.map wordClause)).value = putAll cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp [writeWords,wordClause,writeLiteral_value,putAll,ih]

theorem writeWords_visits (w : ℕ) (cs : List WordClause) :
    (writeWords w cs).visits = cs.length*(9*w+7)+1 := by
  induction cs with
  | nil => simp [writeWords]
  | cons c cs ih =>
    simp only [writeWords,writeLiteral_visits,ih,List.length_cons,Nat.succ_mul]
    omega

def readWords : List Token → List Bool → Bool → Scan (Option (List WordLit))
  | [], _, pending => ⟨if pending then none else some [],1⟩
  | .digit b :: xs, word, _ =>
    let next := readWords xs (b :: word) true
    ⟨next.value,next.visits+3⟩
  | .sign b :: xs, word, _ =>
    let next := readWords xs [] false
    ⟨next.value.map ((word,b) :: ·),next.visits+3⟩

theorem readWords_value (xs : List Token) (word : List Bool) (pending : Bool) :
    (readWords xs word pending).value.map (List.map asRaw) =
      readLiterals xs (value word) pending := by
  induction xs generalizing word pending with
  | nil => cases pending <;> rfl
  | cons x xs ih =>
    cases x with
    | digit b =>
      rw [readWords,readLiterals]
      dsimp only
      rw [ih,value_cons,Nat.add_comm]
    | sign b =>
      have h := ih [] false
      rw [value_nil] at h
      rw [readWords,readLiterals,← h]
      dsimp only
      cases (readWords xs [] false).value <;> rfl

theorem readWords_visits (xs : List Token) (word : List Bool) (pending : Bool) :
    (readWords xs word pending).visits = 3*xs.length+1 := by
  induction xs generalizing word pending with
  | nil => rfl
  | cons x xs ih =>
    cases x <;> simp only [readWords,ih,List.length_cons] <;> omega

theorem receives_address_words (out : ClauseStream) :
    (readWords (writeWords (out.variableCount.size+1) (out.clauses.map wordClause)).value
      [] false).value.map (List.map asRaw) = some (flatten (out.clauses.map eraseClause)) := by
  rw [readWords_value,writeWords_value,value_nil,put_all_read]

end Grid.Pipeline.Binary
