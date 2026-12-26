import Grid.BudgetRunDecode

/-! The three edge cases compare only word registers and, for a clause
edge, one fetched block of three literals. -/
namespace Grid.BudgetRun
open MatchCost Pipeline.Binary Complexity.CookTableau Complexity.ThreeSAT ThreeMatching Finset

def ringStepRaw (k : ℕ) (take : Bool) (j : ℕ) : ℕ :=
  if take then if j = k then 0 else j+1 else j

def bitRingStep (k : List Bool) (take : Bool) (j : List Bool) : Scan (List Bool) :=
  if take then
    let atEnd := equal j k
    if atEnd.value then ⟨[],atEnd.visits+2⟩
    else
      let step := add true j []
      ⟨step.value,atEnd.visits+step.visits+2⟩
  else ⟨j,1⟩

@[simp] theorem bitRingStep_value (k : List Bool) (take : Bool) (j : List Bool) :
    value (bitRingStep k take j).value = ringStepRaw (value k) take (value j) := by
  cases take
  · rfl
  · by_cases h : value j = value k <;> simp [bitRingStep,ringStepRaw,equal_value,h,add_value]

def clauseHas (x : RawLiteral) (c : RawClause) : Prop :=
  x = c.1 ∨ x = c.2.1 ∨ x = c.2.2

def bitClauseHas (word : List Bool) (sign : Bool) (c : WordClause) : Scan Bool :=
  let a := equal word c.1.1
  let b := equal word c.2.1.1
  let d := equal word c.2.2.1
  ⟨(a.value && (sign == c.1.2)) || (b.value && (sign == c.2.1.2)) || (d.value && (sign == c.2.2.2)),
    a.visits+b.visits+d.visits+8⟩

theorem bitClauseHas_true (word : List Bool) (sign : Bool) (c : WordClause) :
    (bitClauseHas word sign c).value = true ↔ clauseHas (value word,sign) (rawWordClause c) := by
  simp only [bitClauseHas,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,equal_value,decide_eq_true_eq,
    clauseHas,rawWordClause,asRaw,Prod.mk.injEq]
  tauto

def rawAllowed (k : ℕ) (cs : List RawClause) (a b : (ℕ × ℕ) ⊕ (ℕ ⊕ ℕ))
    (c : (ℕ × ℕ) × Bool) : Prop :=
  match a,b with
  | .inl p,.inl q =>
    p.1 = q.1 ∧ p.1 = c.1.1 ∧ p.2 = c.1.2 ∧ q.2 = ringStepRaw k (!c.2) p.2
  | .inr (.inl j),.inr (.inl j') =>
    j = j' ∧ j = c.1.2 ∧ ∃ row, cs.get? j = some row ∧ clauseHas (c.1.1,c.2) row
  | .inr (.inr j),.inr (.inr j') => j = j'
  | _,_ => False

def bitEdgeAllowed (E : EdgeMetadata) (cs : List WordClause) (a b : BitSide) (c : BitToken) :
    Scan Bool :=
  match a,b with
  | .inl p,.inl q =>
    let step := bitRingStep E.clauseCount (!c.2) p.2
    let x := equal p.1 q.1
    let y := equal p.1 c.1.1
    let z := equal p.2 c.1.2
    let t := equal q.2 step.value
    ⟨x.value && y.value && z.value && t.value,step.visits+x.visits+y.visits+z.visits+t.visits+5⟩
  | .inr (.inl j),.inr (.inl j') =>
    let row := readBinaryIndex cs j
    match row.value with
    | none => ⟨false,row.visits+2⟩
    | some row' =>
      let x := equal j j'
      let y := equal j c.1.2
      let z := bitClauseHas c.1.1 c.2 row'
      ⟨x.value && y.value && z.value,row.visits+x.visits+y.visits+z.visits+4⟩
  | .inr (.inr j),.inr (.inr j') => equal j j'
  | _,_ => ⟨false,1⟩

theorem bitEdgeAllowed_true (E : EdgeMetadata) (cs : List WordClause) (a b : BitSide) (c : BitToken) :
    (bitEdgeAllowed E cs a b c).value = true ↔
      rawAllowed (value E.clauseCount) (cs.map rawWordClause) (eraseBitSide a) (eraseBitSide b) (eraseBitToken c) := by
  rcases a with p|j|j <;> rcases b with q|j'|j' <;>
    simp only [bitEdgeAllowed,eraseBitSide,eraseBitPort,eraseBitToken,rawAllowed,Bool.false_eq_true,
      Bool.and_eq_true,equal_value,decide_eq_true_eq,bitRingStep_value,false_iff,
      and_assoc,readBinaryIndex_value,List.get?_map]
  cases h : cs.get? (value j) <;> simp [h,bitClauseHas_true,and_assoc]

def bitTrial (E : EdgeMetadata) (cs : List WordClause) (x y z : List Bool) : Scan Bool :=
  let a := bitSide E x
  let b := bitSide E y
  let c := bitToken E z
  let t := match a.value,b.value,c.value with
    | some a',some b',some c' => bitEdgeAllowed E cs a' b' c'
    | _,_,_ => ⟨false,1⟩
  ⟨t.value,a.visits+b.visits+c.visits+t.visits+4⟩

theorem bitTrial_true (E : EdgeMetadata) (cs : List WordClause) (x y z : List Bool) :
    (bitTrial E cs x y z).value = true ↔
      ∃ a b c, (bitSide E x).value.map eraseBitSide = some a ∧
        (bitSide E y).value.map eraseBitSide = some b ∧
        (bitToken E z).value.map eraseBitToken = some c ∧ rawAllowed (value E.clauseCount) (cs.map rawWordClause) a b c := by
  unfold bitTrial
  dsimp only
  cases (bitSide E x).value <;> cases (bitSide E y).value <;> cases (bitToken E z).value <;>
    simp [bitEdgeAllowed_true]

end Grid.BudgetRun
