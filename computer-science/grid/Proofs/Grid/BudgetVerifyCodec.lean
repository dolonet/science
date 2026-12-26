import Grid.VerifierUniform
import Grid.OutputDecoder

/-! A self-delimiting binary format for box instances. A natural field
is a canonical little-endian word. Its digit tokens are (0, bit) and
its delimiter is (1, 1). The fields are dimension, side lengths, and
budget, followed by every truth bit in binary row order. -/
namespace Grid.BudgetVerify
open Finset MatchCost
open Pipeline (little little_budget splitOutput split_encoded)

def field (digits : List Bool) : List Bool :=
  encodeTokens (digits.map Token.digit ++ [.sign true])

def word (n : ℕ) : List Bool := field (budgetWord n)

/-- The divider-based log on the host avoids the unary recursion of the
legacy binary-size implementation. -/
def binaryWidth (n : ℕ) := if n = 0 then 0 else n.log2+1

theorem binaryWidth_eq (n : ℕ) : binaryWidth n = n.size := by
  by_cases hn : n = 0
  · subst n
    rfl
  · rw [binaryWidth,if_neg hn]
    exact le_antisymm (Nat.succ_le_of_lt (Nat.lt_size.mpr (Nat.log2_self_le hn)))
      (Nat.size_le.mpr ((Nat.log2_lt hn).mp (Nat.lt_succ_self _)))

def checkedDigits (n : ℕ) : List Bool :=
  (List.finRange (binaryWidth n)).map fun i => n.testBit i.val

theorem checkedDigits_eq (n : ℕ) : checkedDigits n = budgetWord n := by
  exact congrArg (fun w => (List.finRange w).map (fun i => n.testBit i.val)) (binaryWidth_eq n)

def readWord (bits : List Bool) : Option (List Bool × List Bool) := do
  let (digits,rest) ← splitOutput bits
  if digits = checkedDigits (little digits) then some (digits,rest) else none

theorem word_read (n : ℕ) (rest : List Bool) :
    readWord (word n ++ rest) = some (budgetWord n,rest) := by
  simp [readWord,word,field,split_encoded,little_budget,checkedDigits_eq]

theorem readWord_canonical {bits digits rest : List Bool}
    (h : readWord bits = some (digits,rest)) : digits = budgetWord (little digits) := by
  simp only [readWord,checkedDigits_eq] at h
  cases hs : splitOutput bits with
  | none => simp [hs] at h
  | some p =>
    obtain ⟨ds,rs⟩ := p
    rw [hs] at h
    change (if ds = budgetWord (little ds) then some (ds,rs) else none) = _ at h
    split at h
    · injection h with h
      cases h
      assumption
    · contradiction

private theorem split_exact {bits digits rest : List Bool}
    (h : splitOutput bits = some (digits,rest)) : bits = field digits ++ rest := by
  cases bits with
  | nil => simp [splitOutput] at h
  | cons flag bits =>
    cases bits with
    | nil => cases flag <;> simp [splitOutput] at h
    | cons b tail =>
      cases flag with
      | true =>
        cases b <;> simp [splitOutput] at h
        obtain ⟨rfl,rfl⟩ := h
        rfl
      | false =>
        cases hs : splitOutput tail with
        | none => simp [splitOutput,hs] at h
        | some p =>
          obtain ⟨ds,rs⟩ := p
          rw [splitOutput,hs] at h
          change some (b::ds,rs) = some (digits,rest) at h
          injection h with h
          cases h
          have ht := split_exact hs
          change false::b::tail = false::b::(field ds ++ rest)
          rw [ht]
termination_by bits.length

theorem readWord_exact {bits digits rest : List Bool} (hr : readWord bits = some (digits,rest)) :
    bits = field digits ++ rest := by
  apply split_exact
  cases hs : splitOutput bits with
  | none => simp [readWord,hs] at hr
  | some p =>
    obtain ⟨a,b⟩ := p
    simp only [readWord,checkedDigits_eq,hs] at hr
    change (if a = budgetWord (little a) then some (a,b) else none) = _ at hr
    split at hr
    · exact hr
    · contradiction

theorem field_length (digits : List Bool) : (field digits).length = 2*(digits.length+1) := by
  simp [field,encodeTokens_length]

theorem readWord_consumes {bits digits rest : List Bool} (h : readWord bits = some (digits,rest)) :
    bits.length = 2*(digits.length+1)+rest.length := by
  rw [readWord_exact h,List.length_append,field_length]

theorem numeral_bits (digits : List Bool) : (little digits).size ≤ digits.length := by
  apply Nat.size_le.mpr
  induction digits with
  | nil => decide
  | cons b digits ih =>
    have hb : b.toNat ≤ 1 := by cases b <;> decide
    simp only [little,List.length_cons,pow_succ]
    omega

def readSides : ℕ → List Bool → Option (List ℕ × List Bool)
  | 0, bits => some ([],bits)
  | d+1, bits => do
    let (a,bits) ← readWord bits
    let (as,rest) ← readSides d bits
    pure (little a :: as,rest)

def fields (sides : List ℕ) := sides.bind word

theorem sides_read (sides : List ℕ) (rest : List Bool) :
    readSides sides.length (fields sides ++ rest) = some (sides,rest) := by
  induction sides with
  | nil => rfl
  | cons a sides ih =>
    change readSides (sides.length+1) ((word a ++ fields sides) ++ rest) = _
    rw [List.append_assoc,readSides,word_read]
    change ((readSides sides.length (fields sides ++ rest)).bind
      (fun p => some (little (budgetWord a)::p.1,p.2))) = _
    rw [ih,little_budget]
    rfl

theorem sides_length {d : ℕ} {bits : List Bool} {s : List ℕ} {rest : List Bool}
    (h : readSides d bits = some (s,rest)) : s.length = d ∧ 2*d+rest.length ≤ bits.length := by
  induction d generalizing bits s rest with
  | zero =>
    simp [readSides] at h
    obtain ⟨rfl,rfl⟩ := h
    simp
  | succ d ih =>
    unfold readSides at h
    obtain ⟨⟨digits,tail⟩,hd,h⟩ := Option.bind_eq_some.mp h
    obtain ⟨⟨as,rs⟩,ha,h⟩ := Option.bind_eq_some.mp h
    change some (little digits :: as,rs) = some (s,rest) at h
    injection h with h
    cases h
    have hh := ih ha
    have hp := readWord_consumes hd
    exact ⟨by simp [hh.1],by omega⟩

def sideVector (s : List ℕ) (i : Fin s.length) : ℤ := s.get i

theorem volume_product (s : List ℕ) : volume (sideVector s) = s.prod := by
  induction s with
  | nil => simp [volume]
  | cons a s ih =>
    rw [Verifier.Loop.volume_step,List.prod_cons]
    have h : sideVector (a::s) ∘ Fin.succ = sideVector s := by funext i; rfl
    rw [h,ih]
    simp [sideVector]

structure Box where
  sides : List ℕ
  budget : List Bool
  rows : List Bool
  positive : ∀ a ∈ sides, 0 < a
  total : rows.length = 2^sides.prod

def Box.h (x : Box) := sideVector x.sides

theorem Box.sides_positive (x : Box) : ∀ i, 1 ≤ x.h i := by
  intro i
  have ha := x.positive _ (List.get_mem _ _ i.isLt)
  unfold Box.h sideVector
  exact_mod_cast (show 1 ≤ x.sides.get i from ha)

theorem Box.volume_eq (x : Box) : volume x.h = x.sides.prod :=
  volume_product _

private theorem prod_positive (s : List ℕ) (h : ∀ a ∈ s, 0 < a) : 0 < s.prod := by
  induction s with
  | nil => decide
  | cons a s ih =>
    rw [List.prod_cons]
    exact Nat.mul_pos (h a (List.mem_cons_self ..)) (ih (fun u hu => h u (List.mem_cons_of_mem _ hu)))

theorem Box.width_pos (x : Box) : 0 < x.sides.prod :=
  prod_positive _ x.positive

def checkBox (sides : List ℕ) (budget rows : List Bool) : Option Box :=
  let n := binaryWidth rows.length-1
  if ht : rows.length = 2^n then
    if hs : sides.prod = n ∧ ∀ a ∈ sides, 0 < a then
      some ⟨sides,budget,rows,hs.2,by rw [hs.1]; exact ht⟩
    else none
  else none

theorem checkBox_eq (sides : List ℕ) (budget rows : List Bool)
    (hp : ∀ a ∈ sides, 0 < a) (ht : rows.length = 2^sides.prod) :
    checkBox sides budget rows = some ⟨sides,budget,rows,hp,ht⟩ := by
  have hn : binaryWidth rows.length-1 = sides.prod := by rw [binaryWidth_eq,ht,Nat.size_pow]; omega
  simp only [checkBox,hn,dif_pos ht]
  split
  · rfl
  · exact False.elim (by apply_assumption; exact ⟨trivial,hp⟩)

def readRect (bits : List Bool) : Option Box := do
  let (digits,tail) ← readWord bits
  let d := little digits
  if d ≤ tail.length then
    let (sides,tail) ← readSides d tail
    let (budget,rows) ← readWord tail
    checkBox sides budget rows
  else none

def printRect (sides : List ℕ) (budget : ℕ) (rows : List Bool) : List Bool :=
  word sides.length ++ (fields sides ++ (word budget ++ rows))

theorem rect_roundtrip (sides : List ℕ) (budget : ℕ) (rows : List Bool)
    (hp : ∀ a ∈ sides, 0 < a) (ht : rows.length = 2^sides.prod) :
    readRect (printRect sides budget rows) = some ⟨sides,budgetWord budget,rows,hp,ht⟩ := by
  have h := sides_length (sides_read sides (word budget ++ rows))
  have hl : sides.length ≤ (fields sides ++ (word budget ++ rows)).length := by omega
  unfold readRect printRect
  rw [word_read]
  change (if little (budgetWord sides.length) ≤ (fields sides ++ (word budget ++ rows)).length
    then (readSides (little (budgetWord sides.length)) (fields sides ++ (word budget ++ rows))).bind
      (fun p => (readWord p.2).bind (fun v => checkBox p.1 v.1 v.2))
    else none) = _
  rw [little_budget,if_pos hl,sides_read]
  change (readWord (word budget ++ rows)).bind _ = _
  rw [word_read]
  exact checkBox_eq _ _ _ hp ht

/-- The guarded row reduction already prints the budget and table. Its
implicit side length is accepted only when the table has a positive
power-of-two length and that inferred side is positive. -/
def readRow (bits : List Bool) : Option Box := do
  let (budget,rows) ← readWord bits
  checkBox [binaryWidth rows.length-1] budget rows

theorem row_roundtrip (rows : List Bool) (budget n : ℕ)
    (hn : 0 < n) (ht : rows.length = 2^n) :
    readRow (printInstance (rows,budget)) =
      some ⟨[n],budgetWord budget,rows,by simpa using hn,by simpa using ht⟩ := by
  have he : binaryWidth rows.length-1 = n := by rw [binaryWidth_eq,ht,Nat.size_pow]; omega
  change (readWord (word budget ++ rows)).bind _ = _
  rw [word_read]
  change checkBox [binaryWidth rows.length-1] (budgetWord budget) rows = _
  rw [he]
  exact checkBox_eq [n] (budgetWord budget) rows (by simpa using hn) (by simpa using ht)

end Grid.BudgetVerify
