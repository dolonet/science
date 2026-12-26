import Grid.CookBitSignedRunWords

/-! The two signed record loops consume an input list from left to right
and advance a binary register. Each record copies its six finite fields. -/
namespace Grid.Pipeline.Binary
open Complexity.CookTableau Complexity.Stream

def wordFile (m k j a b c : List Bool) : WordFile
  | .m => m
  | .k => k
  | .j => j
  | .a => a
  | .b => b
  | .c => c

@[simp] theorem wordFile_forget (m k j a b c : List Bool) :
    forgetFile (wordFile m k j a b c) = load (value m) (value k) (value j)
      (value a) (value b) (value c) := by
  funext r
  cases r <;> rfl

def copySignedRecord (tag : Tag) (m k j a b c : List Bool) : Scan WordRecord :=
  let m' := signedCopyWord m
  let k' := signedCopyWord k
  let j' := signedCopyWord j
  let a' := signedCopyWord a
  let b' := signedCopyWord b
  let c' := signedCopyWord c
  ⟨(tag,wordFile m'.value k'.value j'.value a'.value b'.value c'.value),
    m'.visits+k'.visits+j'.visits+a'.visits+b'.visits+c'.visits+7⟩

@[simp] theorem copySignedRecord_value (tag : Tag) (m k j a b c : List Bool) :
    (copySignedRecord tag m k j a b c).value = (tag,wordFile m k j a b c) := by
  simp [copySignedRecord]

theorem copySignedRecord_bounds (tag : Tag) {m k j a b c : List Bool} {B : ℕ}
    (hm : m.length ≤ B) (hk : k.length ≤ B) (hj : j.length ≤ B)
    (ha : a.length ≤ B) (hb : b.length ≤ B) (hc : c.length ≤ B) :
    (copySignedRecord tag m k j a b c).visits ≤ 18*B+13 ∧
      ∀ r, ((copySignedRecord tag m k j a b c).value.2 r).length ≤ B := by
  constructor
  · simp only [copySignedRecord,signedCopyWord_cost]; omega
  · intro r
    rw [copySignedRecord_value]
    cases r <;> assumption

def numberedSignedRecords (f : α → List Bool → Scan WordRecord) :
    List α → List Bool → Scan (List WordRecord)
  | [], _ => ⟨[],1⟩
  | x::xs, j =>
    let head := f x j
    let j' := add true j []
    let tail := numberedSignedRecords f xs j'.value
    ⟨head.value::tail.value,head.visits+j'.visits+tail.visits+3⟩

theorem numberedSignedRecords_length (f : α → List Bool → Scan WordRecord)
    (xs : List α) (j : List Bool) : (numberedSignedRecords f xs j).value.length = xs.length := by
  induction xs generalizing j with
  | nil => rfl
  | cons _ xs ih => simp [numberedSignedRecords,ih]

theorem numberedSignedRecords_values (f : α → List Bool → Scan WordRecord)
    (g : α → ℕ → Record)
    (hf : ∀ x j, forgetRecord (f x j).value = g x (value j))
    (xs : List α) (j : List Bool) :
    (numberedSignedRecords f xs j).value.map forgetRecord =
      (List.finRange xs.length).map (fun i => g (xs.get i) (value j+i.val)) := by
  induction xs generalizing j with
  | nil => rfl
  | cons x xs ih =>
    simp only [numberedSignedRecords,List.map_cons,hf,List.length_cons,List.finRange_succ_eq_map,
      List.map_map,Function.comp_def,ih,add_value,value_nil,Bool.toNat_true,Nat.add_zero,
      List.get_cons_zero,Fin.val_zero,Nat.add_zero,List.get_cons_succ,Fin.val_succ]
    congr 1
    congr 1
    funext i
    congr 1
    omega

theorem numberedSignedRecords_bounds (f : α → List Bool → Scan WordRecord)
    (xs : List α) (j : List Bool) {B : ℕ} (hj : j.length+xs.length ≤ B)
    (hf : ∀ x ∈ xs, ∀ i : List Bool, i.length ≤ B →
      (f x i).visits ≤ 18*B+13 ∧ ∀ r, ((f x i).value.2 r).length ≤ B) :
    (numberedSignedRecords f xs j).visits ≤ xs.length*(28*B+18)+1 ∧
      ∀ a ∈ (numberedSignedRecords f xs j).value, ∀ r, (a.2 r).length ≤ B := by
  induction xs generalizing j with
  | nil => simp [numberedSignedRecords]
  | cons x xs ih =>
    have hh := hf x (List.mem_cons_self _ _) j (by simp only [List.length_cons] at hj; omega)
    have hlen := add_length true j []
    have hinc := add_visits true j []
    simp only [List.length_nil,Nat.max_zero,Nat.add_zero] at hlen hinc
    have ht := ih (add true j []).value
      (by simp only [List.length_cons] at hj; omega)
      (fun z hz => hf z (List.mem_cons_of_mem _ hz))
    constructor
    · simp only [numberedSignedRecords,List.length_cons,Nat.succ_eq_add_one,Nat.add_mul,one_mul]
      simp only [List.length_cons] at hj
      omega
    · intro a ha r
      change a ∈ (f x j).value :: (numberedSignedRecords f xs (add true j []).value).value at ha
      rcases List.mem_cons.mp ha with he|he
      · rw [he]
        exact hh.2 r
      · exact ht.2 a he r

def wordGuard (m k : List Bool) (_ : Unit) (j : List Bool) : Scan WordRecord :=
  copySignedRecord .guard m k j [] [] []

def wordClauseRecord (m k : List Bool) (x : WordClause) (j : List Bool) : Scan WordRecord :=
  copySignedRecord (.clause x.1.2 x.2.1.2 x.2.2.2) m k j x.1.1 x.2.1.1 x.2.2.1

def rawGuard (m k : ℕ) (_ : Unit) (j : ℕ) : Record :=
  (.guard,load m k j 0 0 0)

def rawSignedClause (m k : ℕ) (c : MatchCost.RawClause) (j : ℕ) : Record :=
  (.clause c.1.2 c.2.1.2 c.2.2.2,load m k j c.1.1 c.2.1.1 c.2.2.1)

@[simp] theorem wordGuard_value (m k j : List Bool) (u : Unit) :
    forgetRecord (wordGuard m k u j).value = rawGuard (value m) (value k) u (value j) := by
  simp [wordGuard,rawGuard,forgetRecord]

@[simp] theorem wordClauseRecord_value (m k : List Bool) (x : WordClause) (j : List Bool) :
    forgetRecord (wordClauseRecord m k x j).value =
      rawSignedClause (value m) (value k) (rawWordClause x) (value j) := by
  simp [wordClauseRecord,rawSignedClause,forgetRecord,rawWordClause,asRaw]

theorem finRange_values (n : ℕ) : (List.finRange n).map Fin.val = List.range n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.finRange_succ_eq_map,List.range_succ_eq_map,← ih]
    simp only [List.map_cons,List.map_map,Function.comp_def,Fin.val_zero,Fin.val_succ,Nat.succ_eq_add_one]

theorem wordGuards_value (g : ℕ) (m k : List Bool) :
    (numberedSignedRecords (wordGuard m k) (List.replicate g ()) []).value.map forgetRecord =
      (List.range g).map (fun j => (.guard,load (value m) (value k) j 0 0 0)) := by
  rw [numberedSignedRecords_values (wordGuard m k) (rawGuard (value m) (value k)) (fun u j => wordGuard_value m k j u)]
  simp only [List.length_replicate,List.get_replicate,value_nil,Nat.zero_add,rawGuard]
  change List.map ((fun j => (Tag.guard,load (value m) (value k) j 0 0 0)) ∘ Fin.val) _ = _
  rw [← List.map_map,finRange_values,List.length_replicate]

end Grid.Pipeline.Binary
