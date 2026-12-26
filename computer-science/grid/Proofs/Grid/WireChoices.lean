import Grid.WireExecute

/-! A choice has two tag bits and one fixed-width cursor. The reader
always produces a legal letter. Truncation or an out-of-range index
can only select another legal letter. -/
namespace Grid.Physical.Wire
open Finset Succinct SuccinctCost Scan
open ScanDigits (SignedRow signedSum)
variable {d B : ℕ} {n : Fin d → ℤ}
variable {X : Finset (Point (Fin d))} {l : List (Raw (Fin d) B)}
variable {D : Tape X l} {k i j : ℕ}
variable {E : Tape (screen n) l}
variable {b : Engine}
variable {F : Book D}
open ScanDigits (encode decode encode_length decode_encode)

def digits (X : Finset (Point (Fin d))) := (2*X.card+2).size
def span (X : Finset (Point (Fin d))) := digits X + 2

def writeChoice (X : Finset (Point (Fin d))) : IndexedChoice X → List Bool
  | none => false :: false :: encode (digits X) 0
  | some (s,v) => true :: s :: encode (digits X) v.val

def readChoice (X : Finset (Point (Fin d))) (s : List Bool) : IndexedChoice X :=
  match s with
  | true :: b :: t =>
    let x := decode (t.take (digits X))
    if h : x < 2*X.card then some (b,⟨x,h⟩) else none
  | _ => none

theorem choice_length (v : IndexedChoice X) : (writeChoice X v).length = span X := by
  rcases v with _|⟨_,_⟩ <;> simp [writeChoice,span,encode_length]

theorem choice_read (v : IndexedChoice X) (s : List Bool) :
    readChoice X (writeChoice X v ++ s) = v := by
  rcases v with _|⟨b,v⟩
  · rfl
  · have hh : v.val < 2^digits X :=
      v.isLt.trans_le ((Nat.le_add_right _ _).trans (Nat.lt_size_self _).le)
    have ht := List.take_left (encode (digits X) v.val) s
    rw [encode_length] at ht
    simp [writeChoice,readChoice,ht,decode_encode hh,v.isLt]

def packChoices (X : Finset (Point (Fin d))) (cs : List (IndexedChoice X)) :=
  cs.bind (writeChoice X)

theorem pack_length (cs : List (IndexedChoice X)) :
    (packChoices X cs).length = span X * cs.length := by
  induction cs with
  | nil => simp [packChoices]
  | cons a cs ih =>
    rw [packChoices,List.cons_bind,List.length_append,choice_length,List.length_cons,Nat.mul_succ]
    rw [packChoices] at ih
    rw [ih,add_comm]

def walkBits (w : IndexedWalkChecks X) :
    ℕ → WalkRegisters X → List Bool → WalkRegisters X × List Bool
  | 0,t,s => (t,s)
  | j+1,t,s => walkBits w j (w.feed t (readChoice X s)) (s.drop (span X))

theorem walkBits_sound (w : IndexedWalkChecks X) (k : ℕ) (t : WalkRegisters X) (s : List Bool) :
    ∃ cs : List (IndexedChoice X), cs.length = k ∧
      walkBits w k t s = (w.run t cs,s.drop (span X*k)) := by
  induction k generalizing t s with
  | zero => exact ⟨[],rfl,by simp [walkBits,IndexedWalkChecks.run]⟩
  | succ k ih =>
    obtain ⟨cs,hc,h⟩ := ih (w.feed t (readChoice X s)) (s.drop (span X))
    refine ⟨readChoice X s::cs,by simp [hc],?_⟩
    rw [walkBits,h,List.drop_drop,Nat.mul_succ]
    rfl

theorem walkBits_complete (w : IndexedWalkChecks X) (t : WalkRegisters X)
    (cs : List (IndexedChoice X)) (s : List Bool) :
    walkBits w cs.length t (packChoices X cs ++ s) = (w.run t cs,s) := by
  induction cs generalizing t with
  | nil => rfl
  | cons a cs ih =>
    have he := List.drop_left (writeChoice X a) (packChoices X cs ++ s)
    rw [choice_length] at he
    rw [show packChoices X (a::cs) = writeChoice X a ++ packChoices X cs from rfl,
      List.append_assoc,List.length_cons,walkBits,choice_read,he,ih]
    rfl

end Grid.Physical.Wire
