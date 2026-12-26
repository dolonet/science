import Grid.FlowLetters
import Grid.BookTapeQuery
import Grid.BookTapeSpace

/-! A channel carries only a read-only list of bits. The proof field
links a legal input to its meaning. Physical references are fetched
one occurrence at a time. Neither an entire sign list nor a table of
row starting positions is decoded. -/
namespace Grid.Physical.Wire
open Finset Succinct SuccinctCost Scan
open ScanDigits (SignedRow signedSum)
variable {d B : ℕ} {n : Fin d → ℤ}
variable {X : Finset (Point (Fin d))} {l : List (Raw (Fin d) B)}
variable {D : Tape X l} {k i j : ℕ}
variable {E : Tape (screen n) l}
variable {b : Engine}
variable {F : Book D}

open BookTape

structure Port (F : Book D) where
  bits : List Bool
  valid : bits = bookTape F

def readLen (P : Port F) (z : Option (RawIndex l)) (s : Side) :=
  match z with
  | none => 0
  | some i => ((readSignLength P.bits i.val.val s).map ScanDigits.Access.value).getD 0

theorem readLen_eq (P : Port F) (z : Option (RawIndex l)) (s : Side) :
    readLen P z s = (F.list z s).length := by
  cases z with
  | none => rfl
  | some i => simp only [readLen,P.valid,book_sign_length]; rfl

def readVal (P : Port F) (z : Option (RawIndex l)) (s : Side) (j : ℕ) :=
  match z with
  | none => 0
  | some i => ((readRef P.bits i.val.val s j).map ScanDigits.Access.value).getD 0

theorem readVal_eq (P : Port F) (z : Option (RawIndex l)) (s : Side) (j : ℕ)
    (hj : j < (F.list z s).length) :
    readVal P z s j = ((F.list z s).get ⟨j,hj⟩).val := by
  cases z with
  | none => contradiction
  | some t =>
    have hh := book_ref F t.val s ⟨j,hj⟩
    simp only [readVal,P.valid]
    dsimp only at hh
    rw [hh]
    rfl

def address (P : Port F) (z : Option (RawIndex l)) (s : Side)
    (j : Fin (readLen P z s)) : Fin X.card :=
  ⟨readVal P z s j.val, by
    have hh := readVal_eq P z s j.val (by rw [← readLen_eq P]; exact j.isLt)
    rw [hh]; exact Fin.isLt _⟩

def each (P : Port F) (z : Option (RawIndex l)) (s : Side)
    (p : Fin X.card → Plan X B i) : Plan X B (i+1) :=
  .all ((readLen_eq P z s).trans_le (F.length_bound z s))
    (fun j => p (address P z s j))

theorem each_eq (P : Port F) (z : Option (RawIndex l)) (s : Side)
    (p : Fin X.card → Plan X B i) :
    each P z s p = .all (F.length_bound z s) (fun j => p ((F.list z s).get j)) := by
  have aux (m : ℕ) (h : m = (F.list z s).length) (g : Fin m → Fin X.card)
      (hg : ∀ j, (g j).val = readVal P z s j.val) :
      Plan.all (h.trans_le (F.length_bound z s)) (fun j => p (g j)) =
        .all (F.length_bound z s) (fun j => p ((F.list z s).get j)) := by
    subst m
    have he : g = (F.list z s).get := by
      funext j
      exact Fin.ext ((hg j).trans (readVal_eq P z s _ j.isLt))
    rw [he]
  exact aux _ (readLen_eq P z s) (address P z s) (fun _ => rfl)

def answer (P : Port F) : {i : ℕ} → Plan X B i → Bool
  | _, .bit v => v
  | _, .same a c _ =>
      ((compareBookInput (d:=d) P.bits a c).map ScanDigits.Comparison.equal).getD false
  | _, .flip p => !answer P p
  | _, .both p q => answer P p && answer P q
  | _, .all _ p => rangeAll _ (fun j => answer P (p j))
  | _, .lift _ p => answer P p

theorem answer_eq (P : Port F) (p : Plan X B i) : answer P p = p.answer D := by
  induction p <;> simp only [answer,Plan.answer,P.valid,compareBookInput_spec, *]
  rfl

end Grid.Physical.Wire
