import Grid.FetchTargets

/-! A port with no geometric parameters. The runtime sees exactly
the bits and four counters from the header. The proof fields are
range invariants and supply no addresses. -/
namespace Grid.Physical.Direct
open Finset Succinct SuccinctCost Scan
open ScanDigits (SignedRow signedSum)
open Dispatch (Tree)
variable {d B m t i j k : ℕ} {n : Fin d → ℤ}
variable {X : Finset (Point (Fin d))} {l : List (Raw (Fin d) B)}
variable {D : Tape X l} {F : Book D}
variable {E : Tape (screen n) l}

def lengthAt (s : List Bool) (z : Option ℕ) (u : Side) :=
  match z with
  | none => 0
  | some i => ((BookTape.readSignLength s i u).map ScanDigits.Access.value).getD 0

def numberAt (s : List Bool) (z : Option ℕ) (u : Side) (j : ℕ) :=
  match z with
  | none => 0
  | some i => ((BookTape.readRef s i u j).map ScanDigits.Access.value).getD 0

structure Input (B d m t : ℕ) where
  bits : List Bool
  cells : m ≤ B
  terms : t ≤ B
  lengths : ∀ r : Fin t, ∀ u, lengthAt bits (some r.val) u ≤ B
  valid : ∀ r : Fin t, ∀ u j, j < lengthAt bits (some r.val) u →
    numberAt bits (some r.val) u j < m

def feed (P : Wire.Port F) : Input B d X.card l.length where
  bits := P.bits
  cells := D.listing.cells
  terms := D.listing.terms
  lengths i u := by
    simp only [lengthAt,P.valid,BookTape.book_sign_length]; exact F.length i u
  valid i u j hj := by
    simp only [lengthAt,P.valid,BookTape.book_sign_length] at hj
    change j < (F.row i u).length at hj
    have H := BookTape.book_ref F i u ⟨j,hj⟩
    dsimp only at H
    simp only [numberAt,P.valid,H]
    exact ((F.row i u).get _).isLt

def Input.len (A : Input B d m t) (z : Option (Fin t)) (u : Side) :=
  lengthAt A.bits (z.map Fin.val) u

theorem Input.bound (A : Input B d m t) (z : Option (Fin t)) (u : Side) :
    A.len z u ≤ B := by
  cases z with
  | none => exact Nat.zero_le _
  | some i => exact A.lengths i u

def Input.addr (A : Input B d m t) (z : Option (Fin t)) (u : Side) (j : Fin (A.len z u)) :
    Fin m :=
  ⟨numberAt A.bits (z.map Fin.val) u j.val,by
    cases z with
    | none => exact False.elim (Nat.not_lt_zero _ j.isLt)
    | some i => exact A.valid i u _ j.isLt⟩

def rowOK (A : Input B d m t) (i : Fin t) :=
  (Dispatch.validRows (numberAt A.bits (some i.val) .pos) (numberAt A.bits (some i.val) .neg)
    (A.len (some i) .neg) 0 (A.len (some i) .pos) true 2).value

theorem rowOK_eq (P : Wire.Port F) (i : Fin l.length) :
    rowOK (feed P) i = Wire.validTerm P i := (Dispatch.testRow_spec P i).1

def sizes (bits : List Bool) := (BookTape.readLayout bits).1

def Legal (bits : List Bool) : Prop :=
  let h := sizes bits
  h.cells ≤ h.bound ∧ h.terms ≤ h.bound ∧
  (∀ r : Fin h.terms, ∀ u, lengthAt bits (some r.val) u ≤ h.bound) ∧
  (∀ r : Fin h.terms, ∀ u j, j < lengthAt bits (some r.val) u →
    numberAt bits (some r.val) u j < h.cells)

theorem legal (P : Wire.Port F) : Legal P.bits := by
  unfold Legal sizes
  rw [Fetch.read_header P]
  exact ⟨D.listing.cells,D.listing.terms,(feed P).lengths,(feed P).valid⟩

def read (bits : List Bool) (h : Legal bits) :
    Input (sizes bits).bound (sizes bits).dimension (sizes bits).cells (sizes bits).terms :=
  ⟨bits,h.1,h.2.1,h.2.2.1,h.2.2.2⟩

end Grid.Physical.Direct
