import Grid.FetchNode

/-! Reload the instruction indicated by a control stack. We charge
one field request for a sign length and one for a reference. -/
namespace Grid.Physical.Fetch
open Finset Succinct SuccinctCost Scan
open ScanDigits (SignedRow signedSum)
variable {d B : ℕ} {n : Fin d → ℤ}
variable {X : Finset (Point (Fin d))} {l : List (Raw (Fin d) B)}
variable {D : Tape X l} {k i j : ℕ}
variable {E : Tape (screen n) l}
variable {b : Engine}
variable {F : Book D}
open Wire Dispatch

def child (P : Port F) : Node X l → Mark B → Meter (Option (Node X l))
  | .flip p,.neg => ⟨some p,0⟩
  | .fork _ p _,.left _ => ⟨some p,0⟩
  | .fork _ _ q,.right .. => ⟨some q,0⟩
  | .many (m:=m) _ _ p,.tick _ _ k =>
    if h : k.val < m then ⟨some (p ⟨k.val,h⟩),0⟩ else ⟨none,0⟩
  | .terms a _ p,.tick _ _ k =>
    if h : k.val < l.length then
      let q := branch P a p ⟨k.val,h⟩
      ⟨some q.value,q.reads⟩
    else ⟨none,0⟩
  | .side z s p,.tick _ _ k =>
    if h : k.val < readLen P z s then ⟨some (p (address P z s ⟨k.val,h⟩)),2⟩
    else ⟨none,1⟩
  | _,_ => ⟨none,0⟩

theorem child_step (P : Port F) (a : Node X l) (v : Mark B) :
    (child P a v).value.map (code P) = down (code P a) v ∧
      (child P a v).reads ≤ accesses B := by
  have two : 2 ≤ accesses B := Nat.le_add_right ..
  cases a <;> cases v <;> try exact ⟨rfl,Nat.zero_le _⟩
  · simp only [child,code,down]
    split <;> exact ⟨rfl,Nat.zero_le _⟩
  · simp only [child,code,down]
    split
    · exact ⟨congrArg some (branch_spec _ _ _ _).1,(branch_spec _ _ _ _).2⟩
    exact ⟨rfl,Nat.zero_le _⟩
  · simp only [child,code,down]
    split <;> exact ⟨rfl,by dsimp; omega⟩

def reload (P : Port F) (q : Node X l) : Stack B → Meter (Option (Node X l))
  | [] => ⟨some q,0⟩
  | a::r =>
    let z := reload P q r
    match z.value with
    | none => z
    | some p =>
      let y := child P p a
      ⟨y.value,z.reads+y.reads⟩

theorem reload_spec (P : Port F) (q : Node X l) (r : Stack B) :
    (reload P q r).value.map (code P) = Dispatch.locate (code P q) r ∧
      (reload P q r).reads ≤ r.length * accesses B := by
  induction r with
  | nil => exact ⟨rfl,Nat.zero_le _⟩
  | cons a r ih =>
    rw [Dispatch.locate,← ih.1,List.length_cons,Nat.succ_mul]
    simp only [reload]
    cases he : (reload P q r).value with
    | none => exact ⟨by rw [he]; rfl,ih.2.trans (Nat.le_add_right ..)⟩
    | some p =>
      exact ⟨(child_step P p a).1,Nat.add_le_add ih.2 (child_step P p a).2⟩

end Grid.Physical.Fetch
