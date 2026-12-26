import Grid.FixedMatchingDecode

namespace Grid.FixedMatching
open MatchCost FiniteProgram FiniteProgram.Realized
variable {α β : Type} [Data α] [Data β]

open BudgetRun
abbrev Label := ℕ × ℕ × ℕ
abbrev Marked := (ℕ × ℕ) × Bool

def same (v w : RawLiteral) := decide (v.1 = w.1) && (if v.2 then w.2 else !w.2)

def appears (v : RawLiteral) (row : RawClause) :=
  same v row.1 || same v row.2.1 || same v row.2.2

def present (cs : List RawClause) (j : ℕ) (v : RawLiteral) :=
  match cs.get? j with
  | none => false
  | some row => appears v row

def accept (cs : List RawClause) (u v : Label) (z : Marked) :=
  decide (u.1 = v.1) &&
    if u.1 = 0 then
      decide (u.2.1 = v.2.1) && decide (u.2.1 = z.1.1) && decide (u.2.2 = z.1.2) &&
        decide (v.2.2 = ringStepRaw cs.length (!z.2) u.2.2)
    else if u.1 = 1 then
      decide (u.2.1 = v.2.1) && decide (u.2.1 = z.1.2) && present cs u.2.1 (z.1.1,z.2)
    else decide (u.2.1 = v.2.1)

theorem same_eq (v w : RawLiteral) : same v w = true ↔ v = w := by
  rcases v with ⟨i,a⟩; rcases w with ⟨j,b⟩
  cases a <;> cases b <;> simp [same]

theorem present_eq (cs : List RawClause) (j : ℕ) (v : RawLiteral) :
    present cs j v = true ↔ ∃ c, cs.get? j = some c ∧ clauseHas v c := by
  unfold present
  cases cs.get? j <;> simp [appears,same_eq,clauseHas,or_assoc]

theorem accept_eq (cs : List RawClause) (x y : (ℕ × ℕ) ⊕ (ℕ ⊕ ℕ)) (z : Marked) :
    accept cs (mark x) (mark y) z = true ↔ rawAllowed cs.length cs x y z := by
  rcases x with x|x|x <;> rcases y with y|y|y <;>
    simp [accept,mark,rawAllowed,present_eq,and_assoc]

def test (cs : List RawClause) (x : Label) :=
  let u := ids cs
  let k := cs.length
  let s := side u k (ports cs)
  accept cs (s x.1) (s x.2.1) (token u k x.2.2)

end Grid.FixedMatching
