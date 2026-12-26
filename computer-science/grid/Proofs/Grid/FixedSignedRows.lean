import Grid.FiniteRange
import Grid.RowBridgeMain
import Grid.CookBitSignedRunRecords

/-! The finite signed generator uses only natural registers. Tags and
address expressions are fixed in the program, while the three input
signs select one of the eight fixed clause cases. -/
namespace Grid.FixedSigned
open Complexity.Stream MatchCost FiniteProgram FiniteProgram.Realized

abbrev Fields := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ
abbrev Row := List ℕ × List ℕ

def file (u : Fields) : File :=
  load u.1 u.2.1 u.2.2.1 u.2.2.2.1 u.2.2.2.2.1 u.2.2.2.2.2

def blockRow (u : File) (b : Block) : Row :=
  (b.pos.map (fun x => x.eval u),b.neg.map (fun x => x.eval u))

def blockRows (tag : Tag) (u : Fields) : List Row :=
  (code tag).map (blockRow (file u))

variable {α : Type} [Data α]

theorem expr_code {u : α → Fields} (hu : Realized u) (e : Expr) :
    Realized (fun z => e.eval (file (u z))) := by
  induction e with
  | zero => exact const 0
  | one => exact const 1
  | read r =>
    cases r
    · exact hu.left
    · exact hu.right.left
    · exact hu.right.right.left
    · exact hu.right.right.right.left
    · exact hu.right.right.right.right.left
    · exact hu.right.right.right.right.right
  | plus e f he hf => exact he.add hf

private theorem expressions_code {u : α → Fields} (hu : Realized u) (es : List Expr) :
    Realized (fun z => es.map (fun e => e.eval (file (u z)))) := by
  induction es with
  | nil => exact const []
  | cons e es ih => exact (expr_code hu e).cons ih

theorem blockRows_code {u : α → Fields} (hu : Realized u) (tag : Tag) :
    Realized (fun z => blockRows tag (u z)) := by
  unfold blockRows
  induction code tag with
  | nil => exact const []
  | cons b bs ih =>
    exact ((expressions_code hu b.pos).pair (expressions_code hu b.neg)).cons ih

def init (m k : ℕ) := blockRows .start (m,k,0,0,0,0)
def guard (m k j : ℕ) := blockRows .guard (m,k,j,0,0,0)
def clause (m k j : ℕ) (c : RawClause) :=
  blockRows (.clause c.1.2 c.2.1.2 c.2.2.2) (m,k,j,c.1.1,c.2.1.1,c.2.2.1)

theorem init_code {m k : α → ℕ} (hm : Realized m) (hk : Realized k) :
    Realized (fun x => init (m x) (k x)) := blockRows_code (hm.pair (hk.pair (const (0,0,0,0)))) .start

theorem guard_code {m k j : α → ℕ} (hm : Realized m) (hk : Realized k) (hj : Realized j) :
    Realized (fun x => guard (m x) (k x) (j x)) :=
  blockRows_code (hm.pair (hk.pair (hj.pair (const (0,0,0))))) .guard

theorem clause_code {m k j : α → ℕ} {c : α → RawClause}
    (hm : Realized m) (hk : Realized k) (hj : Realized j) (hc : Realized c) :
    Realized (fun z => clause (m z) (k z) (j z) (c z)) := by
  let u := hm.pair (hk.pair (hj.pair
    (hc.left.left.pair (hc.right.left.left.pair hc.right.right.left))))
  let C := fun a b d : Bool => blockRows_code u (.clause a b d)
  let c₁ := hc.left.right
  let c₂ := hc.right.left.right
  let c₃ := hc.right.right.right
  apply (c₁.branch (c₂.branch (c₃.branch (C true true true) (C true true false))
    (c₃.branch (C true false true) (C true false false)))
    (c₂.branch (c₃.branch (C false true true) (C false true false))
    (c₃.branch (C false false true) (C false false false)))).congr
  intro z
  dsimp only [clause,C,u,c₁,c₂,c₃]
  cases (c z).1.2 <;> cases (c z).2.1.2 <;> cases (c z).2.2.2 <;> rfl

def atClause (cs : List RawClause) (i : ℕ) : RawClause :=
  (cs.get? i).getD ((0,false),(0,false),(0,false))

def terms (m : ℕ) (cs : List RawClause) : List Row :=
  let k := cs.length
  init m k ++ ((List.range (m+k+2)).bind (guard m k) ++
    (List.range k).bind (fun j => clause m k j (atClause cs j)))

theorem terms_code {m : α → ℕ} {cs : α → List RawClause} (hm : Bounded m) (hc : Realized cs) :
    Realized (fun z => terms (m z) (cs z)) := by
  have hk := Bounded.len hc
  have hy := ((hm.add hk).add (Bounded.const 2)).range.bind
    (guard_code (hm.val.comp fst) (hk.val.comp fst) snd)
  have hc' : Realized (fun z : α × ℕ => atClause (cs z.1) z.2) :=
    ((hc.comp fst).get snd).orDefault (const ((0,false),(0,false),(0,false)))
  have hz := hk.range.bind (clause_code (hm.val.comp fst) (hk.val.comp fst) snd hc')
  exact (init_code hm.val hk.val).append (hy.append hz)

end Grid.FixedSigned
