import Grid.FixedBudgetPredicates
import Grid.CookBitMatchingRun

/-! A finite program for the truth bits, hole count and exact
serialized budget. On malformed oversized parameters the program
selects a fixed output before allocating a range. -/
namespace Grid.FixedBudget
open FiniteProgram FiniteProgram.Realized

def rowBit (x : Input) (i : ℕ) : Bool :=
  let y : Evaluation := (x,i,1)
  let k := 6*coordWidth x
  let a := allowed y
  let h := isHole y a
  let p := parity y
  i.testBit 0 && i.testBit (k+3) &&
    ((a && i.testBit (k+1) && i.testBit (k+2)) ||
     (h && (i.testBit (k+1) == p) && (i.testBit (k+2) == !p)))

theorem rowBit_code : Realized (fun x : Input × ℕ => rowBit x.1 x.2) := by
  let y : Input × ℕ → Evaluation := fun x => (x.1,x.2,1)
  have hy : Realized y := fst.pair (snd.pair (const 1))
  have hk := (const 6).mul (coordWidth_code.comp (fst (α:=Input) (β:=ℕ)))
  have ha := allowed_code.comp hy
  have hh := ha.and (isPoint_code.comp hy).not
  have hp := parity_code.comp hy
  have h₀ := snd.testBit (const 0) (α:=Input × ℕ)
  have h₁ := snd.testBit (hk.add (const 1))
  have h₂ := snd.testBit (hk.add (const 2))
  have h₃ := snd.testBit (hk.add (const 3))
  exact (h₀.and h₃).and (((ha.and h₁).and h₂).or ((hh.and (boolEq_code h₁ hp)).and (boolEq_code h₂ hp.not)))

def rows (x : Input) := (fullRange x).map (rowBit x)
def holes (x : Input) := ((coreRange x).filter (fun j => hole (x,j,0))).length

theorem rows_code : Realized rows := fullRange_code.map rowBit_code

theorem holes_code : Realized holes :=
  (coreRange_code.filter (hole_code.comp (fst.pair (snd.pair (const 0))))).len

def noCover : List Bool × ℕ := ([false,false,false,true],0)

def table (x : Input) : List Bool × ℕ :=
  if decide (x.1 ≤ x.2.length) && covered x then (rows x,x.1+holes x) else noCover

theorem table_code : Realized table :=
  ((fst.le snd.len).and covered_code).branch (rows_code.pair (fst.add holes_code)) (const noCover)

theorem document_code {α : Type} [Data α] {f : α → List Bool × ℕ} (h : Realized f) :
    Realized (fun x => MatchCost.printInstance (f x)) := by
  have hg : Realized (fun p : α × Bool => [false,p.2]) :=
    (const false).cons (snd.cons (const []))
  have hWord := (h.right.digits.bind hg).append (const [true,true])
  apply (hWord.append h.left).congr
  intro x
  rw [MatchCost.printInstance,← BudgetVerify.checkedDigits_eq]
  simp only [MatchCost.encodeTokens,List.append_bind,List.bind_map,MatchCost.Token.bits,List.bind,
    List.map_append,List.map_map,Function.comp_def,List.map_cons,List.map_nil,List.join_append,List.join_cons,List.join_nil,List.append_nil,List.append_assoc]

def print (x : Input) := MatchCost.printInstance (table x)

theorem print_code : Realized print := document_code table_code

end Grid.FixedBudget
