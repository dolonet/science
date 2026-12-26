import Grid.FixedBudgetRange

/-! First-order numeric incidence tests for the three coordinate
blocks. Each list operation is realized by a bounded finite program. -/
namespace Grid.FixedBudget
open FiniteProgram FiniteProgram.Realized

variable {α : Type} [Data α]

def edgeVertices (x : Input) (t : Triple) : List ℕ :=
  [t.1,x.1+t.2.1,2*x.1+t.2.2]

def edgeLists (x : Input) : List (List ℕ) := x.2.map (edgeVertices x)

theorem edgeVertices_code {x : α → Input} {t : α → Triple} (hx : Realized x) (ht : Realized t) :
    Realized (fun z => edgeVertices (x z) (t z)) :=
  ht.left.cons ((hx.left.add ht.right.left).cons
    ((((const 2).mul hx.left).add ht.right.right).cons (const [])))

theorem edgeLists_code : Realized edgeLists := snd.map (edgeVertices_code fst snd)

def contains (l : List ℕ) (i : ℕ) : Bool := l.any (fun j => decide (j = i))

theorem contains_code {l : α → List ℕ} {i : α → ℕ} (hl : Realized l) (hi : Realized i) :
    Realized (fun x => contains (l x) (i x)) := hl.any (snd.eqNum (hi.comp fst))

def covered (x : Input) : Bool := (vertexRange x).all fun v => (edgeLists x).any (contains · v)

theorem covered_code : Realized covered := vertexRange_code.all
  ((edgeLists_code.comp fst).any (contains_code snd fst.right))

def coordWidth (x : Input) := (digitClock x).length

theorem coordWidth_code : Realized coordWidth := digitClock_code.len

def pointBit (x : Input) (v j : ℕ) : Bool :=
  decide (v/x.1 = j/(2*coordWidth x)) &&
    (v.testBit ((j/2)%coordWidth x) == decide (j%2=1))

theorem boolEq_code {p q : α → Bool} (hp : Realized p) (hq : Realized q) :
    Realized (fun x => p x == q x) := by
  apply (hp.branch hq hq.not).congr
  intro x
  cases p x <;> cases q x <;> rfl

theorem pointBit_code {x : α → Input} {v j : α → ℕ}
    (hx : Realized x) (hv : Realized v) (hj : Realized j) :
    Realized (fun z => pointBit (x z) (v z) (j z)) := by
  have hw := coordWidth_code.comp hx
  have hblock := (hv.div hx.left).eqNum (hj.div ((const 2).mul hw))
  have hbit := hv.testBit ((hj.div (const 2)).mod hw)
  have hsign := (hj.mod (const 2)).eqNum (const 1)
  exact hblock.and (boolEq_code hbit hsign)

abbrev Evaluation := Input × ℕ × ℕ

def inputBit (y : Evaluation) (j : ℕ) : Bool := y.2.1.testBit (y.2.2+j)

theorem inputBit_code {y : α → Evaluation} {j : α → ℕ} (hy : Realized y) (hj : Realized j) :
    Realized (fun z => inputBit (y z) (j z)) := hy.right.left.testBit (hy.right.right.add hj)

def inEdge (y : Evaluation) (S : List ℕ) := (slotRange y.1).all fun j =>
  !(inputBit y j) || S.any (fun v => pointBit y.1 v j)

theorem inEdge_code : Realized (fun x : Evaluation × List ℕ => inEdge x.1 x.2) := by
  let Q := (Evaluation × List ℕ) × ℕ
  let H : Q → Bool := fun x => (x.1.2).any (fun v => pointBit x.1.1.1 v x.2)
  have hA : Realized H := fst.right.any (pointBit_code fst.left.left.left snd fst.right)
  have hB : Realized (fun x : Q => !(inputBit x.1.1 x.2)) :=
    (inputBit_code fst.left snd).not
  exact (slotRange_code.comp fst.left).all (hB.or hA)

def allowed (y : Evaluation) : Bool := (edgeLists y.1).any (inEdge y)

theorem allowed_code : Realized allowed := (edgeLists_code.comp fst).any inEdge_code

def isPoint (y : Evaluation) : Bool := (vertexRange y.1).any fun v =>
  (slotRange y.1).all (fun j => inputBit y j == pointBit y.1 v j)

theorem isPoint_code : Realized isPoint := by
  let P := (Evaluation × ℕ) × ℕ
  have hI : Realized (fun x : P => inputBit x.1.1 x.2) := inputBit_code fst.left snd
  have hV : Realized (fun x : P => pointBit x.1.1.1 x.1.2 x.2) :=
    pointBit_code fst.left.left fst.right snd
  exact (vertexRange_code.comp fst).any ((slotRange_code.comp fst.left).all (boolEq_code hI hV))

def isHole (y : Evaluation) (h : Bool) : Bool := h && !(isPoint y)

def hole (y : Evaluation) : Bool := isHole y (allowed y)

theorem hole_code : Realized hole := allowed_code.and isPoint_code.not

def parity (y : Evaluation) : Bool :=
  decide (((slotRange y.1).filter (inputBit y)).length%2 = 1)

theorem parity_code : Realized parity :=
  ((((slotRange_code.comp fst).filter (inputBit_code fst snd)).len.mod (const 2)).eqNum (const 1))

end Grid.FixedBudget
