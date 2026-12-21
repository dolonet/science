import Andreev.Projection

namespace DG285.Grid

/-- A node can refer only to positions strictly before its own. -/
inductive Node (n j : ℕ) where
  | input (index : Fin n)
  | constant (value : Bool)
  | unary (arg : Fin j) (op : Bool → Bool)
  | binary (left right : Fin j) (op : Bool → Bool → Bool)

/-- Each input index labels exactly one node. The extra output column places
the acceptance test off the diagonal, as in §D.1. -/
structure Circuit (n s : ℕ) where
  node : (j : Fin s) → Node n j.val
  input : Fin n → Fin s
  input_node : ∀ a, node (input a) = .input a
  node_input : ∀ j a, node j = .input a → j = input a
  output : Fin s
  outputColumn : Fin s
  outputColumn_ne : outputColumn ≠ output

structure Record where
  left : Bool
  right : Bool
  result : Bool

variable {n s : ℕ}

def predecessor (j : Fin s) (p : Fin j.val) : Fin s :=
  ⟨p.val, Nat.lt_trans p.isLt j.isLt⟩

def compute : Node n j → (Fin n → Bool) → (Fin j → Bool) → Bool
  | .input a, x, _ => x a
  | .constant b, _, _ => b
  | .unary p f, _, b => f (b p)
  | .binary p q f, _, b => f (b p) (b q)

def eval (c : Circuit n s) (x : Fin n → Bool) (j : Fin s) : Bool :=
  compute (c.node j) x (fun p => eval c x (predecessor j p))
termination_by j.val
decreasing_by exact p.isLt

def accepted (c : Circuit n s) (x : Fin n → Bool) : Prop :=
  eval c x c.output = true

/-- Column legality includes zero in every unused argument slot. -/
def Legal : Node n j → Record → Prop
  | .input _, t => t.left = false ∧ t.right = false
  | .constant b, t => t.left = false ∧ t.right = false ∧ t.result = b
  | .unary _ f, t => t.right = false ∧ t.result = f t.left
  | .binary _ _ f, t => t.result = f t.left t.right

/-- Both comparisons apply when a gate uses the same predecessor twice. -/
def Compare (j : Fin s) (i : Fin s) (b : Bool) (t : Record) :
    Node n j.val → Prop
  | .input _ => True
  | .constant _ => True
  | .unary p _ => i = predecessor j p → b = t.left
  | .binary p q _ =>
      (i = predecessor j p → b = t.left) ∧ (i = predecessor j q → b = t.right)

structure Layout (s : ℕ) where
  row : Fin s → Bool
  record : Fin s → Record

def Cell (c : Circuit n s) (g : Layout s) (i j : Fin s) : Prop :=
  (i = j → Legal (c.node j) (g.record j) ∧ g.row i = (g.record j).result) ∧
  Compare j i (g.row i) (g.record j) (c.node j) ∧
  (i = c.output → j = c.outputColumn → g.row i = true)

def Valid (c : Circuit n s) : Type :=
  {g : Layout s // ∀ i j, Cell c g i j}

def read (c : Circuit n s) (v : Valid c) : Fin n → Bool :=
  fun a => v.val.row (c.input a)

def makeRecord (j : Fin s) (b : Fin s → Bool) : Node n j.val → Record
  | .input _ => ⟨false, false, b j⟩
  | .constant _ => ⟨false, false, b j⟩
  | .unary p _ => ⟨b (predecessor j p), false, b j⟩
  | .binary p q _ => ⟨b (predecessor j p), b (predecessor j q), b j⟩

def layout (c : Circuit n s) (x : Fin n → Bool) : Layout s :=
  ⟨eval c x, fun j => makeRecord j (eval c x) (c.node j)⟩

/-- Induction in topological order recovers every row from the input rows. -/
theorem row_eval (c : Circuit n s) (v : Valid c) (j : Fin s) :
    v.val.row j = eval c (read c v) j := by
  have diag := (v.property j j).1 rfl
  rw [eval]
  cases h : c.node j with
  | input a =>
      simp only [compute, read, c.node_input j a h]
  | constant b =>
      rw [h, Legal] at diag
      exact diag.2.trans diag.1.2.2
  | unary p f =>
      rw [h, Legal] at diag
      have hp := (v.property (predecessor j p) j).2.1
      rw [h, Compare] at hp
      simp only [compute]
      rw [← row_eval c v (predecessor j p), hp rfl]
      exact diag.2.trans diag.1.2
  | binary p q f =>
      rw [h, Legal] at diag
      have hp := (v.property (predecessor j p) j).2.1
      have hq := (v.property (predecessor j q) j).2.1
      rw [h, Compare] at hp hq
      simp only [compute]
      rw [← row_eval c v (predecessor j p),
        ← row_eval c v (predecessor j q), hp.1 rfl, hq.2 rfl]
      exact diag.2.trans diag.1
termination_by j.val
decreasing_by all_goals first | exact p.isLt | exact q.isLt

theorem record_row (c : Circuit n s) (v : Valid c) (j : Fin s) :
    v.val.record j = makeRecord j v.val.row (c.node j) := by
  have diag := (v.property j j).1 rfl
  cases h : c.node j with
  | input a =>
      rw [h, Legal] at diag
      cases ht : v.val.record j
      simp_all [makeRecord]
  | constant b =>
      rw [h, Legal] at diag
      cases ht : v.val.record j
      simp_all [makeRecord]
  | unary p f =>
      rw [h, Legal] at diag
      have hp := (v.property (predecessor j p) j).2.1
      rw [h, Compare] at hp
      have left := hp rfl
      cases ht : v.val.record j
      simp_all [makeRecord]
  | binary p q f =>
      have hp := (v.property (predecessor j p) j).2.1
      have hq := (v.property (predecessor j q) j).2.1
      rw [h, Compare] at hp hq
      have left := hp.1 rfl
      have right := hq.2 rfl
      cases ht : v.val.record j
      simp_all [makeRecord]

theorem layout_valid (c : Circuit n s) (x : Fin n → Bool) (hx : accepted c x) :
    ∀ i j, Cell c (layout c x) i j := by
  intro i j
  refine ⟨?_, ?_, ?_⟩
  · intro hij
    subst i
    change Legal (c.node j) (makeRecord j (eval c x) (c.node j)) ∧
      eval c x j = (makeRecord j (eval c x) (c.node j)).result
    have step := eval.eq_1 c x j
    cases h : c.node j <;> simp_all [Legal, makeRecord, compute]
  · change Compare j i (eval c x i) (makeRecord j (eval c x) (c.node j)) (c.node j)
    cases c.node j <;> simp [Compare, makeRecord] <;> aesop
  · intro hi _
    simpa [layout, hi] using hx

theorem read_layout (c : Circuit n s) (x : Fin n → Bool) (hx : accepted c x) :
    read c ⟨layout c x, layout_valid c x hx⟩ = x := by
  funext a
  change eval c x (c.input a) = x a
  rw [eval, c.input_node]
  rfl

theorem read_accepted (c : Circuit n s) (v : Valid c) : accepted c (read c v) := by
  rw [accepted, ← row_eval c v c.output]
  exact (v.property c.output c.outputColumn).2.2 rfl rfl

/-- The row bits and column records of an accepting evaluation are unique. -/
def solutions (c : Circuit n s) : Valid c ≃ {x // accepted c x} where
  toFun v := ⟨read c v, read_accepted c v⟩
  invFun x := ⟨layout c x.val, layout_valid c x.val x.property⟩
  left_inv v := by
    apply Subtype.ext
    have hr : v.val.row = eval c (read c v) := funext (row_eval c v)
    have ht : v.val.record = (layout c (read c v)).record := by
      funext j
      rw [record_row, hr]
      rfl
    cases v with
    | mk g hg =>
      cases g
      simp [layout] at hr ht ⊢
      exact ⟨hr.symm, ht.symm⟩
  right_inv x := Subtype.ext (read_layout c x.val x.property)

theorem solutions_read (c : Circuit n s) (v : Valid c) :
    (solutions c v).val = read c v := rfl

#print axioms solutions
#print axioms solutions_read

end DG285.Grid
