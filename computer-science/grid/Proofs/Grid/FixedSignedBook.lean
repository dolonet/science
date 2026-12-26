import Grid.FixedSignedRows

/-! The numeric rows can be emitted directly in the existing BookTape
format. All unary fields and fixed-width words have finite clocks. -/
namespace Grid.FixedSigned
open Complexity.Stream MatchCost FiniteProgram FiniteProgram.Realized ScanDigits

variable {α : Type} [Data α]

theorem size_code {u : α → ℕ} (h : Realized u) : Bounded (fun x => (u x).size) := by
  apply (Bounded.len h.digits).range.congr
  intro x
  simp only [BudgetVerify.checkedDigits_eq,budgetWord,List.length_map,List.length_finRange]

theorem width_code {u : α → ℕ} (h : Realized u) : Bounded (fun x => ScanDigits.width (u x)) := by
  have H := (size_code h).val
  have hW : Realized (fun x => ScanDigits.width (u x)) :=
    ((const 1).le H).branch H (const 1) |>.congr
      (by intro x; simp [ScanDigits.width,max_def,decide_eq_true_eq])
  exact ((Bounded.const 1).add (size_code h)).of_le hW (fun x => by
    exact max_le (Nat.le_add_right ..) (Nat.le_add_left ..))

private theorem encode_succ (w x : ℕ) :
    ScanDigits.encode (w+1) x = x.testBit w :: ScanDigits.encode w x := by
  induction w generalizing x with
  | zero => simp [ScanDigits.encode]
  | succ w ih =>
    change ScanDigits.encode (w+1) (x/2) ++ [decide (x%2=1)] =
      x.testBit (w+1) :: ScanDigits.encode (w+1) x
    rw [ih (x/2)]
    simp [ScanDigits.encode]

private theorem encode_range (w x : ℕ) :
    ScanDigits.encode w x = (List.range w).reverse.map x.testBit := by
  induction w with
  | zero => rfl
  | succ w ih =>
    rw [encode_succ,ih,List.range_succ,List.reverse_append,List.map_append,List.reverse_singleton,List.map_singleton]
    rfl

theorem encode_code {v w : α → ℕ} (hv : Realized v) (hw : Bounded w) :
    Realized (fun x => ScanDigits.encode (w x) (v x)) := by
  apply (hw.range.reverse.map ((hv.comp fst).testBit snd)).congr
  intro x
  exact (encode_range (w x) (v x)).symm

theorem unary_code {v : α → ℕ} (hv : Bounded v) : Realized (fun x => ScanDigits.unary (v x)) := by
  apply ((hv.range.map (const true)).append (const [false])).congr
  intro x
  rw [ScanDigits.unary]
  simp [List.map_const]

def numSide (w : ℕ) (tag : Bool) (a : List ℕ) : List Bool :=
  tag :: (ScanDigits.encode w a.length ++ a.bind (ScanDigits.encode w))

theorem numSide_code (tag : Bool) {w : α → ℕ} {a : α → List ℕ}
    (hw : Bounded w) (ha : Realized a) : Realized (fun x => numSide (w x) tag (a x)) :=
  (const tag).cons ((encode_code ha.len hw).append (ha.bind (encode_code snd (hw.comp fst))))

def numRow (w : ℕ) (a : Row) : List Bool :=
  true :: (numSide w false a.1 ++ numSide w true a.2)

theorem numRow_code {w : α → ℕ} {a : α → Row} (hw : Bounded w) (ha : Realized a) :
    Realized (fun x => numRow (w x) (a x)) :=
  (const true).cons ((numSide_code false hw ha.left).append (numSide_code true hw ha.right))

def directory (n r : ℕ) : List Bool :=
  let B := RowBridge.printedBound n r
  let w := ScanDigits.width n
  BookTape.headers B r 1 n w ++ (List.range n).bind (fun j => ScanDigits.encode w (j+1))

theorem directory_code {n r : α → ℕ} (hn : Bounded n) (hr : Bounded r) :
    Realized (fun x => directory (n x) (r x)) := by
  have hb := unary_code ((hn.add hr).add (Bounded.const 3))
  have hs := unary_code hr
  have h₁ := unary_code (Bounded.const 1 (α:=α))
  have hN := unary_code hn
  have hw := unary_code (width_code hn.val)
  have hc := hn.range.bind (encode_code (snd.add (const 1)) ((width_code hn.val).comp fst))
  have H := hb.append (hs.append (h₁.append (hN.append (hw.append hc))))
  apply H.congr
  intro x
  simp only [directory,BookTape.headers,ScanDigits.header,RowBridge.printedBound,List.append_assoc]

def book (n : ℕ) (r : List Row) : List Bool :=
  let w := BookTape.referenceWidth (RowBridge.printedBound n r.length)
  directory n r.length ++ r.bind (numRow w)

theorem book_code {n : α → ℕ} {r : α → List Row} (hn : Bounded n) (hr : Realized r) :
    Realized (fun x => book (n x) (r x)) := by
  let ct := Bounded.len hr
  have hB := ((hn.add ct).add (Bounded.const 3)).val
  have hw : Bounded (fun x => BookTape.referenceWidth (RowBridge.printedBound (n x) (r x).length)) :=
    size_code (hB.add (const 2))
  exact (directory_code hn ct).append (hr.bind (numRow_code (hw.comp fst) snd))

def print (m : ℕ) (cs : List RawClause) : List Bool :=
  book (m+cs.length+3) (terms m cs)

theorem print_code {m : α → ℕ} {cs : α → List RawClause} (hm : Bounded m) (hc : Realized cs) :
    Realized (fun x => print (m x) (cs x)) :=
  book_code ((hm.add (Bounded.len hc)).add (Bounded.const 3)) (terms_code hm hc)

end Grid.FixedSigned
