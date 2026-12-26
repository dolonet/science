import Grid.RowBridgeScan

/-! Write a one-dimensional directory in cell order, then one pair of
sign lists per term. The row encoder uses the BookTape tags and fixed
reference width. The directory uses the existing ScanDigits point format. -/
namespace Grid.RowBridge
open Grid.ScanDigits Grid.Complexity.Stream

def headerWidth (n : ℕ) := max 1 (Grid.CircuitRun.binarySize n)

def refWidth (B : ℕ) := Grid.CircuitRun.binarySize (B+2)

@[simp] theorem headerWidth_eq (n : ℕ) : headerWidth n = width n := by
  simp [headerWidth,width]

@[simp] theorem refWidth_eq (B : ℕ) : refWidth B = Grid.BookTape.referenceWidth B := by
  simp [refWidth,Grid.BookTape.referenceWidth]

def putUnary {σ : Type} (put : Put σ) (v : ℕ) (out : σ) :=
  put (putOnes put v out) false

theorem putUnary_spec {σ : Type} (put : Put σ) (v : ℕ) (out : σ) :
    putUnary put v out = (unary v).foldl put out := by
  simp [putUnary,putOnes_spec,unary,List.foldl_append]

def putDirectory {σ : Type} (put : Put σ) (B terms n : ℕ) (out : σ) : σ :=
  let w := headerWidth n
  let out := putUnary put B out
  let out := putUnary put terms out
  let out := putUnary put 1 out
  let out := putUnary put n out
  let out := putUnary put w out
  Grid.TimeCircuit.forGates (m := n) (fun s i => writeDigits put (i.val+1) w s) out

theorem directory_fields (n : ℕ) :
    pointBits n (points n) = ((List.finRange n).map (fun i => encode (width n) (i.val+1))).join := by
  unfold pointBits
  rw [List.ofFn_eq_map]
  apply congrArg List.join
  apply List.map_congr
  intro i _
  rw [rowBits,List.ofFn_succ,List.ofFn_zero]
  simp [points]

private theorem fold_join {σ : Type} (put : Put σ) (words : List (List Bool)) (out : σ) :
    words.join.foldl put out = words.foldl (fun s l => l.foldl put s) out := by
  induction words generalizing out with
  | nil => rfl
  | cons a t ih => rw [List.join,List.foldl_append,List.foldl_cons,ih]

theorem putDirectory_spec {σ : Type} (put : Put σ) (B terms n : ℕ) (out : σ) :
    putDirectory put B terms n out =
      (Grid.BookTape.headers B terms 1 n (width n) ++ pointBits n (points n)).foldl put out := by
  rw [putDirectory,Grid.TimeCircuit.forGates_spec,Grid.BookTape.headers,ScanDigits.header,
    directory_fields,List.foldl_append,fold_join,List.foldl_map]
  simp only [headerWidth_eq,putUnary_spec,writeDigits_spec,List.foldl_append]

def putReferences {σ : Type} {n : ℕ} (put : Put σ) (w : ℕ) (out : σ) (a : List (Fin n)) :=
  a.foldl (fun s i => writeDigits put i.val w s) out

theorem putReferences_spec {σ : Type} {n : ℕ} (put : Put σ) (w : ℕ) (out : σ)
    (a : List (Fin n)) :
    putReferences put w out a = (Grid.BookTape.references w a).foldl put out := by
  simp [putReferences,Grid.BookTape.references,fold_join,List.foldl_map,writeDigits_spec]

def putSide {σ : Type} {n : ℕ} (put : Put σ) (w : ℕ) (tag : Bool) (out : σ)
    (a : List (Fin n)) :=
  putReferences put w (writeDigits put a.length w (put out tag)) a

theorem putSide_spec {σ : Type} {n : ℕ} (put : Put σ) (w : ℕ) (tag : Bool) (out : σ)
    (a : List (Fin n)) :
    putSide put w tag out a = (Grid.BookTape.sideBits w tag a).foldl put out := by
  simp [putSide,putReferences_spec,Grid.BookTape.sideBits,writeDigits_spec,List.foldl_append]

def putRow {σ : Type} {n : ℕ} (put : Put σ) (w : ℕ) (out : σ) (a : Grid.BookTape.RawRow n) :=
  putSide put w true (putSide put w false (put out true) a.1) a.2

theorem putRow_spec {σ : Type} {n : ℕ} (put : Put σ) (w : ℕ) (out : σ)
    (a : Grid.BookTape.RawRow n) :
    putRow put w out a = (Grid.BookTape.rowBits w a).foldl put out := by
  simp [putRow,putSide_spec,Grid.BookTape.rowBits,List.foldl_append]

def printedBound (n terms : ℕ) := n+terms+3

def putTermBook {σ : Type} (put : Put σ) (n B : ℕ) (out : σ) (t : RawTerm) :=
  putRow put (refWidth B) out (row n t)

theorem putTerms_spec {σ : Type} (put : Put σ) (n B : ℕ) (out : σ) (ts : List RawTerm) :
    ts.foldl (putTermBook put n B) out =
      (Grid.BookTape.rowTape (Grid.BookTape.referenceWidth B) (ts.map (row n))).foldl put out := by
  change ts.foldl (fun s t => putTermBook put n B s t) out = _
  simp [putTermBook,putRow_spec,Grid.BookTape.rowTape,fold_join,List.foldl_map]

theorem countTerms_spec (ts : List RawTerm) (seen : ℕ) :
    ts.foldl (fun (n : ℕ) _ => n+1) seen = seen+ts.length := by
  induction ts generalizing seen with
  | nil => rfl
  | cons _ _ ih => simp [ih,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

end Grid.RowBridge
