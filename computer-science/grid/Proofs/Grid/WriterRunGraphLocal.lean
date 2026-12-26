import Grid.WriterRunGraphDecode
import Grid.WriterRunHeads

/-! Local graph transitions using the source's read-only input head,
finite transition table, and binary work-cell numerals. Each possible
instruction uses a single reusable work-cell countdown. -/
namespace Grid.WriterRun.Graph
open Grid.LogGraph Grid.LogGraph.Run Grid.LogGraph.Tape Program
variable {states alphabet : ℕ}

def readInput (M : Machine states alphabet) (x : List Bool) (L : Layout M x.length)
    (i : Fin (x.length+2)) : Program (wordBits M x.length) InputSymbol :=
  let wi : Word (wordBits M x.length) := ⟨i.val,i.isLt.trans (scalar_fit M x.length _ (by simp))⟩
  if i.val = 0 then .done .left
  else if i.val = L.inputEnd.val.val then .done .right
  else (GraphALU.sub wi (one (width_pos M x.length))).thenDo (fun j =>
    (Heads.read (RegLocal.Graph.digitsWord j) x).thenDo (fun b => .done (if b.getD false then .one else .zero)))

set_option maxHeartbeats 800000 in
theorem readInput_value (M : Machine states alphabet) (x : List Bool) (L : Layout M x.length)
    (i : Fin (x.length+2)) : (readInput M x L i).value = inputSymbol x.get i := by
  unfold readInput inputSymbol
  dsimp only
  split
  · rfl
  · simp only [L.inputEnd.property]
    split
    · rfl
    · have hstep : 1 ≤ i.val := by omega
      have he := GraphALU.sub_value (⟨i.val,i.isLt.trans (scalar_fit M x.length _ (by simp))⟩ :
        Word (wordBits M x.length)) (one (width_pos M x.length)) hstep
      rw [value_then,value_then,he,Heads.read_value,RegLocal.Graph.digitsWord_value,Grid.LogGraph.Run.sub_value]
      have hi : i.val-1 < x.length := by have := i.isLt; omega
      change (Program.done (if (x.get? (i.val-1)).getD false then InputSymbol.one else .zero)).value = _
      rw [List.get?_eq_get (h := hi)]
      rfl

theorem readInput_within (M : Machine states alphabet) (x : List Bool) (L : Layout M x.length)
    (i : Fin (x.length+2)) : Within (readInput M x L i) (5*wordBits M x.length+3) := by
  unfold readInput
  split
  · exact Program.widen (done_within _) (Nat.zero_le _)
  · split
    · exact Program.widen (done_within _) (Nat.zero_le _)
    · apply then_within
      · exact Program.widen (GraphALU.sub_within _ _) (by omega)
      · apply then_within
        · exact Heads.read_within _ _
        · exact Program.widen (done_within _) (Nat.zero_le _)

def workAt (M : Machine states alphabet) (n : ℕ) (L : Layout M n)
    (t : Fin (alphabet^workSize M n)) (i : Fin (workSize M n)) :
    Program (wordBits M n) (Option (Fin alphabet)) :=
  cellProgram (width_pos M n) L.alphabetSize L.workSizeWord.val.val
    ⟨t.val,t.isLt.trans (scalar_fit M n _ (by simp))⟩ i.val

theorem workAt_value (M : Machine states alphabet) (n : ℕ) (L : Layout M n)
    (t : Fin (alphabet^workSize M n)) (i : Fin (workSize M n)) :
    (workAt M n L t i).value = some (workDigit M n L t i) := by
  rw [workAt,workDigit_correct,L.workSizeWord.property]
  rw [cellProgram_value (width_pos M n) L.alphabetSize _ (scalar_fit M n _ (by simp)) (suffix_fit M n)]
  rw [cellDigit_correct]

theorem workAt_within (M : Machine states alphabet) (n : ℕ) (L : Layout M n)
    (t : Fin (alphabet^workSize M n)) (i : Fin (workSize M n)) :
    Within (workAt M n L t i) (10*wordBits M n+1)  := cellProgram_within (width_pos M n) L.alphabetSize _ _ _

def allWork {w m : ℕ} (p : Fin m → Program w Bool) : (j : ℕ) → j ≤ m → Program w Bool
  | 0,_ => .done true
  | j+1,h => (save [RegLocal.word w (j+1)] (p ⟨j,h⟩)).thenDo (fun b =>
    if b then allWork p j (Nat.le_of_lt h) else .done false)

theorem allWork_value {w m : ℕ} (p : Fin m → Program w Bool) (j : ℕ) (h : j ≤ m) :
    (allWork p j h).value = checkCells (fun i => (p i).value) j h := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [allWork,checkCells,value_then,value_save]
    split
    · exact ih _
    · rfl

theorem allWork_within {w m c : ℕ} (p : Fin m → Program w Bool) (j : ℕ) (h : j ≤ m)
    (hp : ∀ i, Within (p i) c) : Within (allWork p j h) (w+c) := by
  induction j with
  | zero => exact Program.widen (done_within _) (Nat.zero_le _)
  | succ j ih =>
    apply then_within
    · simpa using save_within [RegLocal.word w (j+1)] (hp ⟨j,h⟩)
    · split
      · exact ih _
      · exact Program.widen (done_within _) (Nat.zero_le _)

def anyInst {α : Type} {w : ℕ} (p : α → Program w Bool) : List α → Program w Bool
  | [] => .done false
  | a::rest => (p a).thenDo (fun b => if b then .done true else anyInst p rest)

theorem anyInst_value {α : Type} {w : ℕ} (p : α → Program w Bool) (l : List α) :
    (anyInst p l).value = l.any (fun i => (p i).value) := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [anyInst,value_then,List.any_cons]
    cases h : (p a).value <;> simp [h, ih, value]

theorem anyInst_within {α : Type} {w c : ℕ} (p : α → Program w Bool) (l : List α)
    (h : ∀ i, Within (p i) c) : Within (anyInst p l) c := by
  induction l with
  | nil => exact Program.widen (done_within _) (Nat.zero_le _)
  | cons a t ih =>
    apply then_within (h a)
    split
    · exact Program.widen (done_within _) (Nat.zero_le _)
    · exact ih

def rawWords (M : Machine states alphabet) (n : ℕ) (r : Raw M n) :
    List (Grid.CircuitRun.Word (wordBits M n)) :=
  [RegLocal.word _ r.1.val,RegLocal.word _ r.2.1.val,RegLocal.word _ r.2.2.1.val,RegLocal.word _ r.2.2.2.val]

@[simp] theorem rawWords_len (M : Machine states alphabet) (n : ℕ) (r : Raw M n) :
    (rawWords M n r).length = 4 := rfl

def cellOK (M : Machine states alphabet) (n : ℕ) (L : Layout M n) (a b : Raw M n)
    (write : Fin alphabet) (i : Fin (workSize M n)) : Program (wordBits M n) Bool :=
  (workAt M n L b.2.2.2 i).thenDo (fun t => match t with
    | none => .done false
    | some t => if i = a.2.2.1 then .done (decide (t = write)) else
      (save [RegLocal.word _ t.val] (workAt M n L a.2.2.2 i)).thenDo (fun u =>
        .done (u == some t)))

theorem cellOK_value (M : Machine states alphabet) (n : ℕ) (L : Layout M n) (a b : Raw M n)
    (write : Fin alphabet) (i : Fin (workSize M n)) :
    (cellOK M n L a b write i).value =
      decide (workDigit M n L b.2.2.2 i = if i = a.2.2.1 then write else workDigit M n L a.2.2.2 i) := by
  simp only [cellOK,value_then,workAt_value]
  split
  · rfl
  · apply Bool.eq_iff_iff.mpr
    simp only [value_then,value_save,workAt_value,value]
    rw [beq_iff_eq,Option.some.injEq,decide_eq_true_eq]
    exact eq_comm

theorem cellOK_within (M : Machine states alphabet) (n : ℕ) (L : Layout M n) (a b : Raw M n)
    (write : Fin alphabet) (i : Fin (workSize M n)) : Within (cellOK M n L a b write i) (11*wordBits M n+1) := by
  apply then_within
  · exact Program.widen (workAt_within _ _ _ _ _) (by omega)
  · split
    · exact Program.widen (done_within _) (Nat.zero_le _)
    · split
      · exact Program.widen (done_within _) (Nat.zero_le _)
      · apply then_within
        · apply Program.widen (save_within [_] (workAt_within _ _ _ _ _))
          simp
          omega
        · exact Program.widen (done_within _) (Nat.zero_le _)

end Grid.WriterRun.Graph
