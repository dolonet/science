import Grid.FiniteLowerMoves

/-! Four-stack layouts for closed structural instructions. -/
namespace Grid.FiniteLower
open ApproxRun

def bank4 (h : Head) (out : List Bool) (x y r d : List Symbol) : Ports 4 :=
  ⟨h,Fin.cases x (Fin.cases y (Fin.cases r (fun _ => d))),out⟩

@[simp] theorem bank4_read0 (h : Head) (out : List Bool) (x y r d : List Symbol) :
    (bank4 h out x y r d).stack 0 = x := rfl
@[simp] theorem bank4_read1 (h : Head) (out : List Bool) (x y r d : List Symbol) :
    (bank4 h out x y r d).stack 1 = y := rfl
@[simp] theorem bank4_read2 (h : Head) (out : List Bool) (x y r d : List Symbol) :
    (bank4 h out x y r d).stack 2 = r := rfl
@[simp] theorem bank4_read3 (h : Head) (out : List Bool) (x y r d : List Symbol) :
    (bank4 h out x y r d).stack 3 = d := rfl

@[simp] theorem bank4_write0 (h : Head) (out : List Bool) (x y r d z : List Symbol) :
    (bank4 h out x y r d).write 0 z = bank4 h out z y r d := by
  unfold bank4 Ports.write
  congr 1
  funext j
  fin_cases j <;> rfl
@[simp] theorem bank4_write1 (h : Head) (out : List Bool) (x y r d z : List Symbol) :
    (bank4 h out x y r d).write 1 z = bank4 h out x z r d := by
  unfold bank4 Ports.write
  congr 1
  funext j
  fin_cases j <;> rfl
@[simp] theorem bank4_write2 (h : Head) (out : List Bool) (x y r d z : List Symbol) :
    (bank4 h out x y r d).write 2 z = bank4 h out x y z d := by
  unfold bank4 Ports.write
  congr 1
  funext j
  fin_cases j <;> rfl
@[simp] theorem bank4_write3 (h : Head) (out : List Bool) (x y r d z : List Symbol) :
    (bank4 h out x y r d).write 3 z = bank4 h out x y r z := by
  unfold bank4 Ports.write
  congr 1
  funext j
  fin_cases j <;> rfl

theorem bank4_begin {α : Type} (a : FiniteProgram.Data α) (h : Head) (out : List Bool) (x : α) :
    (⟨h,startStack 2 a x,out⟩ : Ports 4) = bank4 h out (encode a x) [] [] [] := by
  congr 1
  funext j
  fin_cases j <;> rfl

theorem bank4_end {α : Type} (a : FiniteProgram.Data α) (h : Head) (out : List Bool) (x : α) :
    (⟨h,endStack 2 a x,out⟩ : Ports 4) = bank4 h out [] (encode a x) [] [] := by
  congr 1
  funext j
  fin_cases j <;> rfl

namespace Block
variable {k : ℕ}

theorem pop_write (i : Fin k) (s : Ports k) :
    (pop i).Run 1 s (s.stack i).head? (s.write i (s.stack i).tail) := pop_run i s

theorem push_write (i : Fin k) (x : Symbol) (s : Ports k) :
    (push i x).Run 1 s () (s.write i (x::s.stack i)) := push_run i x s

end Block

def splitter : TreeTracks 4 := ⟨0,2,3,by decide,by decide,by decide⟩

theorem splitter_take {α : Type} (a : FiniteProgram.Data α) (h : Head) (out : List Bool) (x : α)
    (tail saved : List Symbol) :
    ∃ n ≤ 5*(encode a x).length+1, (splitter.take 1).Run n
      (bank4 h out (encode a x++tail) saved [] []) () (bank4 h out tail (encode a x++saved) [] []) := by
  simpa only [splitter,bank4_read0,bank4_read1,bank4_read2,bank4_read3,bank4_write0,bank4_write1] using
    splitter.take_run (bank4 h out (encode a x++tail) saved [] []) a x tail (dest:=1) (by decide)
      rfl rfl rfl

theorem splitter_reverse {α : Type} (a : FiniteProgram.Data α) (h : Head) (out : List Bool) (x : α)
    (tail saved : List Symbol) :
    ∃ n ≤ 3*(encode a x).length, splitter.takeReverse.Run n
      (bank4 h out (encode a x++tail) saved [] []) () (bank4 h out tail saved (encode a x).reverse []) := by
  simpa only [splitter,TreeTracks.bank,bank4_write0,bank4_write2,bank4_write3,List.append_nil] using
    splitter.takeReverse_typed (bank4 h out [] saved [] []) a x tail []

end Grid.FiniteLower
