import Grid.ClosedGraph

/-! A tail-recursive observation of the closed machine. Arrays make proof
probes practical. They do not enter the finite-tape space statement. -/
namespace Grid.Closed

namespace Machine

structure ArrayStore (r : ℕ) where
  source : Tape
  work : Array Tape
  size_eq : work.size = r

def ArrayStore.init (r : ℕ) (x : List Bool) : ArrayStore r := ⟨Tape.start x,mkArray r (Tape.start []),by simp⟩

def ArrayStore.read (s : ArrayStore r) (i : Fin r) : Tape := s.work.get (Fin.cast s.size_eq.symm i)

def ArrayStore.replace (s : ArrayStore r) (i : Fin r) (t : Tape) : ArrayStore r :=
  ⟨s.source,s.work.set (Fin.cast s.size_eq.symm i) t,by rw [Array.size_set,s.size_eq]⟩

def ArrayStore.store (s : ArrayStore r) : Store r := ⟨s.source,s.read⟩

@[simp] theorem ArrayStore.replace_store (s : ArrayStore r) (i : Fin r) (t : Tape) :
    (s.replace i t).store = s.store.replace i t := by
  have hw (j : Fin r) : (s.replace i t).read j = (s.store.replace i t).work j := by
    change (s.work.set (Fin.cast s.size_eq.symm i) t)[j.val]'(by rw [Array.size_set,s.size_eq]; exact j.isLt) = _
    rw [Array.getElem_set]
    by_cases h : i = j
    · subst j; simp
    · have h' : i.val ≠ j.val := fun e => h (Fin.ext e)
      change (if i.val = j.val then t else s.read j) = _
      simp only [if_neg h',Store.work_replace_other _ _ _ _ (Ne.symm h)]
      rfl
  exact congrArg (Store.mk s.source) (funext hw)

@[simp] theorem ArrayStore.init_store (r : ℕ) (x : List Bool) : (ArrayStore.init r x).store = Store.start r x := by
  have hw (i : Fin r) : (ArrayStore.init r x).read i = Tape.start [] := by simp [ArrayStore.init,ArrayStore.read]
  exact congrArg (Store.mk (Tape.start x)) (funext hw)

def ArrayStore.apply (s : ArrayStore r) : Atom r → ArrayStore r
  | .move .input d => {s with source := d.move s.source}
  | .move (.work i) d => s.replace i (d.move (s.read i))
  | .put i b => s.replace i ((s.read i).put b)
  | .extend i => s.replace i (s.read i).extend
  | .emit _ => s

@[simp] theorem ArrayStore.apply_store (s : ArrayStore r) (a : Atom r) : (s.apply a).store = a.next s.store := by
  cases a with
  | move h d => cases h with
    | input => rfl
    | work i => exact replace_store ..
  | put => exact replace_store ..
  | extend => exact replace_store ..
  | emit => rfl

def observed (m : Machine r) (x : List Bool) (fuel : ℕ) : Option (List Bool × ℕ) :=
  go m.toArray fuel 0 (ArrayStore.init r x) []
where
  go (arr : Array (Instruction r)) : ℕ → ℕ → ArrayStore r → List Bool → Option (List Bool × ℕ)
    | 0,pc,_,out => if pc < arr.size then none else some (out.reverse,pc)
    | fuel+1,pc,s,out =>
      if h : pc < arr.size then
        match arr[pc] with
        | .act op next => go arr fuel next (s.apply op) (op.output.reverse ++ out)
        | .jumpIf b yes no => go arr fuel (if b.eval s.store then yes else no) s out
      else some (out.reverse,pc)

end Machine
end Grid.Closed
