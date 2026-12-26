import Grid.FiniteLowerFrame

/-! Work-stack routines. The top of a stack is the left end of its
list. Transferring a stack reverses it. Every step uses one primitive. -/
namespace Grid.FiniteLower
open ApproxRun GreedyRun.Control
open GreedyRun.Stacks (Op Trace State)
variable {k : ℕ}

namespace Block

def put (i : Fin k) : List Symbol → Block k Unit
  | [] => pure ()
  | x::xs => (put i xs).sequence (push i x)

theorem put_run (i : Fin k) (xs : List Symbol) (u : Ports k) :
    (put i xs).Run (xs.length+1) u () (u.write i (xs++u.stack i)) := by
  induction xs with
  | nil => simpa [put] using pure_run () u
  | cons a t ih =>
    rw [put]
    have h := push_run i a (u.write i (t++u.stack i))
    change (push i a).Run 1 _ () ((u.write i (t++u.stack i)).write i (a::(u.write i (t++u.stack i)).stack i)) at h
    have h' : (push i a).Run 1 (u.write i (t++u.stack i)) ()
        (u.write i ((a::t)++u.stack i)) := by
      simpa only [Ports.write,Memory.write_same,Memory.write_twice,List.cons_append] using h
    simpa only [List.length_cons,Nat.succ_add] using sequence_run _ _ ih h'

def clearStep (i : Fin k) : Block k (Option Unit) :=
  (pop i).result (fun x => if x.isSome then none else some ())

def clear (i : Fin k) : Block k Unit := (clearStep i).cycle

theorem clear_run (i : Fin k) (s : Ports k) :
    (clear i).Run ((s.stack i).length+1) s () (s.write i []) := by
  have H (l : List Symbol) : (clear i).Run (l.length+1) (s.write i l) () (s.write i []) := by
    induction l with
    | nil =>
      apply cycle_stop
      have ht := pop_run i (s.write i [])
      change (pop i).Run 1 _ ((s.write i []).stack i).head? ((s.write i []).write i ((s.write i []).stack i).tail) at ht
      simpa [clearStep,Ports.write] using (result_run (pop i) (fun x => if x.isSome then none else some ()) ht)
    | cons a t ih =>
      have ht := pop_run i (s.write i (a::t))
      change (pop i).Run 1 _ ((s.write i (a::t)).stack i).head? ((s.write i (a::t)).write i ((s.write i (a::t)).stack i).tail) at ht
      have h : (clearStep i).Run 1 (s.write i (a::t)) none (s.write i t) := by
        simpa [clearStep,Ports.write] using
          (result_run (pop i) (fun x => if x.isSome then none else some ()) ht)
      simpa only [List.length_cons,Nat.succ_add,Nat.add_comm 1] using cycle_more _ h ih
  simpa only [Ports.write_self] using H (s.stack i)

def flipStep (i j : Fin k) : Block k (Option Unit) where
  Label := Option Symbol
  labels := inferInstance
  entry := none
  next := fun q _ => match q with
    | none => .pop i (fun | none => .inr (some ()) | some x => .inl (some x))
    | some a => .push j a (.inr none)

def flip (i j : Fin k) : Block k Unit := (flipStep i j).cycle

theorem flipStep_empty (i j : Fin k) (s : Ports k) (h : s.stack i = []) :
    (flipStep i j).Run 1 s (some ()) s := by
  have he : Function.update s.stack i [] = s.stack := by
    rw [← h,Function.update_eq_self]
  have E : (flipStep i j).machine.step (state (.inl none) s) =
      state (.inr (some ())) s := by
    simp [GreedyRun.Stacks.Machine.step,flipStep,machine,state,h,he]
  rw [Run,← E]
  exact Trace.single rfl

theorem flipStep_cons {i j : Fin k} (h : i ≠ j) (s : Ports k) (a : Symbol) (t : List Symbol)
    (H : s.stack i = a::t) :
    (flipStep i j).Run 2 s none ((s.write i t).write j (a::s.stack j)) := by
  let q := state (Sum.inl (some a) : Option Symbol ⊕ Option Unit) (s.write i t)
  have E : (flipStep i j).machine.step (state (.inl none) s) = q := by
    simp [GreedyRun.Stacks.Machine.step,flipStep,machine,state,H,q,Ports.write,Memory.write]
  have F : (flipStep i j).machine.step q = state (.inr none) ((s.write i t).write j (a::s.stack j)) := by
    simp [GreedyRun.Stacks.Machine.step,flipStep,machine,state,q,Ports.write,Memory.write,Function.update_noteq h.symm]
  unfold Run
  have e : Trace (flipStep i j).machine 1 (state (.inl none) s) q := by rw [← E]; exact .single rfl
  have f : Trace (flipStep i j).machine 1 q (state (.inr none) ((s.write i t).write j (a::s.stack j))) := by rw [← F]; exact .single rfl
  exact e.append f

theorem flip_run {i j : Fin k} (h : i ≠ j) (u : Ports k) :
    (flip i j).Run (2*(u.stack i).length+1) u () ((u.write i []).write j ((u.stack i).reverse++u.stack j)) := by
  have H (xs ys : List Symbol) :
      (flip i j).Run (2*xs.length+1) ((u.write i xs).write j ys) ()
        ((u.write i []).write j (xs.reverse++ys)) := by
    induction xs generalizing ys with
    | nil =>
      simp only [List.length_nil,Nat.mul_zero,Nat.zero_add,List.reverse_nil,List.nil_append]
      apply cycle_stop
      exact flipStep_empty i j _ (by simp [Ports.write,Memory.write_other _ h])
    | cons a t ih =>
      have ea : ((u.write i (a::t)).write j ys).stack i = a::t := by
        simp [Ports.write,Memory.write_other _ h]
      have eb : ((u.write i (a::t)).write j ys).stack j = ys := by simp [Ports.write]
      have ht := flipStep_cons h _ a t ea
      rw [eb,Ports.write_swap (u.write i (a::t)) h.symm,Ports.write_twice,Ports.write_twice] at ht
      have hh := cycle_more _ ht (ih (a::ys))
      rw [show 2*(a::t).length+1 = 2+(2*t.length+1) by simp; omega]
      simpa only [flip,List.reverse_cons,List.append_assoc,List.singleton_append] using hh
  simpa only [Ports.write_self] using H (u.stack i) (u.stack j)

end Block

end Grid.FiniteLower
