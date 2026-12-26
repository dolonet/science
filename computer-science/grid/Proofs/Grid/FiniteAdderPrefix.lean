import Grid.FiniteAdderRipple
import Grid.FiniteLowerStackOps

/-! Move the interior of a number in reverse order. The terminating
bracket is consumed, and the rest of the source stack is retained. -/
namespace Grid.FiniteAdder
open FiniteLower ApproxRun GreedyRun.Control
open GreedyRun.Stacks (Trace)
variable {k : ℕ}

namespace Prefix

def step (i j : Fin k) : Block k (Option Unit) where
  Label := Option Symbol
  labels := inferInstance
  entry := none
  next := fun q _ => match q with
    | none => .pop i (fun
      | none | some .closeTree => .inr (some ())
      | some x => .inl (some x))
    | some a => .push j a (.inr none)

def take (i j : Fin k) : Block k Unit := (step i j).cycle

theorem done (i j : Fin k) (s : Ports k) (t : List Symbol) (H : s.stack i = .closeTree::t) :
    (step i j).Run 1 s (some ()) (s.write i t) := by
  have E : (step i j).machine.step (Block.state (.inl none) s) =
      Block.state (.inr (some ())) (s.write i t) := by
    simp [GreedyRun.Stacks.Machine.step,step,Block.machine,Block.state,H,Ports.write,Memory.write]
  rw [Block.Run,← E]
  exact Trace.single rfl

theorem one {i j : Fin k} (h : i ≠ j) (s : Ports k) (a : Symbol) (t : List Symbol)
    (H : s.stack i = a::t) (ha : a ≠ .closeTree) :
    (step i j).Run 2 s none ((s.write i t).write j (a::s.stack j)) := by
  let q := Block.state (.inl (some a) : Option Symbol ⊕ Option Unit) (s.write i t)
  have E : (step i j).machine.step (Block.state (.inl none) s) = q := by
    cases a <;> simp [GreedyRun.Stacks.Machine.step,step,Block.machine,Block.state,H,q,Ports.write,Memory.write,ha] at *
  have F : (step i j).machine.step q = Block.state (.inr none) ((s.write i t).write j (a::s.stack j)) := by
    simp [GreedyRun.Stacks.Machine.step,step,Block.machine,Block.state,q,Ports.write,Memory.write,
      Function.update_noteq h.symm]
  have e : Trace (step i j).machine 1 (Block.state (.inl none) s) q := by rw [← E]; exact .single rfl
  have f : Trace (step i j).machine 1 q (Block.state (.inr none) ((s.write i t).write j (a::s.stack j))) := by
    rw [← F]
    exact .single rfl
  exact e.append f

theorem take_run {i j : Fin k} (h : i ≠ j) (s : Ports k) (xs rest : List Symbol)
    (hs : s.stack i = xs++Symbol.closeTree::rest)
    (H : ∀ a ∈ xs, a ≠ Symbol.closeTree) :
    (take i j).Run (2*xs.length+1) s () ((s.write i rest).write j (xs.reverse++s.stack j)) := by
  have aux (w acc : List Symbol) (hb : ∀ a ∈ w, a ≠ Symbol.closeTree) :
      (take i j).Run (2*w.length+1) ((s.write i (w++Symbol.closeTree::rest)).write j acc) ()
        ((s.write i rest).write j (w.reverse++acc)) := by
    induction w generalizing acc with
    | nil =>
      simp only [List.length_nil,Nat.mul_zero,Nat.zero_add,List.reverse_nil,List.nil_append]
      apply Block.cycle_stop
      have hh := done i j ((s.write i (Symbol.closeTree::rest)).write j acc) rest
        (by simp [Ports.write,Memory.write_other _ h])
      rwa [Ports.write_swap (s.write i (Symbol.closeTree::rest)) h.symm,Ports.write_twice] at hh
    | cons a t ih =>
      let q := (s.write i ((a::t)++Symbol.closeTree::rest)).write j acc
      have ea : q.stack i = a::(t++Symbol.closeTree::rest) := by
        simp [q,Ports.write,Memory.write_other _ h]
      have eb : q.stack j = acc := by simp [q,Ports.write]
      have ht := one h q a (t++Symbol.closeTree::rest) ea (hb _ (List.mem_cons_self ..))
      rw [eb] at ht
      dsimp only [q] at ht
      rw [Ports.write_swap (s.write i ((a::t)++Symbol.closeTree::rest)) h.symm,
        Ports.write_twice,Ports.write_twice] at ht
      have H' := Block.cycle_more _ ht (ih (a::acc) (fun u hu => hb u (List.mem_cons_of_mem _ hu)))
      simpa only [List.reverse_cons,List.append_assoc,List.singleton_append,
        show 2*(a::t).length+1 = 2+(2*t.length+1) by simp; omega] using H'
  have Hr := aux xs (s.stack j) H
  rwa [← hs,Ports.write_self,Ports.write_self] at Hr

theorem symbols_not_closed (w : List Bool) :
    ∀ a ∈ symbols w, a ≠ Symbol.closeTree := by
  intro a ha
  obtain ⟨b,_,rfl⟩ := List.mem_map.mp ha
  cases b <;> decide

end Prefix
end Grid.FiniteAdder
