import Grid.FiniteAdderExtract

/-! Drop the high zeroes from a reverse digit stack and form the
canonical bracketed output. The scratch track is empty on exit. -/
namespace Grid.FiniteAdder
open FiniteLower ApproxRun GreedyRun.Control
open GreedyRun.Stacks (Trace)
variable {k : ℕ}

namespace Trim

def step (i : Fin k) : Block k (Option Unit) where
  Label := Bool
  labels := inferInstance
  entry := false
  next := fun go _ =>
    if go then .push i .one (.inr (some ()))
    else .pop i (fun
      | some .zero => .inr none
      | some .one => .inl true
      | _ => .inr (some ()))

def run (i : Fin k) : Block k Unit := (step i).cycle

theorem empty (i : Fin k) (s : Ports k) (hs : s.stack i = []) :
    (step i).Run 1 s (some ()) (s.write i []) := by
  have E : (step i).machine.step (Block.state (.inl false) s) =
      Block.state (.inr (some ())) (s.write i []) := by
    simp [step,Block.machine,Block.state,GreedyRun.Stacks.Machine.step,hs,Ports.write,Memory.write]
  rw [Block.Run,← E]
  exact Trace.single rfl

theorem zero (i : Fin k) (s : Ports k) (w : List Symbol) (hs : s.stack i = .zero::w) :
    (step i).Run 1 s none (s.write i w) := by
  have E : (step i).machine.step (Block.state (.inl false) s) = Block.state (.inr none) (s.write i w) := by
    simp [step,Block.machine,Block.state,GreedyRun.Stacks.Machine.step,hs,Ports.write,Memory.write]
  rw [Block.Run,← E]
  exact Trace.single rfl

theorem one (i : Fin k) (s : Ports k) (w : List Symbol) (hs : s.stack i = .one::w) :
    (step i).Run 2 s (some ()) (s.write i (.one::w)) := by
  let t := Block.state (.inl true : Bool ⊕ Option Unit) (s.write i w)
  have E : (step i).machine.step (Block.state (.inl false) s) = t := by
    simp [t,step,Block.machine,Block.state,GreedyRun.Stacks.Machine.step,hs,Ports.write,Memory.write]
  have F : (step i).machine.step t = Block.state (.inr (some ())) (s.write i (.one::w)) := by
    have H := Ports.write_twice s i w (.one::w)
    have hw : (s.write i w).stack i = w := Memory.write_same ..
    simp only [t,step,Block.machine,Block.state,GreedyRun.Stacks.Machine.step,if_true,hw]
    exact congrArg (Block.state (.inr (some ()) : Bool ⊕ Option Unit)) H
  have h₀ : Trace (step i).machine 1 _ t := by rw [← E]; exact .single rfl
  have h₁ : Trace (step i).machine 1 t (Block.state (.inr (some ())) (s.write i (.one::w))) := by
    rw [← F]
    exact .single rfl
  exact h₀.append h₁

theorem trace (i : Fin k) (s : Ports k) (w : List Bool) (hs : s.stack i = symbols w) :
    ∃ n ≤ w.length+2, (run i).Run n s () (s.write i (symbols (trimHigh w))) := by
  induction w generalizing s with
  | nil => exact ⟨1,by omega,Block.cycle_stop _ (empty i s hs)⟩
  | cons a w ih =>
    cases a
    · have h₀ := zero i s (symbols w) hs
      obtain ⟨n,hn,h₁⟩ := ih (s.write i (symbols w)) (Memory.write_same ..)
      have H := Block.cycle_more (step i) h₀ h₁
      rw [Ports.write_twice] at H
      exact ⟨1+n,by simp only [List.length_cons]; omega,H⟩
    · exact ⟨2,by omega,Block.cycle_stop _ (one i s (symbols w) hs)⟩

end Trim

def number : Block stacks Unit :=
  (((Trim.run work).sequence (Block.push target .closeTree)).sequence (Block.flip work target)).sequence
    (Block.push target .openTree)

theorem number_run (h : Head) (o : List Bool) (w : List Bool) :
    ∃ n ≤ 3*w.length+5, number.Run n (frame h o [] [] [] (symbols w) []) ()
      (frame h o [] (encode .num (Pipeline.Binary.value w.reverse)) [] [] []) := by
  let p := symbols (trimHigh w)
  obtain ⟨n,hn,h₀⟩ := Trim.trace work (frame h o [] [] [] (symbols w) []) w rfl
  rw [write_work] at h₀
  have h₁ : (Block.push target .closeTree).Run 1 (frame h o [] [] [] p []) ()
      (frame h o [] [.closeTree] [] p []) := by
    have H := Block.push_run target .closeTree (frame h o [] [] [] p [])
    change (Block.push target .closeTree).Run 1 (frame h o [] [] [] p []) ()
      ((frame h o [] [] [] p []).write target [.closeTree]) at H
    simpa only [write_target] using H
  have h₂ := Block.flip_run (i:=work) (j:=target) (by decide)
    (frame h o [] [.closeTree] [] p [])
  simp only [work_frame,target_frame,write_work,write_target] at h₂
  have h₃ : (Block.push target .openTree).Run 1 (frame h o [] (p.reverse++[.closeTree]) [] [] []) ()
      (frame h o [] (.openTree::(p.reverse++[.closeTree])) [] [] []) := by
    have H := Block.push_run target .openTree (frame h o [] (p.reverse++[.closeTree]) [] [] [])
    change (Block.push target .openTree).Run 1 (frame h o [] (p.reverse++[.closeTree]) [] [] []) ()
      ((frame h o [] (p.reverse++[.closeTree]) [] [] []).write target (.openTree::(p.reverse++[.closeTree]))) at H
    simpa only [write_target] using H
  have hE : .openTree::(p.reverse++[.closeTree]) =
      encode .num (Pipeline.Binary.value w.reverse) := by
    change .openTree::((symbols (trimHigh w)).reverse++[.closeTree]) =
      .openTree::(symbols (BudgetVerify.checkedDigits (Pipeline.Binary.value w.reverse))++[.closeTree])
    rw [← symbols_reverse,trimHigh_word]
  rw [hE] at h₃
  have Hp := trimHigh_length w
  have Hl : p.length ≤ w.length := by simpa only [p,symbols,List.length_map] using Hp
  exact ⟨n+1+(2*p.length+1)+1,by omega,
    Block.sequence_run _ _ (Block.sequence_run _ _ (Block.sequence_run _ _ h₀ h₁) h₂) h₃⟩

def clearAndPut (v : List Symbol) : Block stacks Unit :=
  (Block.clear work).sequence (Block.put target v)

theorem clearAndPut_run (h : Head) (o : List Bool) (w v : List Symbol) :
    (clearAndPut v).Run (w.length+1+(v.length+1)) (frame h o [] [] [] w []) () (frame h o [] v [] [] []) := by
  have h₀ := Block.clear_run work (frame h o [] [] [] w [])
  have h₁ := Block.put_run target v (frame h o [] [] [] [] [])
  simp only [work_frame,write_work] at h₀
  simp only [target_frame,List.append_nil,write_target] at h₁
  exact Block.sequence_run _ _ h₀ h₁

end Grid.FiniteAdder
