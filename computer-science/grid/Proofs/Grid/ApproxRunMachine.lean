import Grid.ApproxRunCost

/-! A clocked deterministic bit-machine interface for the external
hardness assumption. The approximation reduction is an executable
program constructor, rather than a quantified arbitrary function
that can assert a small cost. -/
namespace Grid.ApproxRun
open Complexity

inductive Mark
  | blank | zero | one

def Mark.bit : Bool → Mark
  | false => .zero
  | true => .one

inductive Move
  | left | stay | right

structure Head where
  left : List Mark
  cell : Mark
  right : List Mark

def Head.readInput (bits : List Bool) : Head :=
  match bits.map Mark.bit with
  | [] => ⟨[],.blank,[]⟩
  | a::as => ⟨[],a,as⟩

def Head.move (t : Head) : Move → Head
  | .stay => t
  | .left => ⟨t.left.tail,t.left.headD .blank,t.cell::t.right⟩
  | .right => ⟨t.cell::t.left,t.right.headD .blank,t.right.tail⟩

structure Instruction (q : ℕ) where
  state : Fin q
  inputMove : Move
  workMove : Move
  write : Mark
  emit : Option Bool

structure BitMachine where
  states : ℕ
  start : Fin states
  halt : Fin states → Bool
  next : Fin states → Mark → Mark → Instruction states

structure Execution (M : BitMachine) where
  state : Fin M.states
  input : Head
  work : Head
  reverseOutput : List Bool

def BitMachine.initial (M : BitMachine) (bits : List Bool) : Execution M :=
  ⟨M.start,Head.readInput bits,⟨[],.blank,[]⟩,[]⟩

def BitMachine.step (M : BitMachine) (s : Execution M) : Execution M :=
  let a := M.next s.state s.input.cell s.work.cell
  let work := {s.work with cell := a.write}
  let written := match a.emit with | none => s.reverseOutput | some b => b::s.reverseOutput
  ⟨a.state,s.input.move a.inputMove,work.move a.workMove,written⟩

theorem BitMachine.step_length (M : BitMachine) (s : Execution M) :
    (M.step s).reverseOutput.length ≤ s.reverseOutput.length+1 := by
  unfold BitMachine.step
  dsimp only
  cases (M.next s.state s.input.cell s.work.cell).emit <;> simp

def BitMachine.simulate (M : BitMachine) : ℕ → Execution M → Option (List Bool)
  | 0,s => if M.halt s.state then some s.reverseOutput.reverse else none
  | j+1,s =>
    if M.halt s.state then some s.reverseOutput.reverse else M.simulate j (M.step s)

theorem BitMachine.simulate_length (M : BitMachine) (fuel : ℕ) (s : Execution M)
    (out : List Bool) (h : M.simulate fuel s = some out) :
    out.length ≤ s.reverseOutput.length+fuel := by
  induction fuel generalizing s with
  | zero =>
    simp only [BitMachine.simulate] at h
    split at h
    · have h' := congrArg List.length (Option.some.inj h)
      rw [List.length_reverse] at h'
      omega
    · contradiction
  | succ fuel ih =>
    simp only [BitMachine.simulate] at h
    split at h
    · have h' := congrArg List.length (Option.some.inj h)
      rw [List.length_reverse] at h'
      omega
    · have h' := ih _ h
      have hs := M.step_length s
      omega

def BitMachine.run (M : BitMachine) (c d : ℕ) : Runner := fun bits =>
  let fuel := c*(bits.length+1)^d
  (M.simulate fuel (M.initial bits),fuel+1)

theorem BitMachine.polynomial (M : BitMachine) (c d : ℕ) : Polynomial (M.run c d) := by
  constructor
  · refine ⟨c+1,d,fun bits => ?_⟩
    have hh := Nat.one_le_pow d (bits.length+1) (Nat.succ_pos _)
    change c*(bits.length+1)^d+1 ≤ (c+1)*(bits.length+1)^d
    rw [Nat.add_mul,one_mul]
    exact Nat.add_le_add_left hh _
  · intro bits out h
    have hl := M.simulate_length _ _ out h
    exact (by simpa only [BitMachine.initial,List.length_nil,zero_add] using hl :
      out.length ≤ c*(bits.length+1)^d).trans (Nat.le_succ _)

/-- Finite machine code, together with the verified bit-list wrapper.
The finite catalogue is constant data in a program. -/
inductive Program
  | clocked (M : BitMachine) (c d : ℕ)
  | guarded (cap : ℕ) (small : Catalogue) (source : Program)

def Program.execute : Program → Runner
  | .clocked M c d => M.run c d
  | .guarded cap small source => transfer cap small source.execute

theorem Program.polynomial (p : Program) : Polynomial p.execute := by
  induction p with
  | clocked M c d => exact M.polynomial c d
  | guarded cap small source ih => exact transfer_polynomial ih _ _

theorem executable_transfer {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1)
    (full : Bool) (p : Program) (h : TemplateApprox full ε p.execute) :
    ∃ ans : Program, Polynomial ans.execute ∧ DnfApprox (ε/2) ans.execute := by
  let cap := Row.approximationThreshold ε
  let C := computedCatalogue cap
  let ans : Program := .guarded cap C p
  exact ⟨ans,ans.polynomial,transfer_approx hε hε' le_rfl C (computedCatalogue_exact cap) full p.execute h⟩

/-- Khot–Saket is supplied for executable programs in this model.
The external premise is restricted to programs, with no arbitrary
functions or self-declared running times in the conclusion it consumes. -/
theorem conditional_lower_bound (NPInDeterministicQuasipolynomial : Prop)
    (khotSaket : ∀ δ : ℝ, 0 < δ → δ < 1 →
      (∃ ans : Program, Polynomial ans.execute ∧ DnfApprox δ ans.execute) →
        NPInDeterministicQuasipolynomial)
    {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1) (full : Bool)
    (h : ∃ p : Program, TemplateApprox full ε p.execute) :
    NPInDeterministicQuasipolynomial := by
  obtain ⟨p,hp⟩ := h
  exact khotSaket (ε/2) (by linarith) (by linarith) (executable_transfer hε hε' full p hp)

end Grid.ApproxRun
