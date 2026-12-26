import Grid.PortInterface

/-! Charge the incoming bits, the compiled body and the outgoing
symbols in a single stack execution. Output size follows from the
trace since a step can push at most one symbol. -/
namespace Grid.FiniteLower.Port
open ApproxRun GreedyRun.Control
open GreedyRun.Stacks (Op Trace State Machine)
variable {k : ℕ}

open FiniteProgram
variable {α β : Type} [a : Data α] [b : Data β] {f : α → β}
variable (S : Source α) (P : Implementation f) (bits : Bool)

def transmit (x : β) := (encode b x).bind (send bits)

def assembled : Block (P.extra+2) Unit :=
  (S.read P.extra).sequence (P.code.sequence (write 1 bits))

def allowance (m : ℕ) :=
  let work := P.factor*(2*m+1)^P.exponent
  6*m+6+(work+(3*(coefficient a*(2*m+1)+work)+1))

theorem stored {x : α} {y : β} {h : Head} {n : ℕ}
    (ht : P.code.Run n ⟨h,startStack P.extra a x,[]⟩ () ⟨h,endStack P.extra b y,[]⟩) :
    (encode b y).length ≤ (encode a x).length + n := by
  have hh : GreedyRun.Stacks.Bounded
      (Block.state (.inl P.code.entry : P.code.Label ⊕ Unit)
        ⟨h,startStack P.extra a x,[]⟩) (encode a x).length := by
    intro j
    change (loaded 0 (encode a x) j).length ≤ _
    by_cases hj : j = 0
    · subst j; rw [loaded_here]
    · simp [loaded,blank,Function.update_noteq hj]
  have hc := final_bound ht hh 1
  change (loaded (1 : Fin (P.extra+2)) (encode b y) 1).length ≤ _ at hc
  rwa [loaded_here] at hc

theorem single_run (x : α) : ∃ n ≤ allowance P (S.input x).length, ∃ h : Head,
    (assembled S P bits).Run n ⟨Head.readInput (S.input x),blank (P.extra+2),[]⟩ ()
      ⟨h,blank (P.extra+2),(transmit bits (f x)).reverse⟩ := by
  obtain ⟨r,hr,h,hin⟩ := S.runs P.extra x
  obtain ⟨u,hu,hmid⟩ := P.runs x h []
  have hout := write_run (1 : Fin (P.extra+2)) bits (encode b (f x)) h []
  rw [List.append_nil] at hout
  have hh := S.width_le x
  have hv := hu.trans (Nat.mul_le_mul_left P.factor (Nat.pow_le_pow_left (Nat.succ_le_succ hh) _))
  have hl := (stored P hmid).trans (Nat.add_le_add
    ((upper_length a x).trans (Nat.mul_le_mul_left _ (Nat.succ_le_succ hh))) hv)
  refine ⟨_,?_,h,Block.sequence_run _ _ hin (Block.sequence_run _ _ hmid hout)⟩
  exact Nat.add_le_add hr (Nat.add_le_add hv
    (Nat.succ_le_succ (Nat.mul_le_mul_left _ hl)))

end Grid.FiniteLower.Port
