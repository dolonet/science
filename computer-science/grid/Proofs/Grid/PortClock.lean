import Grid.PortAssemble

/-! A single ordinary bit machine and polynomial deadline for every
supplied stack implementation, including its input and output phases. -/
namespace Grid.FiniteLower.Port
open ApproxRun GreedyRun.Control
open GreedyRun.Stacks (Op Trace State Machine)
variable {k : ℕ}

open FiniteProgram BudgetRun
open GreedyRun.Stacks (toBit tapeClock Cell toBit_simulate)
variable {α β : Type} [a : Data α] [b : Data β] {f : α → β}
variable (S : Source α) (P : Implementation f) (bits : Bool)

theorem allowance_poly : HasBound (fun n _ => allowance P n) := by
  have hh := bound_add (bound_mul (bound_const 2) bound_first) (bound_const 1)
  have hc := bound_mul (bound_const P.factor) (bound_pow P.exponent hh)
  have ho := bound_add (bound_mul (bound_const (coefficient a)) hh) hc
  exact bound_add (bound_add (bound_mul (bound_const 6) bound_first) (bound_const 6))
    (bound_add hc (bound_add (bound_mul (bound_const 3) ho) (bound_const 1)))

theorem deadline (c : ℕ) :
    ∃ K d : ℕ, ∀ n r, r ≤ allowance P n → tapeClock r * c ≤ K*(n+1)^d := by
  have hh := allowance_poly P
  have hr := bound_add (bound_mul (bound_const 2) hh) (bound_const 4)
  have ht := bound_add (bound_const 1) (bound_mul hh hr)
  obtain ⟨K,d,h⟩ := bound_mul ht (bound_const c)
  refine ⟨K,d,fun n r he => le_trans ?_ (h n 0)⟩
  exact Nat.mul_le_mul_right _ (Nat.add_le_add_left (Nat.mul_le_mul he
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ he) _)) _)

def Computes (u : α → List Bool) (v : α → List Bool) :=
  ∃ (M : BitMachine) (K d : ℕ), ∀ x, (M.run K d (u x)).1 = some (v x)

theorem ordinary : Computes S.input (fun x => transmit bits (f x)) := by
  let R := assembled S P bits
  let c := 1+3*GreedyRun.BlockCode.width (Cell Symbol (P.extra+2))
  obtain ⟨K,d,h⟩ := deadline P c
  refine ⟨toBit R.machine,K,d,fun x => ?_⟩
  obtain ⟨n,hn,H,hr⟩ := single_run S P bits x
  refine toBit_simulate R.machine (S.input x) (transmit bits (f x)) n ?_ _ (h _ _ hn)
  have hu := Trace.result hr rfl 0
  simpa only [Nat.add_zero,Block.state,List.reverse_reverse] using hu

end Grid.FiniteLower.Port
