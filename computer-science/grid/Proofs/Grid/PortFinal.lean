import Grid.FiniteLower
import Grid.PortTargets
import Grid.PortCanonical

/-! Ordinary clocked bit machines. The compiler hypothesis in the
interface lemmas is discharged by the finite stack construction. -/
namespace Grid.FiniteLower.Port
open FiniteProgram Languages

theorem compiler : Compiler := by
  intro α β a b f hf
  exact implement hf

theorem bit_machine {f : Bits → Bits} (h : Realized f) : Computes id f :=
  strings compiler h

theorem witness_machine {f : Bits × Bits → Bool} (h : Realized f) :
    Computes paired (fun z => [f z]) := predicate compiler h

theorem proposition17 (full : Bool) :
    Verified (positiveBudget full) ∧ OneAxisHard (positiveBudget full) :=
  ⟨budget_check compiler full,budget_hard compiler full⟩

theorem greedy (full : Bool) : Approximation full := upper compiler full

theorem coNP_hard : NegativeHard := signed compiler

end Grid.FiniteLower.Port
