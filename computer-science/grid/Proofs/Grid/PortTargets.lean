import Grid.PortBudget
import Grid.FixedNegative

/-! The whole-file greedy approximation, including failure, and a
single reduction per source shared across the indicated sign bounds. -/
namespace Grid.FiniteLower.Port
open FiniteProgram ApproxRun

open BudgetVerify (readRect)
open Languages RectReader Recognize

def Approximation (full : Bool) : Prop :=
  ∃ (M : BitMachine) (K d : ℕ), ∀ x : Bits,
    ((M.run K d x).1 = some [false] ↔ ¬∃ b, readRect x = some b ∧ 0 < b.sides.length) ∧
    ∀ b, readRect x = some b → 0 < b.sides.length →
      ∃ out, (M.run K d x).1 = some (true::out) ∧ GreedyRun.PrintedApprox b full out

theorem upper (compiler : Compiler) (full : Bool) : Approximation full := by
  obtain ⟨M,K,d,h⟩ := reported compiler
    (FixedGreedy.solve_code full (FixedParse.reader_code false))
  refine ⟨M,K,d,fun x => ?_⟩
  have he : (M.run K d x).1 = some (status (FixedGreedy.solve full x)) := h x
  rw [he]
  obtain ⟨hs,hg⟩ := FixedGreedy.solve_result full x
  constructor
  · rw [← hs]; cases FixedGreedy.solve full x <;> simp [status]
  · intro b hb hv
    obtain ⟨out,ho,hr⟩ := hg b hb hv
    rw [ho]; exact ⟨out,rfl,hr⟩

def NegativeHard : Prop :=
  ∀ L : Language, InCoNP L → ∃ (M : BitMachine) (K d : ℕ), ∀ x : Bits,
    ∃ out, (M.run K d x).1 = some out ∧
      Reduction (widthAtMost 3) out (L x) ∧
      ∀ i j, Reduction (signsAtMost (i+2) (j+2)) out (L x)

theorem signed (compiler : Compiler) : NegativeHard := by
  intro L h
  obtain ⟨q,a,S,_,_,hr⟩ := negative_reduction h
  obtain ⟨M,K,d,hk⟩ := strings compiler (FixedSigned.fileOf_code S)
  refine ⟨M,K,d,fun x => ⟨_,hk x,?_⟩⟩
  obtain ⟨out,he,_,h₃,hs⟩ := hr x
  have hh : FixedSigned.fileOf S x = out :=
    Option.some.inj ((FixedSigned.send_exact S x).symm.trans he)
  rw [hh]
  exact ⟨h₃,hs⟩

end Grid.FiniteLower.Port
