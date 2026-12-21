import HotWord
import BlockAgreement

namespace Andreev.Cuts

abbrev Pattern := Fin 7 → Bool
abbrev Probe := Fin 7 × Pattern

/-- All seven referenced blocks have one active string, and the block
at port zero agrees with the first bit of each referenced block. -/
def checkBlock (a : Probe → Bool) : Prop :=
  ∃ y : Fin 7 → Pattern, (∀ j u, a (j,u) = decide (y j = u)) ∧ ∀ j, y 0 j = y j 0

variable {V : Type}

theorem check_blocks (b : V → Fin 7 → V) (first : ∀ i, b i 0 = i)
    (data : V × Pattern → Bool) :
    (∀ i, checkBlock (fun p => data (b i p.1,p.2))) ↔
      ∃ x : V → Bool, data = hot (blockWord b x) := by
  constructor
  · intro pass
    unfold checkBlock at pass
    choose y hy link using pass
    change ∀ i j u, data (b i j,u) = decide (y i j = u) at hy
    have read (i : V) (j : Fin 7) : y i j = y (b i j) 0 := by
      have h := hy (b i j) 0 (y i j)
      rw [first, hy i j, decide_eq_true rfl] at h
      exact (of_decide_eq_true h.symm).symm
    let x := fun i => y i 0 0
    have localWord (i : V) : y i 0 = blockWord b x i := by
      funext j
      exact (link i j).trans (congrFun (read i j) 0)
    refine ⟨x,?_⟩
    funext p
    obtain ⟨i,u⟩ := p
    simpa only [first, localWord, hot] using hy i 0 u
  · rintro ⟨x,rfl⟩ i
    refine ⟨fun j => blockWord b x (b i j), fun _ _ => rfl, ?_⟩
    intro j
    simp only [blockWord, first]

#print axioms check_blocks

end Andreev.Cuts
