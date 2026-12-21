import TourCompletion
import WordCuts

namespace Andreev.Cuts

open scoped Classical

variable {V R : Type} [Fintype V] [DecidableEq V] {root : V} {j : ℕ}

/-- A record fiber embeds in the two families of completions of a fixed tour. -/
theorem tour_fiber (cuts : WordCuts R (nextCity root) j) (hj : 0 < j)
    (hlt : j < Fintype.card V) (r : R) :
    Fintype.card {x // cuts.tag x = r} ≤
      (j - 1).factorial * (Fintype.card V - j - 1).factorial := by
  let Fiber := {x // cuts.tag x = r}
  by_cases h : Nonempty Fiber
  · obtain ⟨t⟩ := h
    let I := cuts.part t.val
    have cardI : I.card = j := cuts.size t.val
    have cardCompl : Iᶜ.card = Fintype.card V - j := by
      rw [Finset.card_compl, cardI]
    have same (x : Fiber) : cuts.tag x.val = cuts.tag t.val :=
      x.property.trans t.property.symm
    have left (x : Fiber) :
        ∃ u, nextCity root u = I.piecewise (nextCity root x.val) (nextCity root t.val) := by
      obtain ⟨partEq, u, hu⟩ := cuts.share x.val t.val (same x)
      rw [partEq] at hu
      exact ⟨u, hu⟩
    choose u hu using left
    choose v hv using fun x : Fiber => (cuts.share t.val x.val (same x).symm).2
    let split (x : Fiber) : Completions I t.val × Completions Iᶜ t.val :=
      ⟨⟨u x, fun a ha => by
          change nextCity root (u x) a = nextCity root t.val a
          rw [hu x, Finset.piecewise_eq_of_not_mem _ _ _ ha]⟩,
       ⟨v x, fun a ha => by
          have haI : a ∈ I := by simpa using ha
          change nextCity root (v x) a = nextCity root t.val a
          rw [hv x, Finset.piecewise_eq_of_mem _ _ _ haI]⟩⟩
    have inj : Function.Injective split := by
      intro x y heq
      apply Subtype.ext
      apply next_injective root
      funext a
      by_cases ha : a ∈ I
      · have eq : u x = u y := congrArg (fun z => z.1.val) heq
        have atA : nextCity root (u x) a = nextCity root (u y) a :=
          congrArg (fun z => nextCity root z a) eq
        rwa [hu x, hu y, Finset.piecewise_eq_of_mem _ _ _ ha,
          Finset.piecewise_eq_of_mem _ _ _ ha] at atA
      · have eq : v x = v y := congrArg (fun z => z.2.val) heq
        have atA : nextCity root (v x) a = nextCity root (v y) a :=
          congrArg (fun z => nextCity root z a) eq
        rwa [hv x, hv y, Finset.piecewise_eq_of_not_mem _ _ _ ha,
          Finset.piecewise_eq_of_not_mem _ _ _ ha] at atA
    have bound := Fintype.card_le_of_injective split inj
    rw [Fintype.card_prod] at bound
    have posCompl : 0 < Iᶜ.card := by rw [cardCompl]; omega
    refine bound.trans (Nat.mul_le_mul ?_ ?_)
    · simpa only [cardI] using completion_bound I t.val (cardI.symm ▸ hj)
    · simpa only [cardCompl] using completion_bound Iᶜ t.val posCompl
  · letI : IsEmpty Fiber := ⟨fun x => h ⟨x⟩⟩
    exact (Fintype.card_eq_zero (α := Fiber)).le.trans (Nat.zero_le _)

#print axioms Andreev.Cuts.tour_fiber

end Andreev.Cuts
