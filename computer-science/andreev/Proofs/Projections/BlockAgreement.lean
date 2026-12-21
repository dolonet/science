import WordCuts
import OverlapCover

namespace Andreev.Cuts

variable {V R : Type} [Fintype V] [DecidableEq V]

def blockWord (b : V → Fin 7 → V) (x : V → Bool) (i : V) (j : Fin 7) :=
  x (b i j)

theorem block_injective (b : V → Fin 7 → V) (first : ∀ i, b i 0 = i) :
    Function.Injective (blockWord b) := by
  intro x y same
  funext i
  simpa only [blockWord, first] using congrFun (congrFun same i) 0

/-- Each position covered by both sides of the cut has a fixed bit within the record. -/
theorem block_agree (b : V → Fin 7 → V) (j : ℕ) (cuts : WordCuts R (blockWord b) j)
    (x y : V → Bool) (same : cuts.tag x = cuts.tag y) :
    ∀ i ∈ covers b (cuts.part x) ∩ covers b (cuts.part x)ᶜ, x i = y i := by
  obtain ⟨_, z, hz⟩ := cuts.share x y same
  intro i hi
  obtain ⟨left, hleft, l, hl⟩ := mem_covers.mp (Finset.mem_inter.mp hi).1
  obtain ⟨right, hright, r, hr⟩ := mem_covers.mp (Finset.mem_inter.mp hi).2
  have leftBit : z i = x i := by
    have read := congrFun (congrFun hz left) l
    simpa only [Finset.piecewise_eq_of_mem _ _ _ hleft, blockWord, hl] using read
  have rightBit : z i = y i := by
    have read := congrFun (congrFun hz right) r
    simpa only [Finset.piecewise_eq_of_not_mem _ _ _ (Finset.mem_compl.mp hright),
      blockWord, hr] using read
  exact leftBit.symm.trans rightBit

#print axioms Andreev.Cuts.block_injective
#print axioms Andreev.Cuts.block_agree

end Andreev.Cuts
