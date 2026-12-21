import NearCompare
import CostPrograms

namespace Andreev.NearTable

open Andreev.Cost DG285.ProgramCost

def pairWord {s j : ℕ} (a b : Fin j → Bool) : Input s :=
  fun i => if h : i.val < j then a ⟨i.val, h⟩
    else if g : i.val < j+j then b ⟨i.val-j, by omega⟩ else false

theorem pair_correct {j s : ℕ} (room : j+j ≤ s) (a b : Fin j → Bool) :
    padded room (@sameWord j) (pairWord a b) ↔ a=b := by
  have leftWord (i : Fin j) : pairWord a b (Fin.castLE room (Fin.castAdd j i)) = a i := by
    simp [pairWord, i.isLt]
  have rightWord (i : Fin j) : pairWord a b (Fin.castLE room (Fin.natAdd j i)) = b i := by
    have hfirst : ¬ j + i.val < j := by omega
    have hsecond : j + i.val < j+j := Nat.add_lt_add_left i.isLt j
    simp [pairWord, Fin.natAdd, hfirst, hsecond]
  have tail (i : Fin s) (hi : j+j ≤ i.val) : pairWord a b i = false := by
    have hfirst : ¬ i.val < j := by omega
    simp [pairWord, hfirst, Nat.not_lt.mpr hi]
  simp only [padded, sameWord, leftWord, rightWord, and_iff_left tail]
  exact ⟨fun h => funext h, fun h i => congrFun h i⟩

theorem pair_mix {j s : ℕ} (a b : Fin j → Bool) (i : Fin s) :
    pairWord a b i = if i.val < j then pairWord a a i else pairWord b b i := by
  by_cases hi : i.val < j <;> simp [pairWord, hi]

theorem equality_test {K : Type} [Field K] [Fintype K] [DecidableEq K]
    {S : Finset K} {s k j : ℕ} {T : Table S s}
    (hu : Universal T k) (hj : 1 ≤ j) (size : 4*j-1 ≤ s) :
    ∃ u, ∀ a b : Fin j → Bool, Accepts T k u (pairWord a b) ↔ a=b := by
  have room : j+j ≤ s := by omega
  obtain ⟨c, hc⟩ := compare_words j hj
  obtain ⟨u, hu⟩ := hu c size room
  have hpred : c.accepted = @sameWord j := funext fun x => propext (hc x)
  exact ⟨u, fun a b => (hu (pairWord a b)).trans (hpred ▸ pair_correct room a b)⟩

#print axioms Andreev.NearTable.pair_correct
#print axioms Andreev.NearTable.pair_mix
#print axioms Andreev.NearTable.equality_test

end Andreev.NearTable
