import Grid.FixedCheckRead

/-! Interpretation of the loop domains and coordinate comparison
against the indexed gate program. -/
namespace Grid.FixedCheck
open FiniteProgram BudgetVerify
open FiniteProgram.Realized
variable {α : Type} [Data α]

open Verifier Verifier.Loop Verifier.Gate
variable {n N : ℕ}
variable (b : Box) (e : Evidence (volume b.h) (2^volume b.h))

local notation "n₀" => volume b.h
local notation "N₀" => 2^volume b.h
local notation "Z" => view b e

def table := indexed b.h b.budget.get b.rowBit e.get
local notation "Ev" => eval (Verifier.Loop.read (table b e))

variable {I : Type} {k : ℕ} (u : I → Bool)

theorem every_eq {g : ℕ → Bool} {v : Fin n → Gate I k}
    (h : ∀ i, g i.val = eval u (v i)) :
    (List.range n).all g = eval u (over v) := by
  apply Bool.eq_iff_iff.mpr
  rw [all_fin,eval_over]
  simp only [h]

theorem some_eq {g : ℕ → Bool} {v : Fin n → Gate I k}
    (h : ∀ i, g i.val = eval u (v i)) :
    (List.range n).any g = eval u (found v) := by
  apply Bool.eq_iff_iff.mpr
  rw [any_fin,eval_found]
  simp only [h]

theorem pairs_eq {g : Pair → Bool} {v : P n₀ → Gate I k}
    (h : ∀ i, g (up i) = eval u (v i)) :
    allPairs Z g = eval u (pairs v) := by
  unfold allPairs pairs
  rw [cells_eq]
  exact every_eq _ (fun i => every_eq _ (fun j => h (i,j)))

theorem exists_eq {g : Pair → Bool} {v : P n₀ → Gate I k}
    (h : ∀ i, g (up i) = eval u (v i)) :
    anyPair Z g = eval u (existsPair v) := by
  unfold anyPair existsPair
  rw [cells_eq]
  exact some_eq _ (fun i => some_eq _ (fun j => h (i,j)))

theorem delta_eq (p q : P n₀) :
    delta Z (up p) (up q) = Ev (diff _ _ _ _ _ p q) := by
  unfold delta diff
  apply every_eq
  intro i
  simp only [up,view,load,eval_bit,Verifier.Loop.read,table,indexed,digit_spec]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq,Box.h,← axis_value]
  omega

end Grid.FixedCheck
