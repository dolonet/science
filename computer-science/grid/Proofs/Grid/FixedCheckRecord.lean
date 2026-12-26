import Grid.FixedCheckDomains

/-! Exact correspondence at every test in a record. -/
namespace Grid.FixedCheck
open FiniteProgram BudgetVerify
open FiniteProgram.Realized
variable {α : Type} [Data α]

open Verifier Verifier.Loop Verifier.Gate
variable {n N : ℕ}
variable (b : Box) (e : Evidence (volume b.h) (2^volume b.h))

local notation "n₀" => volume b.h
local notation "N₀" => 2^volume b.h
local notation "Ev" => eval (Verifier.Loop.read (table b e))
local notation "Z" => view b e

variable {I : Type} {k j : ℕ} (u : I → Bool) (v : Gate I k) (t : Gate I j)
theorem band : eval u (both v t) = (eval u v && eval u t) := rfl
theorem bor : eval u (either v t) = (eval u v || eval u t) := rfl
theorem bimp : eval u (imp v t) = (!eval u v || eval u t) := rfl
theorem bnand : eval u (nand v t) = (!(eval u v && eval u t)) := rfl
theorem bsame : eval u (same v t) = (eval u v == eval u t) := rfl

theorem same_eq (a : Fin e.count) :
    checkSame Z a.val = Ev (agree _ _ _ _ _ a) := by
  unfold checkSame agree
  apply pairs_eq
  intro p
  rw [bsame,shift_eq]
  congr 1
  apply exists_eq
  intro q
  rw [band,shift_eq,delta_eq]
  rfl

theorem fits_eq (a : Fin e.count) (p : P n₀) :
    fits Z a.val (up p) = Ev (fitsAt _ _ _ _ _ a p) := by
  unfold fits fitsAt
  rw [cells_eq]
  apply every_eq
  intro i
  rw [bimp,bor,black_eq,white_eq]
  congr 1
  apply some_eq
  intro j
  exact delta_eq b e (j,i) p

theorem rule_eq (full : Bool) (a : Fin e.count) :
    rule Z full a.val = Ev (ok _ _ _ _ _ full a) := by
  simp only [rule,ok,band,same_eq,cells_eq]
  congr 1
  refine congrArg₂ Bool.and (every_eq _ (fun i => ?_)) ?_
  · rw [bnand,black_eq,white_eq]; rfl
  refine congrArg₂ Bool.and (some_eq _ (fun i => ?_)) ?_
  · rw [bor,black_eq,white_eq]; rfl
  refine congrArg₂ Bool.and (exists_eq _ _ _ (fun p => ?_)) ?_
  · exact shift_eq b e a p
  apply pairs_eq
  intro p
  rw [band,bimp,bimp,bimp,shift_eq,fits_eq]
  rfl

theorem colour_eq (r : Fin (2^volume b.h)) (i : Fin n₀) (p : P n₀) :
    colour Z r.val i.val (up p) = Ev (Verifier.Loop.colour _ _ _ _ _ r i p) := by
  unfold colour Verifier.Loop.colour
  rw [cells_eq]
  apply some_eq
  intro j
  rw [band,← delta_eq]
  rfl

theorem hit_eq (a : Fin e.count) (r : Fin (2^volume b.h)) :
    hit Z a.val r.val = Ev (Verifier.Loop.hit _ _ _ _ _ a r) := by
  unfold hit Verifier.Loop.hit
  apply exists_eq
  intro p
  rw [band,shift_eq,cells_eq]
  congr 1
  apply every_eq
  intro i
  rw [band,bimp,bnand,black_eq,white_eq,colour_eq]
  rfl

end Grid.FixedCheck
