import Grid.FixedCookBoundary

namespace Grid.FixedCook
open Complexity.CookTableau MatchCost FiniteProgram
open FiniteProgram.Realized
variable {α β : Type} [Data α] [Data β]
variable {q a r T B : ℕ}

def offset (d : Motion) := (d.delta+1).toNat

def moved (d : Motion) (B p : ℕ) :=
  if 1 ≤ p+offset d ∧ p+offset d ≤ B then some (p+offset d-1) else none

theorem moved_exact (n T : ℕ) (p : Fin (band n T)) (d : Motion) :
    (movedPosition n T p d).map Fin.val = moved d (band n T) p.val := by
  have hoff : (offset d:ℤ) = d.delta+1 := by cases d <;> decide
  simp only [movedPosition,moved,address]
  split
  · next h =>
      rw [if_pos (by unfold band; omega)]
      simp only [position,Option.map_some]
      change some ((p.val:ℤ)-T+d.delta+T).toNat = some (p.val+offset d-1)
      apply congrArg some
      have hh : 0 ≤ (p.val:ℤ)-T+d.delta+T := by omega
      apply Int.ofNat_injective
      change (((p.val:ℤ)-T+d.delta+T).toNat:ℤ) = ((p.val+offset d-1:ℕ):ℤ)
      rw [Int.toNat_of_nonneg hh,Int.ofNat_sub (by omega)]
      omega
  · rw [if_neg (by unfold band; omega)]; rfl

theorem moved_code {b p : α → ℕ} (d : Motion) (hb : Realized b) (hp : Realized p) :
    Realized (fun x => moved d (b x) (p x)) := by
  let v := hp.add (const (offset d))
  apply (((const 1).le v).and (v.le hb) |>.branch (v.sub (const 1)).wrap (const none)).congr
  intro x; simp only [moved,Bool.and_eq_true,decide_eq_true_eq]

def written (u : Instruction q a) (r T B i k p : ℕ) : WideCNF ℕ :=
  let c := (choice q a r T B i k,false)
  let h := (head q T B i p,false)
  [[c,h,(cell q a T B i p u.read.val,true)],[c,h,(cell q a T B (i+1) p u.write.val,true)]] ++
    match moved u.motion B p with
    | none => [[c,h]]
    | some j => [[c,h,(head q T B (i+1) j,true)]]

theorem paint_fires (M : Machine q a r) (n T : ℕ) (i : Fin T) (k : Fin r)
    (p : Fin (band n T)) : paint tag (firesAt M n T i k p) =
      written (M.commands k) r T (band n T) i.val k.val p.val := by
  simp only [firesAt,written,← moved_exact]
  cases movedPosition n T p (M.commands k).motion <;> rfl

end Grid.FixedCook
