import Grid.LBankDivide

/-! Comparisons and branch selection with the same preserved prefix. -/
namespace Grid.LBank
open Closed Code Closed.Register Closed.Macro
open Grid.Register (Expr Op)
open Grid.Register.RSpace (Small allowance need depth allowance_base)
variable {r b : ℕ}

def cmp (r : ℕ) : Comparison (r+10) := ⟨_,scratch_inj 3 (by decide)⟩

inductive Rel | eq | le | lt

def Rel.check (a : ℕ) (d : Fin (r+10)) : Rel → Script r
  | .eq => (cmp r).checkEQ (reg a) d
  | .le => (cmp r).checkLE (reg a) d
  | .lt => (cmp r).checkLT (reg a) d

def Rel.test : Rel → ℕ → ℕ → Bool
  | .eq,x,y => decide (x = y)
  | .le,x,y => decide (x ≤ y)
  | .lt,x,y => decide (x < y)

def compareAt (a j : ℕ) (l : Rel) : Script r :=
  erase (cmp r).flag ≫ₛ l.check a (reg j)

theorem compare_spec (src : Tape) (w : ℕ) (v : File r) (hw : 0 < w) (hv : Fits v w)
    (a j : ℕ) (l : Rel) :
    ∃ u : File r, Fits u w ∧ Same r v u ∧ u (cmp r).flag = (l.test (v (reg a)) (v (reg j))).toNat ∧
      Changes (compareAt a j l) src w v [] u := by
  let d := cmp r
  let z := Function.update v d.flag 0
  have hz : Fits z w := updates_fit hv _ _ (Nat.two_pow_pos w)
  have he (i : ℕ) : d.Other (reg i) := fun k => reg_tmp i (Fin.castLE (by decide) k)
  have keep (i : ℕ) : z (reg i) = v (reg i) := by
    have hi : reg i ≠ d.flag := he i 0
    simp [z,hi]
  have hf : z d.flag < 2 := by simp [z]
  have h : ∃ u, d.Result z u w (l.test (z (reg a)) (z (reg j))) ∧
      Changes (l.check a (reg j)) src w z [] u := by
    cases l with
    | eq => exact d.checkEQ_changes src w z hz hw hf (he a) (he j)
    | le => exact d.checkLE_changes src w z hz hw hf (he a) (he j)
    | lt => exact d.checkLT_changes src w z hz hw hf (he a) (he j)
  obtain ⟨u,⟨hu,ho,hs⟩,hE⟩ := h
  rw [keep,keep] at ho
  exact ⟨u,hu,fun i _ => (hs _ (he i)).trans (keep i),ho,(erase_changes src w v d.flag).seq hE⟩

def relation (l : Rel) (b j : ℕ) : Script r :=
  compareAt b j l ≫ₛ takeTemp (cmp r).flag b

theorem rel_spec (l : Rel) (b j : ℕ) :
    Realizes (relation (r:=r) l b j) b j (fun x y => (l.test x y).toNat) := by
  intro src w v hw hv hb _
  obtain ⟨u,hu,hs,hq,he⟩ := compare_spec src w v hw hv b j l
  exact Writes.take hu hb (hs.down hb.le) he (reg_tmp b 0).symm hq

end Grid.LBank
