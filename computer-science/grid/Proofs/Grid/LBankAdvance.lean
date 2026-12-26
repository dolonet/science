import Grid.LBankBranch

/-! Loop storage consists of remaining iterations, ceiling, running
value and index, followed by the body's own frame. -/
namespace Grid.LBank
open Closed Code Closed.Register Closed.Macro
open Grid.Register (Expr Op)
open Grid.Register.RSpace (Small allowance need depth allowance_base)
variable {r b : ℕ}

def inside (e : Env b) : Env (b+4) :=
  ⟨e.size,e.packet,(fun i => Nat.casesOn i (b+2) (fun j => Nat.casesOn j (b+3) e.slot)),
    by have := e.hs; omega,by have := e.hp; omega,by
      intro i
      rcases i with _|(_|i)
      · exact Nat.lt_succ_of_lt (by exact Nat.lt_succ_self _)
      · exact Nat.lt_succ_self _
      · exact (e.he i).trans_le (by omega)⟩

theorem Holds.inside {e : Env b} {s : Grid.Register.Store} {v : File r} {i a : ℕ}
    (h : Holds e s v) (hi : v (reg (b+3)) = i) (ha : v (reg (b+2)) = a) :
    Holds (Grid.LBank.inside e) ((s.push i).push a) v := by
  refine ⟨h.1,h.2.1,fun j => ?_⟩
  rcases j with _|(_|j)
  · exact ha
  · exact hi
  · exact h.2.2 j

def advanceLoop (b : ℕ) : Script r :=
  copyLimited (reg (b+4)) (reg (b+2)) ≫ₛ bumpFixed (reg (b+3)) ≫ₛ decrement (reg b)

theorem advance_spec (t : Tape) {w : ℕ} (hb : b+4 < r) (v : File r)
    (hv : Fits v w) (hi : v (reg (b+3))+1 < 2^w) :
    ∃ z : File r, Fits z w ∧ Same b v z ∧ z (reg b) = v (reg b)-1 ∧
      z (reg (b+1)) = v (reg (b+1)) ∧ z (reg (b+2)) = v (reg (b+4)) ∧
      z (reg (b+3)) = v (reg (b+3))+1 ∧ Changes (advanceLoop b) t w v [] z := by
  let u := Function.update v (reg (b+2)) (v (reg (b+4)))
  let y := Function.update u (reg (b+3)) (u (reg (b+3))+1)
  let z := Function.update y (reg b) (y (reg b)-1)
  have ne {i j : ℕ} (a : i ≤ 4) (c : j ≤ 4) (h : i ≠ j) :
      reg (r:=r) (b+i) ≠ reg (b+j) := reg_ne (by omega) (by omega) (by omega)
  have n32 := ne (i:=3) (j:=2) (by decide) (by decide) (by decide)
  have hu : Fits u w := updates_fit hv _ _ (hv _)
  have hh : u (reg (b+3))+1 < 2^w := by simpa [u,n32] using hi
  have hy : Fits y w := updates_fit hu _ _ hh
  have hz : Fits z w := updates_fit hy _ _ ((Nat.sub_le ..).trans_lt (hy _))
  have s₁ : Same (b+2) v u := Same.write _ (by omega) le_rfl _
  have s₂ : Same (b+3) u y := Same.write _ (by omega) le_rfl _
  have s₃ : Same b y z := Same.write _ (by omega) le_rfl _
  have s := s₁.trans (s₂.down (by omega))
  refine ⟨z,hz,(s.down (by omega)).trans s₃,?_,?_,?_,?_,?_⟩
  · simp [z,s b (by omega)]
  · simpa [z,reg_ne (show b+1 < r by omega) (show b < r by omega) (by omega)] using s (b+1) (by omega)
  · simp [z,reg_ne (show b+2 < r by omega) (show b < r by omega) (by omega),s₂ (b+2) (by omega),u]
  · simp [z,y,u,n32,reg_ne (show b+3 < r by omega) (show b < r by omega) (by omega)]
  · exact (copy_changes t w v (reg_ne hb (show b+2 < r by omega) (by omega))).seq
      ((inc_changes t w u hu _ hh).seq (dec_changes t w y hy _))

end Grid.LBank
