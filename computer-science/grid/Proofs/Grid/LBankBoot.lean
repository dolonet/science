import Grid.LBankRestore

/-! No register width, initial count or input size is supplied to
the machine. The scale is fixed once for the program. -/
namespace Grid.LBank
open Closed Code Closed.Register Closed.Macro
open Grid.Register (Expr Op)
open Grid.Register.RSpace (Small allowance need depth allowance_base)
variable {r b : ℕ}

open CircuitRun CircuitTape

theorem initial_zero (i : Fin r) (scale : ℕ) (x : List Bool) :
    initialStore i scale x =
      (bank (.start x) (scale*(x.length+2).size) (fun _ => 0)).setHead
        (.work i) (.start (countInput x [false,true])) := by
  let a := countInput x [false,true]
  have hl : a.length = (x.length+2).size := (bootstrap_digits x).2
  have hd : List.replicate (a.length*scale) false = digits (scale*(x.length+2).size) 0 :=
    digits_of_value (by rw [List.length_replicate,hl,mul_comm]) (little_zeros _)
  unfold initialStore frameStore
  dsimp only
  apply congrArg (Store.mk (.start x))
  funext j
  have hmem : j ∈ (List.finRange r).filter (· ≠ i) ↔ j ≠ i := by
    rw [List.mem_filter]; simp [List.mem_finRange]
  by_cases h : j = i
  · subst j
    rw [if_neg (fun m => hmem.mp m rfl)]
    simp
  · rw [if_pos (hmem.mpr h),hd]; simp [h,bank]

theorem start_fit (r n w : ℕ) (h : n < 2^w) : Fits (atStart r n) w :=
  updates_fit (v:=fun _ => 0) (fun _ => Nat.two_pow_pos w) _ _ h

theorem reduce_start (src : Tape) (r n w : ℕ) (h : n+1 < 2^w) :
    Changes (decrement (reg 0)) src w (atStart r (n+1)) [] (atStart r n) := by
  simpa only [atStart,Function.update_same,Function.update_idem,Nat.add_sub_cancel]
    using dec_changes src w _ (start_fit r _ w h) (reg 0)

def startCode (r scale : ℕ) : Script r :=
  prepare (tmp 0) scale ≫ₛ restore (tmp 0) (reg 0) ≫ₛ decrement (reg 0) ≫ₛ decrement (reg 0)

theorem boot : Boot := by
  intro r scale _ hs
  refine ⟨startCode r scale,fun x => ?_⟩
  let w := scale*(x.length+2).size
  have hw : (x.length+2).size ≤ w := Nat.le_mul_of_pos_left _ hs
  have h : x.length+2 < 2^w := (Nat.lt_size_self _).trans_le (Nat.pow_le_pow_right (by decide) hw)
  have he := prepare_eval (tmp (r:=r) 0) scale x
  rw [initial_zero] at he
  obtain ⟨hv,hl⟩ := bootstrap_digits x
  have hcopy := restore_eval (.start x) (countInput x [false,true]) (hl.trans_le hw)
    (reg_tmp (r:=r) 0 0).symm
  rw [hv] at hcopy
  exact ⟨start_fit r x.length w (by omega),he.seq (hcopy.seq
    ((reduce_start _ r (x.length+1) w h).seq (reduce_start _ r x.length w (by omega))))⟩

end Grid.LBank
