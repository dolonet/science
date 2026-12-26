import Grid.LBankLoop

/-! A finite closed program for each scalar expression. The number of
work tapes depends on the expression and register layout alone. -/
namespace Grid.LBank
open Closed Code Closed.Register Closed.Macro
open Grid.Register (Expr Op)
open Grid.Register.RSpace (Small allowance need depth allowance_base)
variable {r b : ℕ}

open Grid.Register (iterate)
open Grid.Register.RSpace (closed_run)

theorem built_loop {n c a p : Expr} (hn : Built n) (hc : Built c) (ha : Built a)
    (hp : Built p) : Built (.loop n c a p) := by
  intro r b e hr
  simp only [space,depth] at hr
  have hb : b+4 < r := by omega
  obtain ⟨N,hN⟩ := hn (r:=r) e (by unfold space; omega)
  obtain ⟨C,hC⟩ := hc (r:=r) (e.raise (d:=b+1) (by omega)) (by unfold space; omega)
  obtain ⟨A,hA⟩ := ha (r:=r) (e.raise (d:=b+2) (by omega)) (by unfold space; omega)
  obtain ⟨P,hP⟩ := hp (r:=r) (inside e) (by unfold space; omega)
  refine ⟨N ≫ₛ C ≫ₛ A ≫ₛ erase (reg (b+3)) ≫ₛ repeatPositive (reg b) (bodyStep b P) ≫ₛ
    copyLimited (reg (b+2)) (reg b), fun s m w v hs h hv he => ?_⟩
  let M := allowance n m+allowance c m+allowance a m+4
  change M+(M+1)*(allowance p M+1) < 2^w at h
  have hM : M < 2^w := (Nat.le_add_right ..).trans_lt h
  have hQ : allowance p M < 2^w :=
    (Nat.le_succ _).trans_lt ((Nat.le_mul_of_pos_left _ (Nat.succ_pos M)).trans_lt
      ((Nat.le_add_left ..).trans_lt h))
  have hm : m ≤ M := by have := allowance_base n m; dsimp only [M]; omega
  simp only [need] at hs
  have hns : n.eval s ≤ M := (closed_run n s m (hs.slots (by omega))).1.trans (by dsimp only [M]; omega)
  have hcs : c.eval s ≤ M := (closed_run c s m (hs.slots (by omega))).1.trans (by dsimp only [M]; omega)
  have has : a.eval s ≤ M := (closed_run a s m (hs.slots (by omega))).1.trans (by dsimp only [M]; omega)
  let f := iterate (fun i z => min (c.eval s) (p.eval ((s.push i).push z))) (a.eval s)
  have hf (i : ℕ) : f i ≤ M := by
    cases i
    · exact has
    · exact (min_le_left ..).trans hcs
  have step (i : ℕ) : f (i+1) = min (p.eval ((s.push i).push (f i))) (c.eval s) := min_comm ..
  obtain ⟨u,hu,su,ou,eu⟩ := hN s m w v (hs.slots (by omega)) (by dsimp only [M] at hM; omega) hv he
  obtain ⟨t,ht,st,ot,et⟩ := hC s m w u (hs.slots (by omega)) (by dsimp only [M] at hM; omega)
    hu ((he.same su).raise _)
  have st' := su.trans (st.down (by omega))
  obtain ⟨z,hz,sz,oz,ez⟩ := hA s m w t (hs.slots (by omega)) (by dsimp only [M] at hM; omega)
    ht ((he.same st').raise _)
  let y := Function.update z (reg (b+3)) 0
  have hy : Fits y w := updates_fit hz _ _ (Nat.two_pow_pos w)
  have sy : Same (b+3) z y := Same.write _ (by omega) le_rfl _
  have s₁ := sz.trans (sy.down (by omega))
  have s₂ := st.trans (s₁.down (by omega))
  have s₃ := su.trans (s₂.down (by omega))
  obtain ⟨g,hg,sg,og,eg⟩ := loop_trace hP hb ((hs.slots (by omega)).raise hm) hQ
    (c.eval s) f step hf (n.eval s) 0 (by omega) y hy (he.same s₃)
    ((s₂ _ (by omega)).trans ou) ((s₁ _ (by omega)).trans ot)
    ((sy _ (by omega)).trans oz) (by simp [y])
  rw [zero_add] at og
  have hr' := reg_ne (show b+2 < r by omega) (show b < r by omega) (by omega)
  refine ⟨_,updates_fit hg (reg b) _ (hg (reg (b+2))),
    (s₃.trans sg).trans (Same.write _ (by omega) le_rfl _),?_,?_⟩
  · rw [Function.update_same]; exact og
  · exact eu.seq (et.seq (ez.seq ((erase_changes _ _ z (reg (b+3))).seq
      (eg.eval.seq (copy_changes _ _ g hr')))))

theorem built (p : Expr) : Built p := by
  induction p with
  | lit n => exact built_lit n
  | length => exact built_length
  | slot i => exact built_slot i
  | input _ ih => exact built_unary .input ih
  | peek _ ih => exact built_unary .peek ih
  | digits _ ih => exact built_unary .digits ih
  | op o _ _ hp hq => exact built_op o hp hq
  | branch _ _ _ hp hq hl => exact built_branch hp hq hl
  | loop _ _ _ _ hn hc ha hp => exact built_loop hn hc ha hp

theorem compiler : Compiler := fun p => @built p

end Grid.LBank
