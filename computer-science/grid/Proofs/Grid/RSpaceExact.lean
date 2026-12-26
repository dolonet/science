import Grid.RSpaceBinary

/-! Run the closed expression controller with all live work words
bounded throughout its exact trace. The three loop prologue expressions
are evaluated in the original environment, before any iteration. -/
namespace Grid.Register.RSpace

theorem evaluates_loop (n b a p : Expr) (hn : Evaluates n) (hb : Evaluates b)
    (ha : Evaluates a) (hp : Evaluates p) : Evaluates (.loop n b a p) := by
  intro I regs k m cap hi hm hk hc
  let e := Expr.loop n b a p
  let d := depth e
  let pre := allowance n m+allowance b m+allowance a m+4
  let count := n.eval (I.store regs)
  let ceiling := b.eval (I.store regs)
  let start := a.eval (I.store regs)
  let fn := Frame.count b a p regs
  let fb := Frame.cap count a p regs
  let fa := Frame.start count ceiling p regs
  have hpre : pre ≤ allowance e m := Nat.le_add_right ..
  have hcap : pre ≤ cap := hpre.trans hc
  have hnC : allowance n m ≤ cap := (by dsimp only [pre] at hcap; omega)
  have hbC : allowance b m ≤ cap := (by dsimp only [pre] at hcap; omega)
  have haC : allowance a m ≤ cap := (by dsimp only [pre] at hcap; omega)
  have hmP : m ≤ pre := by dsimp only [pre]; have := allowance_base n m; omega
  have hB := hm.raise (hmP.trans hcap)
  have kn : Bounded (saved (fn::k)) cap := saved_push hk hB
  obtain ⟨hnv,cn,hcn,N⟩ := hn I regs (fn::k) m cap hi hm kn hnC
  have kb : Bounded (saved (fb::k)) cap := saved_push hk (hB.push (hnv.trans hnC))
  obtain ⟨hbv,cb,hcb,B⟩ := hb I regs (fb::k) m cap hi hm kb hbC
  have ka : Bounded (saved (fa::k)) cap := saved_push hk ((hB.push (hbv.trans hbC)).push (hnv.trans hnC))
  obtain ⟨hav,ca,hca,A⟩ := ha I regs (fa::k) m cap hi hm ka haC
  have hnp : count ≤ pre := hnv.trans (by dsimp only [pre]; omega)
  have hbp : ceiling ≤ pre := hbv.trans (by dsimp only [pre]; omega)
  have hap : start ≤ pre := hav.trans (by dsimp only [pre]; omega)
  have hbody : allowance p pre ≤ cap :=
    (Nat.le_succ _).trans ((Nat.le_mul_of_pos_left _ (Nat.succ_pos pre)).trans
      ((Nat.le_add_left _ pre).trans hc))
  have hdn : depth n+1 ≤ d := Nat.succ_le_succ (le_max_left ..)
  have hdb : depth b+1 ≤ d := Nat.succ_le_succ ((le_max_left ..).trans (le_max_right ..))
  have hda : depth a+1 ≤ d := Nat.succ_le_succ ((le_max_left ..).trans ((le_max_right ..).trans (le_max_right ..)))
  have hdp : depth p+1 ≤ d := Nat.succ_le_succ ((le_max_right ..).trans ((le_max_right ..).trans (le_max_right ..)))
  have N' := N.raise le_rfl (call_space (p:=n) (d:=d) (n:=regs.length) (args:=regs) (f:=fn) (k:=k)
    hdn (by omega) (by simp [fn,scalars]))
  have B' := B.raise le_rfl (call_space (p:=b) (d:=d) (n:=regs.length) (args:=regs) (f:=fb) (k:=k)
    hdb (by omega) (by simp [fb,scalars]))
  have A' := A.raise le_rfl (call_space (p:=a) (d:=d) (n:=regs.length) (args:=regs) (f:=fa) (k:=k)
    hda (by omega) (by simp [fa,scalars]))
  obtain ⟨cl,hcl,L⟩ := loop_run p hp I regs k pre cap ceiling d (hi.raise hmP) (hm.raise hmP) hk hcap hbp hbody hdp
    count 0 start (by simpa using hnp) hap
  have H := N'.thenTrace (.step N'.last rfl (B'.thenTrace (.step B'.last rfl (A'.thenTrace (.step A'.last rfl L)))))
  have hlen : cn+(cb+(ca+(cl+1)+1)+1)+1 ≤ allowance e m := by
    have hh : cl ≤ (pre+1)*(allowance p pre+1) :=
      hcl.trans (Nat.mul_le_mul_right (allowance p pre+1) (Nat.le_succ_of_le hnp))
    have hi' : cn+cb+ca+4 ≤ pre := by dsimp only [pre]; omega
    change _ ≤ pre+(pre+1)*(allowance p pre+1)
    rw [show cn+(cb+(ca+(cl+1)+1)+1)+1 = cn+cb+ca+4+cl by omega]
    exact Nat.add_le_add hi' hh
  have he : e.eval (I.store regs) = iterateFrom I p regs ceiling count 0 start := by
    simp only [iterateFrom_eval,zero_add]
    rfl
  change e.eval (I.store regs) ≤ allowance e m ∧ _
  rw [he]
  exact ⟨(iterateFrom_le _ _ _ _ _ _ _ _ hbp hap).trans hpre,
    _,hlen,.step (enter_within hB hk) rfl H⟩

theorem evaluates (p : Expr) : Evaluates p := by
  induction p with
  | lit v => exact evaluates_lit v
  | slot j => exact evaluates_slot j
  | length => exact evaluates_length
  | input p ih => exact evaluates_unary .input p ih
  | peek p ih => exact evaluates_unary .peek p ih
  | digits p ih => exact evaluates_unary .digits p ih
  | op o p q hp hq => exact evaluates_op o p q hp hq
  | branch p q r hp hq hr => exact evaluates_branch p q r hp hq hr
  | loop n b a p hn hb ha hp => exact evaluates_loop n b a p hn hb ha hp

theorem run_exact (p : Expr) (I : Input) (b : Bank) (m : ℕ) (hi : I.Short m) (hb : Bounded b m) :
    p.eval (I.store b) ≤ allowance p m ∧
      ∃ n ≤ allowance p m, Trace I (allowance p m) (room (depth p) b.length) n
        (enter p b []) (ret (p.eval (I.store b)) []) ∧
        run I (allowance p m) (enter p b []) = some (p.eval (I.store b)) := by
  have hk : Bounded (saved []) (allowance p m) := by simp [saved,Bounded]
  obtain ⟨hv,n,hn,H⟩ := evaluates p I b [] m _ hi hb hk le_rfl
  have he : (saved []).length = 0 := rfl
  rw [he,Nat.add_zero] at H
  exact ⟨hv,n,hn,H,H.exec rfl _ hn⟩

end Grid.Register.RSpace
