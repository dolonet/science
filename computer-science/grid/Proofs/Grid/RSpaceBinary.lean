import Grid.RSpaceLeaf

/-! Binary operators retain the first operand while computing the
second. The conditional visits only the selected branch. -/
namespace Grid.Register.RSpace

theorem op_run_le (o : Op) (a b : ℕ) : o.run a b ≤ (a+b+1)^2 := by
  have h : a+b+1 ≤ (a+b+1)^2 := Nat.le_self_pow (by decide : 2 ≠ 0) _
  cases o with
  | times =>
    rw [Op.run,pow_two]
    exact Nat.mul_le_mul (by omega) (by omega)
  | plus | minus | largest | smallest => simp [Op.run]; omega
  | quot => exact (Nat.div_le_self ..).trans ((by omega : a ≤ a+b+1).trans h)
  | rem => exact (Nat.mod_le ..).trans ((by omega : a ≤ a+b+1).trans h)
  | eq | le | lt => exact (Bool.toNat_le _).trans ((by omega : 1 ≤ a+b+1).trans h)

theorem evaluates_op (o : Op) (p q : Expr) (hp : Evaluates p) (hq : Evaluates q) :
    Evaluates (.op o p q) := by
  intro I b k m cap hi hb hk hc
  let d := depth (.op o p q)
  let A := allowance (.op o p q) m
  let x := p.eval (I.store b)
  let y := q.eval (I.store b)
  let fl := Frame.left o q b
  let fr := Frame.right o x
  have hA : allowance p m+allowance q m+3 ≤ A := Nat.le_self_pow (by decide : 2 ≠ 0) _
  have hcp : allowance p m ≤ cap := (by omega : allowance p m ≤ A).trans hc
  have hcq : allowance q m ≤ cap := (by omega : allowance q m ≤ A).trans hc
  have hB := hb.raise (by have := allowance_base p m; omega : m ≤ cap)
  have kl : Bounded (saved (fl::k)) cap := saved_push hk hB
  obtain ⟨hx,np,hnp,P⟩ := hp I b (fl::k) m cap hi hb kl hcp
  have kr : Bounded (saved (fr::k)) cap := saved_push hk (Bounded.one (hx.trans hcp))
  obtain ⟨hy,nq,hnq,Q⟩ := hq I b (fr::k) m cap hi hb kr hcq
  have hl : depth p+1 ≤ d := Nat.succ_le_succ (le_max_left ..)
  have hr : depth q+1 ≤ d := Nat.succ_le_succ (le_max_right ..)
  have L := P.raise le_rfl (call_space (p:=p) (d:=d) (n:=b.length) (args:=b) (f:=fl) (k:=k)
    hl (by omega) (by simp [fl,scalars]))
  have R := Q.raise le_rfl (call_space (p:=q) (d:=d) (n:=b.length) (args:=b) (f:=fr) (k:=k)
    hr (by omega) (by simp [fr,scalars]))
  have ho : o.run x y ≤ A := (op_run_le o x y).trans
    (Nat.pow_le_pow_left (by change x+y+1 ≤ allowance p m+allowance q m+3; omega) _)
  have H := L.thenTrace (.step L.last rfl (R.thenTrace (.step R.last rfl
    (.here (ret_within (ho.trans hc) hk)))))
  exact ⟨ho,np+(nq+1+1)+1,by omega,.step (enter_within hB hk) rfl H⟩

theorem evaluates_branch (p q r : Expr) (hp : Evaluates p) (hq : Evaluates q) (hr : Evaluates r) :
    Evaluates (.branch p q r) := by
  intro I b k m cap hi hb hk hc
  let d := depth (.branch p q r)
  let A := allowance (.branch p q r) m
  let f := Frame.branch q r b
  let condition := p.eval (I.store b)
  let chosen := if condition = 1 then q else r
  have hA : A = allowance p m+allowance q m+allowance r m+2 := rfl
  have hcp : allowance p m ≤ cap := by omega
  have hB := hb.raise (by have := allowance_base p m; omega : m ≤ cap)
  have kf := saved_push (f:=f) hk hB
  obtain ⟨_,np,hnp,P⟩ := hp I b (f::k) m cap hi hb kf hcp
  have hchosen : Evaluates chosen := by simp [chosen]; split <;> assumption
  have hqA : allowance chosen m ≤ allowance q m+allowance r m := by simp [chosen]; split <;> omega
  have hqd : depth chosen ≤ max (depth q) (depth r) := by
    simp [chosen]; split <;> simp
  obtain ⟨hv,nq,hnq,Q⟩ := hchosen I b k m cap hi hb hk (by omega)
  have L := P.raise le_rfl (call_space (p:=p) (d:=d) (n:=b.length) (args:=b) (f:=f) (k:=k)
    (Nat.succ_le_succ (le_max_left ..)) (by omega) (by simp [f,scalars]))
  have R := Q.raise le_rfl (Nat.add_le_add_right (room_mono (hqd.trans ((le_max_right ..).trans
    (Nat.le_succ _) : max (depth q) (depth r) ≤ d)) le_rfl) _)
  have H := L.thenTrace (.step L.last rfl R)
  have he : (Expr.branch p q r).eval (I.store b) = chosen.eval (I.store b) := by
    simp [Expr.eval,chosen,condition]; split <;> rfl
  rw [he]
  exact ⟨hv.trans (by omega),np+(nq+1)+1,by omega,.step (enter_within hB hk) rfl H⟩

end Grid.Register.RSpace
