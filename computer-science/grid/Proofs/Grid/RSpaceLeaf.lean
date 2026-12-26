import Grid.RSpaceIteration

/-! Literal, bank lookup, input length and the three unary operations.
The parent continuation is framed throughout the child evaluation. -/
namespace Grid.Register.RSpace

theorem evaluates_leaf (p : Expr) (step : ∀ I b k,
    transition I (enter p b k) = some (ret (p.eval (I.store b)) k))
    (bound : ∀ (I : Input) (b : Bank) (m : ℕ), I.Short m → Bounded b m → p.eval (I.store b) ≤ allowance p m) : Evaluates p := by
  intro I b k m cap hi hb hk hc
  have hv := bound I b m hi hb
  exact ⟨hv,1,(allowance_base p m).trans' (by omega),
    .step (enter_within (hb.raise (by have := allowance_base p m; omega)) hk)
      (step I b k) (.here (ret_within (hv.trans hc) hk))⟩

theorem evaluates_lit (v : ℕ) : Evaluates (.lit v) :=
  evaluates_leaf _ (by intros; rfl) (by intros; simp [Expr.eval,allowance]; omega)

theorem evaluates_slot (j : ℕ) : Evaluates (.slot j) :=
  evaluates_leaf _ (by intros; rfl) (fun _ _ _ _ hb => (hb.read j).trans (Nat.le_succ _))

theorem evaluates_length : Evaluates .length :=
  evaluates_leaf _ (by intros; rfl) (fun _ _ _ hi _ => hi.1.trans (Nat.le_succ _))

def unaryExpr (u : Unary) (p : Expr) : Expr :=
  match u with | .input => .input p | .peek => .peek p | .digits => .digits p

theorem unary_le (u : Unary) (I : Input) (x : ℕ) : u.value I x ≤ x+1 := by
  cases u with
  | input => exact (Bool.toNat_le _).trans (by omega)
  | peek => exact (Bool.toNat_le _).trans (by omega)
  | digits =>
    simp only [Unary.value,CircuitRun.binarySize_spec]
    exact (Nat.size_le.mpr (Nat.lt_two_pow _)).trans (Nat.le_succ _)

theorem evaluates_unary (u : Unary) (p : Expr) (hp : Evaluates p) : Evaluates (unaryExpr u p) := by
  intro I b k m cap hi hb hk hc
  have hd : depth (unaryExpr u p) = depth p+1 := by cases u <;> rfl
  have hA : allowance (unaryExpr u p) m = allowance p m+2 := by cases u <;> rfl
  let v := p.eval (I.store b)
  let f := Frame.unary u
  have hk' : Bounded (saved (f::k)) cap := hk
  have hc' : allowance p m ≤ cap := (Nat.le_add_right ..).trans (hA ▸ hc)
  obtain ⟨hv,n,hn,H⟩ := hp I b (f::k) m cap hi hb hk' hc'
  have W := H.raise le_rfl (call_space (p:=p) (d:=depth (unaryExpr u p)) (n:=b.length)
    (by omega) (by omega) (Nat.zero_le _))
  have hh : (unaryExpr u p).eval (I.store b) = u.value I v := by cases u <;> rfl
  have hx : u.value I v ≤ allowance (unaryExpr u p) m := by
    rw [hA]; exact (unary_le u I v).trans (Nat.add_le_add hv (by omega))
  have hret : Within cap (room (depth (unaryExpr u p)) b.length+(saved k).length) (ret (u.value I v) k) :=
    ret_within (hx.trans hc) hk
  have hstep : transition I (enter (unaryExpr u p) b k) = some (enter p b (f::k)) := by cases u <;> rfl
  refine ⟨hh.symm ▸ hx,n+1+1,by omega,?_⟩
  rw [hh]
  exact .step (enter_within (hb.raise (by have := allowance_base p m; omega)) hk) hstep
    (W.thenTrace (.step W.last rfl (.here hret)))

end Grid.Register.RSpace
