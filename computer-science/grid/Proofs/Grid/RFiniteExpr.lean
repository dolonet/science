import Grid.RFiniteExprLoop

/-! Compile each scalar expression using only polynomially bounded
ranges. All numerals read from free registers have bounded witnesses. -/
namespace Grid.Register.RFinite
open FiniteProgram FiniteProgram.Realized

theorem scalar (p : Expr) {α : Type} [Data α] (C : Context α) (H : ContextBound C) :
    Bounded (fun x => p.eval (C x)) := by
  induction p generalizing α with
  | lit n => exact Bounded.const n
  | slot i => exact H.slot i
  | length => exact Bounded.len H.input
  | input q ih => exact Bounded.boolean (bit_code H.input (ih C H).val)
  | peek q ih => exact Bounded.boolean (bit_code H.vector (ih C H).val)
  | digits q ih =>
    apply Bounded.congr (Bounded.len (ih C H).val.digits)
    intro x
    simp only [Expr.eval,CircuitRun.binarySize_spec,BudgetVerify.checkedDigits,List.length_map,
      List.length_finRange,BudgetVerify.binaryWidth_eq]
  | op a p q ip iq => exact op_bound a (ip C H) (iq C H)
  | branch c p q ic ip iq =>
    have hp := ip C H
    have hq := iq C H
    have ht := ((ic C H).val.eqNum (const 1)).branch hp.val hq.val
    have hr : Realized (fun x => (Expr.branch c p q).eval (C x)) :=
      ht.congr (by intro x; simp [Expr.eval,decide_eq_true_eq])
    apply (op_bound .largest hp hq).of_le hr
    intro x
    simp only [Expr.eval,Register.Op.run]
    split
    · exact le_max_left ..
    · exact le_max_right ..
  | loop count cap init body hn hb hi hp =>
    have hn' := hn C H
    have hb' := hb C H
    have hi' := hi C H
    exact loop_bound hn' hb' hi' (hp _ (boundedCall_context H hn' hb' hi'))

theorem scalar_code {α : Type} [Data α] (p : Expr) (C : Context α) (H : ContextBound C) :
    Realized (fun x => p.eval (C x)) := (scalar p C H).val

end Grid.Register.RFinite
