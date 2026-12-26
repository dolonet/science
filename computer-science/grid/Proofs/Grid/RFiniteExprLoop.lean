import Grid.RFiniteContext

/-! The finite loop follows the scalar iteration on the actual clock.
Before a body call, clamp the index and previous accumulator. The
clamps preserve each reachable state and bound arbitrary fold states. -/
namespace Grid.Register.RFinite
open FiniteProgram FiniteProgram.Realized
variable {α : Type} [Data α]

def ceiling (C : Context α) (cap init : Expr) (x : α) := max (cap.eval (C x)) (init.eval (C x))

def boundedCall (C : Context α) (count cap init : Expr) (p : α × ℕ × ℕ) : Store :=
  ((C p.1).push (min p.2.1 (count.eval (C p.1)))).push (min p.2.2 (ceiling C cap init p.1))

def foldBody (C : Context α) (count cap init body : Expr) (p : α × ℕ × ℕ) : ℕ :=
  min (cap.eval (C p.1)) (body.eval (boundedCall C count cap init p))

theorem boundedCall_context {C : Context α} {count cap init : Expr} (H : ContextBound C)
    (hn : Bounded (fun x => count.eval (C x))) (hb : Bounded (fun x => cap.eval (C x)))
    (hs : Bounded (fun x => init.eval (C x))) : ContextBound (boundedCall C count cap init) :=
  ((H.comp fst).push ((hn.comp fst).cap snd.left)).push
    (((op_bound .largest hb hs).comp fst).cap snd.right)

private theorem iter_limit (C : Context α) (cap init body : Expr) (x : α) (n : ℕ) :
    iterate (fun i z => min (cap.eval (C x)) (body.eval (((C x).push i).push z)))
      (init.eval (C x)) n ≤ ceiling C cap init x := by
  cases n with
  | zero => exact le_max_right ..
  | succ n => exact (min_le_left ..).trans (le_max_left ..)

private theorem fold_range_exact (C : Context α) (count cap init body : Expr) (x : α) (n : ℕ)
    (hn : n ≤ count.eval (C x)) :
    (List.range n).foldl (fun u i => foldBody C count cap init body (x,i,u)) (init.eval (C x)) =
      iterate (fun i z => min (cap.eval (C x)) (body.eval (((C x).push i).push z))) (init.eval (C x)) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil,ih ((Nat.le_succ n).trans hn)]
    unfold foldBody boundedCall
    rw [min_eq_left ((Nat.le_succ n).trans hn),min_eq_left (iter_limit C cap init body x n)]
    rfl

theorem loop_bound {C : Context α} {count cap init body : Expr}
    (hn : Bounded (fun x => count.eval (C x)))
    (hb : Bounded (fun x => cap.eval (C x)))
    (hi : Bounded (fun x => init.eval (C x)))
    (hp : Bounded (fun x => body.eval (boundedCall C count cap init x))) :
    Bounded (fun x => (Expr.loop count cap init body).eval (C x)) := by
  have hstep : Realized (foldBody C count cap init body) := (hb.val.comp fst).min hp.val
  obtain ⟨K,d,hK⟩ := Bounded.valuePolynomial hb
  have hinc : Increments (foldBody C count cap init body) K d := by
    intro x j s
    have H : (foldBody C count cap init body (x,j,s)).size ≤ cap.eval (C x) :=
      (BookTape.size_le_nat _).trans (min_le_left ..)
    rw [num_width]
    have he := Nat.pow_le_pow_left (show width x+1 ≤ width x+width j+1 by omega) d
    exact (H.trans ((hK x).trans (Nat.mul_le_mul_left K he))).trans (Nat.le_add_left ..)
  have he : Realized (fun x => (Expr.loop count cap init body).eval (C x)) := by
    apply (hn.range.fold hi.val hstep hinc).congr
    intro x
    exact fold_range_exact C count cap init body x _ le_rfl
  exact (op_bound .largest hb hi).of_le he (fun x => iter_limit C cap init body x _)

end Grid.Register.RFinite
