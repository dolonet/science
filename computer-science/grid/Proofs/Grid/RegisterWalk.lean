import Grid.RegisterMove

/-! A single transition expression on a packed state and the
current short record. This expression does not know the walk length. -/
namespace Grid.Register
variable {ι κ : Type}
open Physical Physical.Direct Physical.Static
open Scan (Engine Family Side Fold)
variable {l : Limit} {a b : ℕ}

variable {C : Context ι} {x : ι → Document l}
variable {u : ∀ i, Sub a b (x i).m (x i).t}

abbrev Moving (x : ι → Document l) :=
  Σ i, Cursor (x i).m × Cursor (x i).m × CallFuel (x i).m × Bool × Bits

def movingState (x : ι → Document l) (y : Moving x) : CallState (x y.1).m :=
  .inr (y.2.1,y.2.2.1,y.2.2.2.1,y.2.2.2.2.1)

theorem walk_body (F : Fields l) (h : Bound C x u) (hw : Blank C)
    (s : State a b) (f : Family) :
    ∃ p : Expr, ∀ i (z : CallState (x i).m) w,
      p.eval (packet (C i) (encodeState z) w) =
        advance (x i) (u i) s f z (parseCallChoice (x i).m w) := by
  let A := Σ _ : ι, Fin 3 × Bits
  let d (y : A) := packet (C y.1) y.2.1.val y.2.2
  have hd : Bound d (fun i => x i.1) (fun i => u i.1) :=
    (((h.restrict (fun i : A => i.1)).push (fun i => i.2.1.val)).push
      (fun i => i.2.2.length)).set (fun i => hw i.1) (fun i => i.2.2)
  obtain ⟨p,hp⟩ := left_code F hd s f (fun i => i.2.1) (Have.slot 1) (Have.slot 0)
  let t (i : Moving x) := i.2.2.2.2.2
  let e (i : Moving x) := packet (C i.1) (encodeState (movingState x i)) (t i)
  have he : Bound e (fun i => x i.1) (fun i => u i.1) :=
    (((h.restrict (fun i : Moving x => i.1)).push (fun i => encodeState (movingState x i))).push
      (fun i => (t i).length)).set (fun i => hw i.1) t
  obtain ⟨q,hq⟩ := right_code F he s f (fun i => i.2.1) (fun i => i.2.2.1)
    (fun i => i.2.2.2.1) (fun i => i.2.2.2.2.1) (Have.slot 1) (Have.slot 0)
  refine ⟨.branch (.op .lt (.slot 1) (.lit 3)) p q,fun i z w => ?_⟩
  have hc : (Expr.op .lt (.slot 1) (.lit 3)).eval (packet (C i) (encodeState z) w) =
      (decide (encodeState z < 3)).toNat := rfl
  rw [Expr.eval,hc]
  rcases z with j|⟨j,k,r,c⟩
  · have hh : encodeState (m:=(x i).m) (.inl j) < 3 := j.isLt
    rw [if_pos (by simp [hh])]
    exact hp ⟨i,j,w⟩
  · have hh : ¬encodeState (m:=(x i).m) (.inr (j,k,r,c)) < 3 :=
      Nat.not_lt_of_le (Nat.le_add_right 3 _)
    rw [if_neg (by simp [hh])]
    exact hq ⟨i,j,k,r,c,w⟩

end Grid.Register
