import Grid.RegisterWalk

/-! Running the implication-graph test. Each iteration consumes
one short block. The equality includes the unread witness suffix. -/
namespace Grid.Register
variable {ι κ : Type}
open Physical Physical.Direct Physical.Static
open Scan (Engine Family Side Fold)
variable {l : Limit} {a b : ℕ}

variable {C : Context ι} {x : ι → Document l}
variable {u : ∀ i, Sub a b (x i).m (x i).t}

theorem scan_eq (x : Document l) (u : Sub a b x.m x.t) (s : State a b) (f : Family)
    (c : Store) (p : Expr)
    (hp : ∀ (z : CallState x.m) w,
      p.eval (packet c (encodeState z) w) = advance x u s f z (parseCallChoice x.m w))
    (n : ℕ) (z : CallState x.m) (w : Bits) (cost : ℕ) :
    let g := reply x u s f
    let a := (callWalk g (callLimit g) (callSpan x.m) n z w cost).value
    scan c p (callSpan x.m) (ceiling x.m) n (encodeState z) w = (encodeState a.1,a.2) := by
  induction n generalizing z w cost with
  | zero => rfl
  | succ n ih =>
    simp only [scan,callWalk,hp,short_packet,advance,min_eq_right (state_bound _)]
    exact ih _ _ _

theorem accepted_code {m : ℕ} (z : CallState m) :
    decide (encodeState z = 1) = callAccepted z := by
  rcases z with t|⟨j,k,r,c⟩
  · simp [encodeState,callAccepted,Fin.ext_iff]
  · have hh : 3 ≤ encodeState (m:=m) (.inr (j,k,r,c)) := Nat.le_add_right 3 _
    rw [callAccepted,decide_eq_false (by omega)]

def pathAccept : Expr := .op .eq (.slot 0) (.lit 1)

theorem path_result {m : ℕ} (s : Store) (z : CallState m) :
    pathAccept.test (s.push (encodeState z)) = callAccepted z := by
  simp [Expr.test,pathAccept,Expr.eval,Op.run,Store.push,← accepted_code]

theorem path_calls (F : Fields l) : Consults l .path := by
  intro ι a b C x u h he s f
  have hw : Blank C := he.resolve_left (by intro he; cases he)
  obtain ⟨p,hp⟩ := walk_body F h hw s f
  have hm := F.cells h.linked
  have hk := ((Have.const 2).mul (limit_code F h s f)).add (Have.const 3)
  obtain ⟨t,et⟩ := (((Have.const 4).mul hm).add (Have.const 3)).sub hk
  obtain ⟨k,ek⟩ := hk
  obtain ⟨r,er⟩ := ((Have.const 2).mul hm).add (Have.const 2)
  obtain ⟨cap,ec⟩ := ceiling_code hm
  obtain ⟨start,es⟩ := (empty_test F h s f).nat
  refine ⟨.path k t r cap start p pathAccept,fun i => ?_⟩
  funext w
  let m := (x i).m
  let g := reply (x i) (u i) s f
  let z : CallState m := if g .empty then .inl 1 else .inl 0
  have hs : start.eval (C i) = encodeState z := by
    change start.eval (C i) = (encodeState (if g .empty then .inl 1 else .inl 0 : CallState m))
    have hh : start.eval (C i) = (g .empty).toNat := es i
    rw [hh]; cases g .empty <;> rfl
  have hd : CircuitRun.binarySize (r.eval (C i))+2 = callSpan m := by rw [er]; rfl
  have hb : cap.eval (C i) = ceiling m := ec i
  rw [Procedure.eval,hd,hb,hs]
  have ha := scan_eq (x i) (u i) s f (C i) p (hp i) (k.eval (C i)) z w (m+1)
  dsimp only at ha ⊢
  rw [ha,path_result,ek,et]
  rfl

end Grid.Register
