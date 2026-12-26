import Grid.RegisterChoice

/-! A record after the first cursor has been chosen either advances
along an edge, reverses direction, accepts the return or fails. -/
namespace Grid.Register
variable {ι κ : Type}
open Physical Physical.Direct Physical.Static
open Scan (Engine Family Side Fold)
variable {l : Limit} {a b : ℕ}

variable {C : Context ι} {x : ι → Document l}
variable {u : ∀ i, Sub a b (x i).m (x i).t}

theorem right_code (F : Fields l) (h : Bound C x u) (s : State a b) (f : Family)
    (j k : ∀ i, Cursor (x i).m) (r : ∀ i, CallFuel (x i).m) (c : ι → Bool)
    (hs : Have C (fun i => encodeState (.inr (j i,k i,r i,c i) : CallState (x i).m)))
    (hw : Have C (fun i => (C i).vector.length)) :
    Have C (fun i => advance (x i) (u i) s f (.inr (j i,k i,r i,c i))
      (parseCallChoice (x i).m (C i).vector)) := by
  have hm := F.cells h.linked
  obtain ⟨hj,hk,hr,hc⟩ := unpack_code (j:=j) (k:=k) (r:=r) (c:=c) hm hs
  apply record_code hm hw (fun i => advance (x i) (u i) s f (.inr (j i,k i,r i,c i)))
  · have hb := (hk.eq hj).branch (Have.const 1) (Have.const 2)
    have hflip := flip_code (j:=j) hj
    have hu := pack_code hm hj hflip (limit_code F h s f) (Have.const 1)
    apply (hc.branch hb ((hk.eq hflip).branch hu (Have.const 2))).congr
    intro i
    simp only [advance,callFeed,Fin.ext_iff,decide_eq_true_eq]
    split <;> split <;> rfl
  intro κ σ b v hv
  cases b with
  | false => exact Have.const 2
  | true =>
    have he := edge_test F (h.restrict σ) s f (fun i => k (σ i)) v (hk.restrict σ) hv
    have hu := pack_code (hm.restrict σ) (hj.restrict σ) hv
      ((hr.restrict σ).sub (Have.const 1)) (hc.nat.restrict σ)
    apply (((Have.const 0).lt (hr.restrict σ)).branch
      (he.branch hu (Have.const 2)) (Have.const 2)).congr
    intro i
    simp only [advance,callFeed,callQuery,decide_eq_true_eq]
    split <;> first | rfl | split <;> rfl

end Grid.Register
