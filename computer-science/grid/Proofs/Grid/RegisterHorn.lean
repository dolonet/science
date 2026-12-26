import Grid.RegisterVector

/-! All rounds of propagation use the same local update, evaluated
once at each cell using the previous vector. -/
namespace Grid.Register
variable {ι κ : Type}
open Physical Physical.Direct Physical.Static
open Scan (Engine Family Side Fold)
variable {l : Limit} {a b : ℕ}

variable {C : Context ι} {x : ι → Document l}
variable {u : ∀ i, Sub a b (x i).m (x i).t}

theorem round_eq {m : ℕ} (get : Direct.Job m → Bool) (k : SignedHorn.Kind)
    (s : Store) (p : Expr)
    (h : ∀ (v : Direct.Vector m) (j : Fin m),
      p.test ((s.set v.val).push j.val) = get (.propagate k v j))
    (n : ℕ) (v : Direct.Vector m) :
    rounds s p m n v.val = (callRounds get k n v).val := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih =>
    have he : round s p m v.val = (nextCallVector get k v).val := by
      rw [round,nextCallVector,callVector_eq]
      exact congrArg List.ofFn (funext (h v))
    rw [rounds,callRounds,he,ih]

theorem horn_calls (F : Fields l) (k : SignedHorn.Kind) : Consults l (.horn k) := by
  intro ι a b C x u h he s f
  have hw : Blank C := he.resolve_left (by intro he; cases he)
  have hc := (limit_code F h s f).div (Have.const 2)
  obtain ⟨n,hn⟩ := F.cells h.linked
  obtain ⟨c,ec⟩ := hc
  let V := Σ i, Direct.Vector (x i).m
  let m (i : V) := (x i.1).m
  let y (i : V) := i.2.val
  have hv := (h.restrict (fun i : V => i.1)).set (fun i => hw i.1) y
  let D (i : V) := (C i.1).set i.2.val
  have ht := update_test F (hv.more m) s f k (w:=fun z : Σ i : V, Fin (m i) => z.1.2) (fun _ => rfl)
    (fun z => z.2) (index D m)
  have hh := final_test F hv s f k (w:=fun z : V => z.2) (fun _ => rfl)
  obtain ⟨p,hp⟩ := ht.expression
  obtain ⟨q,hq⟩ := hh.not.expression
  refine ⟨.vector n c p q,fun i => ?_⟩
  let z := reply (x i) (u i) s f
  have hs := round_eq z k (C i) p (fun v j => hp ⟨⟨i,v⟩,j⟩)
    ((callLimit z).val/2) (initialCallVector (x i).m)
  have ha := hq ⟨i,callRounds z k ((callLimit z).val/2) (initialCallVector (x i).m)⟩
  have hb : c.eval (C i) = (callLimit z).val/2 := ec i
  rw [Procedure.eval,hn,hb]
  change ReaderStep.bit (q.test ((C i).set (rounds (C i) p (x i).m
    ((callLimit z).val/2) (initialCallVector (x i).m).val))) = _
  rw [hs]
  exact congrArg (ReaderStep.bit (α:=Bool)) ha

end Grid.Register
