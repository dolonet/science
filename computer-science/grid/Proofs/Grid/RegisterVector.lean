import Grid.RegisterBlank

/-! Local vector queries require precisely the exposed bit array.
This includes the suffix-short case for a counterexample witness. -/
namespace Grid.Register
variable {ι κ : Type}
open Physical Physical.Direct Physical.Static
open Scan (Engine Family Side Fold)
variable {l : Limit} {a b : ℕ}

variable {C : Context ι} {x : ι → Document l}
variable {u : ∀ i, Sub a b (x i).m (x i).t}

variable {w : ∀ i, Direct.Vector (x i).m} {z : ι → Bits}

theorem image_test (F : Fields l) (h : Bound C x u) (s : State a b) (f : Family)
    (hz : ∀ i, (C i).vector = z i) :
    Test C (fun i => reply (x i) (u i) s f (.image (z i))) :=
  local_test (u:=u) F s f .image (fun i => .image (z i)) u h
    (.inr (fun i _ => by rw [hz]; rfl))
    (fun i => local_eq (x i).data (u i) s f (.image (z i)))

theorem image_calls (F : Fields l) : Consults l .counterexample := by
  intro ι a b C x u h he s f
  have hw : Blank C := he.resolve_left (by intro he; cases he)
  obtain ⟨n,hn⟩ := F.cells h.linked
  let v (i : ι × Bits) := i.2.take (x i.1).m
  have hv := (h.restrict (@Prod.fst ι Bits)).set (fun i => hw i.1) v
  obtain ⟨p,hp⟩ := (image_test (z:=v) F hv s f (fun _ => rfl)).expression
  refine ⟨.image n p,fun i => ?_⟩
  funext t
  rw [Procedure.eval,hn]
  exact Prod.ext (hp (i,t)) rfl

theorem bit_eq {m : ℕ} (w : Direct.Vector m) (i : Fin m) : cell w i = bit w.val i.val := by
  rw [bit,List.get?_eq_get (i.isLt.trans_eq w.property.symm)]; rfl

theorem update_test (F : Fields l) (h : Bound C x u) (s : State a b) (f : Family)
    (k : SignedHorn.Kind) (hw : ∀ i, (C i).vector = (w i).val)
    (j : ∀ i, Fin (x i).m) (hj : Have C (fun i => (j i).val)) :
    Test C (fun i => reply (x i) (u i) s f (.propagate k (w i) (j i))) :=
  local_test (u:=u) F s f (.update k) (fun i => .propagate k (w i) (j i)) _ (h.bindX j hj)
    (.inr (fun i r => by rw [hw]; exact bit_eq (w i) r))
    (fun i => local_eq (x i).data (u i) s f (.propagate k (w i) (j i)))

theorem final_test (F : Fields l) (h : Bound C x u) (s : State a b) (f : Family)
    (k : SignedHorn.Kind) (hw : ∀ i, (C i).vector = (w i).val) :
    Test C (fun i => reply (x i) (u i) s f (.final k (w i))) :=
  local_test (u:=u) F s f (.final k) (fun i => .final k (w i)) u h
    (.inr (fun i r => by rw [hw]; exact bit_eq (w i) r))
    (fun i => local_eq (x i).data (u i) s f (.final k (w i)))

end Grid.Register
