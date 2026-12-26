import Grid.RegisterClassification

/-! Local scripts use the same scalar operations, with at most
two extra cell indices. Their pure results serve as expressions. -/
namespace Grid.Register
variable {ι κ : Type}
open Physical Physical.Direct Physical.Static
open Scan (Engine Family Side Fold)
variable {l : Limit} {a b : ℕ}

variable {C : Context ι} {x : ι → Document l}
variable {u : ∀ i, Sub a b (x i).m (x i).t}

def reply (x : Document l) (u : Sub a b x.m x.t) (s : State a b) (f : Family) :=
  answer x.data (u.st s) f

theorem plain_base (A : Input B d m t) :
    operation A .plain (answer A) = base A := by
  funext j
  cases j <;> rfl

theorem local_test (F : Fields l) (s : State a b) (f : Family) (t : Tag)
    (j : ∀ i, Direct.Job (x i).m) (y : ∀ i, Sub (a+t.extra) b (x i).m (x i).t)
    (hy : Bound C x y) (hv : Visible C x (fun i => port (j i)))
    (he : ∀ i, expand (x i).data (port (j i)) (y i) (subroutine s f t) =
       command (x i).data ((u i).st s) f (j i)) :
    Test C (fun i => reply (x i) (u i) s f (j i)) := by
  apply (script F (plain_calls _) (subroutine s f t) hy hv (.inl rfl)).test.congr
  intro i
  rw [interpret,plain_base,he]; rfl

theorem empty_test (F : Fields l) (h : Bound C x u) (s : State a b) (f : Family) :
    Test C (fun i => reply (x i) (u i) s f .empty) :=
  local_test (u:=u) F s f .empty (fun _ => .empty) u h (.inl (fun _ _ => rfl))
    (fun i => local_eq (x i).data (u i) s f .empty)

theorem active_test (F : Fields l) (h : Bound C x u) (s : State a b) (f : Family)
    (j : ∀ i, Fin (x i).m) (hj : Have C (fun i => (j i).val)) :
    Test C (fun i => reply (x i) (u i) s f (.active (j i))) :=
  local_test (u:=u) F s f .active (fun i => .active (j i)) _ (h.bindX j hj)
    (.inl (fun _ _ => rfl)) (fun i => local_eq (x i).data (u i) s f (.active (j i)))

theorem limit_code (F : Fields l) (h : Bound C x u) (s : State a b) (f : Family) :
    Have C (fun i => (callLimit (reply (x i) (u i) s f)).val) := by
  let m i := (x i).m
  have hm := F.cells h.linked
  let p i := callActive (reply (x i) (u i) s f)
  have he : Test (indexed C m) (fun z => p z.1 z.2.val) := by
    apply (active_test F (h.more m) s f (fun z => z.2) (index C m)).congr
    intro z; simp [p,callActive,z.2.isLt]
  exact (Have.const 2).mul (hm.min (tally_code (u:=p) hm he))

end Grid.Register
