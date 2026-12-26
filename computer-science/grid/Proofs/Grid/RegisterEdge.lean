import Grid.RegisterHorn

/-! The two signs of an implication-graph edge choose among four
fixed subroutines. The endpoints remain ordinary cell registers. -/
namespace Grid.Register
variable {ι κ : Type}
open Physical Physical.Direct Physical.Static
open Scan (Engine Family Side Fold)
variable {l : Limit} {a b : ℕ}

variable {C : Context ι} {x : ι → Document l}
variable {u : ∀ i, Sub a b (x i).m (x i).t}

variable {m : ι → ℕ}
theorem cell_code {j : ∀ i, Cursor (m i)} (h : Have C (fun i => (j i).val)) :
    Have C (fun i => (callCell (j i)).val) := h.div (Have.const 2)

theorem sign_code {j : ∀ i, Cursor (m i)} (h : Have C (fun i => (j i).val)) :
    Test C (fun i => Static.sign (j i)) := (h.mod (Have.const 2)).eq (Have.const 1)

theorem flip_code {j : ∀ i, Cursor (m i)} (h : Have C (fun i => (j i).val)) :
    Have C (fun i => (callFlip (j i)).val) :=
  ((Have.const 2).mul (h.div (Have.const 2))).add ((h.mod (Have.const 2)).eq
    (Have.const 1)).not.nat

theorem edge_fixed (F : Fields l) (h : Bound C x u) (s : State a b) (f : Family)
    (j k : ∀ i, Cursor (x i).m) (hj : Have C (fun i => (j i).val)) (hk : Have C (fun i => (k i).val))
    (p q : Bool) (hp : ∀ i, Static.sign (j i) = p) (hq : ∀ i, Static.sign (callFlip (k i)) = q) :
    Test C (fun i => reply (x i) (u i) s f (.edge (j i) (k i))) := by
  let y i := boundPair (u i) (callCell (j i),callCell (k i))
  have hy : Bound C x y := (h.bindX _ (cell_code (j:=j) hj)).bindX _ (cell_code (j:=k) hk)
  refine local_test (u:=u) F s f (.edge p q) (fun i => .edge (j i) (k i)) y hy
    (.inl (fun _ _ => rfl)) ?_
  intro i
  rw [← hp i,← hq i]
  exact local_eq (x i).data (u i) s f (.edge (j i) (k i))

theorem edge_first (F : Fields l) (h : Bound C x u) (s : State a b) (f : Family)
    (j k : ∀ i, Cursor (x i).m) (hj : Have C (fun i => (j i).val)) (hk : Have C (fun i => (k i).val))
    (p : Bool) (hp : ∀ i, Static.sign (j i) = p) :
    Test C (fun i => reply (x i) (u i) s f (.edge (j i) (k i))) := by
  apply (sign_code (j:=fun i => callFlip (k i)) (flip_code (j:=k) hk)).cases
  all_goals
    exact edge_fixed F (h.restrict Subtype.val) s f (fun i => j i.1) (fun i => k i.1)
      (hj.restrict _) (hk.restrict _) p _ (fun i => hp i.1) (fun i => i.2)

theorem edge_test (F : Fields l) (h : Bound C x u) (s : State a b) (f : Family)
    (j k : ∀ i, Cursor (x i).m) (hj : Have C (fun i => (j i).val)) (hk : Have C (fun i => (k i).val)) :
    Test C (fun i => reply (x i) (u i) s f (.edge (j i) (k i))) := by
  apply (sign_code (j:=j) hj).cases
  all_goals
    exact edge_first F (h.restrict Subtype.val) s f (fun i => j i.1) (fun i => k i.1)
      (hj.restrict _) (hk.restrict _) _ (fun i => i.2)

end Grid.Register
