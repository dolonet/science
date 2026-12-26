import Grid.RegisterEntries

/-! Binding the cell and term names of a script. Only individual
register numbers occur in a fixed expression. -/
namespace Grid.Register
variable {ι κ : Type}
open Physical Physical.Direct Physical.Static
open Scan (Engine Family Side Fold)
variable {l : Limit} {a b : ℕ}

variable {C : Context ι} {x : ι → Document l}
variable {u : ∀ i, Sub a b (x i).m (x i).t}

structure Bound (C : Context ι) (x : ι → Document l)
    (u : ∀ i, Sub a b (x i).m (x i).t) : Prop where
  linked : Linked C x
  cells : ∀ j, Have C (fun i => ((u i).x j).val)
  terms : ∀ j, Have C (fun i => ((u i).y j).val)

theorem Bound.more (h : Bound C x u) (n : ι → ℕ) :
    Bound (indexed C n) (fun i => x i.1) (fun i => u i.1) :=
  ⟨fun i => h.linked i.1,fun j => (h.cells j).indexed n,fun j => (h.terms j).indexed n⟩

theorem Bound.bindX (h : Bound C x u) (r : ∀ i, Fin (x i).m)
    (hr : Have C (fun i => (r i).val)) :
    Bound C x (fun i => (u i).bindX (r i)) := by
  refine ⟨h.linked,?_,h.terms⟩
  intro j
  refine Fin.cases hr ?_ j
  intro k
  simpa only [Sub.bindX,Fin.cases_succ] using h.cells k

theorem Bound.bindY (h : Bound C x u) (r : ∀ i, Fin (x i).t)
    (hr : Have C (fun i => (r i).val)) :
    Bound C x (fun i => (u i).bindY (r i)) := by
  refine ⟨h.linked,h.cells,?_⟩
  intro j
  refine Fin.cases hr ?_ j
  intro k
  simpa only [Sub.bindY,Fin.cases_succ] using h.terms k



theorem field_length (F : Fields l) (h : Bound C x u) (z : Option (Fin b)) (s : Side) :
    Have C (fun i => (x i).data.len (z.map (u i).y) s) := by
  cases z with
  | none => exact Have.const 0
  | some j => exact F.length h.linked (fun i => (u i).y j) (h.terms j) s

theorem field_index (F : Fields l) (h : Bound C x u) (z : Option (Fin b)) (s : Side)
    (j : ∀ i, Fin ((x i).data.len (z.map (u i).y) s))
    (hj : Have C (fun i => (j i).val)) :
    Have C (fun i => ((x i).data.addr (z.map (u i).y) s (j i)).val) := by
  cases z with
  | none => exact (Have.const 0).congr (by intro i; exact Fin.elim0 (j i))
  | some k =>
    exact F.number h.linked (fun i => (u i).y k) (h.terms k) s _ hj (fun i => (j i).isLt)

theorem field_size (F : Fields l) (h : Bound C x u) (z : Link a b) (s : Side) :
    Have C (fun i => Direct.size (x i).data ((u i).link z) s) := by
  simp only [Direct.size,← Sub.map_origin,Dispatch.counted_spec]
  cases origin z s with
  | none => exact Have.const 0
  | some j => exact entries_code F h.linked (r:=fun i => (u i).y j) (h.terms j) s

theorem field_narrow (F : Fields l) (h : Bound C x u) (z : Link a b) (k : Signed.Case) :
    Test C (fun i => narrow (x i).data ((u i).link z) k) := by
  cases k with
  | general => exact Test.const true
  | two => exact ((field_size F h z .pos).add (field_size F h z .neg)).le (Have.const 2)
  | horn k =>
    cases k with
    | horn => exact (field_size F h z .neg).le (Have.const 1)
    | dualHorn => exact (field_size F h z .pos).le (Have.const 1)

end Grid.Register
