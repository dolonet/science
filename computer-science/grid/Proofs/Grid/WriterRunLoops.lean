import Grid.WriterRunReplay

/-! The source enumerators share the fixed-width counter loop. Its effectful
callback may stop emitting after a failure. The controller still walks the
bounded range without performing further callback work. -/
namespace Grid.WriterRun
open Grid.CircuitRun

def over {σ : Type} {m w : ℕ} (f : σ → Fin m → Option σ) (h : m < 2^w) (s : σ) : Option σ :=
  (wholeLoop (fun u i => some (u.bind (fun s => f s i))) h (some s)).join

private theorem fold_option {α β : Type} (l : List α) (f : β → α → Option β) (u : Option β) :
    l.foldl (fun u a => u.bind (fun s => f s a)) u = u.bind (fun s => l.foldlM f s) := by
  induction l generalizing u with
  | nil => cases u <;> rfl
  | cons a t ih =>
    rw [List.foldl_cons, ih]
    cases u with
    | none => rfl
    | some s => rfl

theorem over_spec {σ : Type} {m w : ℕ} (f : σ → Fin m → Option σ) (h : m < 2^w) (s : σ) :
    over f h s = (List.finRange m).foldlM f s := by
  rw [over, wholeLoop_spec (g := fun u i => u.bind (fun s => f s i)) _ _ _ (by intros; rfl),
    fold_option]
  rfl

theorem fold_append {α β : Type} (xs ys : List α) (f : β → α → Option β) (s : β) :
    (xs ++ ys).foldlM f s = (xs.foldlM f s).bind (fun t => ys.foldlM f t) := by
  induction xs generalizing s with
  | nil => rfl
  | cons a l ih =>
    change (f s a).bind (fun t => (l ++ ys).foldlM f t) = _
    cases hf : f s a <;> simp only [List.foldlM_cons, hf, Option.none_bind, Option.some_bind, Bind.bind, Option.bind, ih]

theorem fold_map {α β σ : Type} (xs : List α) (g : α → β) (f : σ → β → Option σ) (s : σ) :
    (xs.map g).foldlM f s = xs.foldlM (fun t i => f t (g i)) s := by
  induction xs generalizing s with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, List.foldlM_cons, ih]

theorem fold_flat {α β σ : Type} (xs : List α) (g : α → List β)
    (f : σ → β → Option σ) (s : σ) :
    (xs.bind g).foldlM f s = xs.foldlM (fun t i => (g i).foldlM f t) s := by
  induction xs generalizing s with
  | nil => rfl
  | cons a l ih => rw [List.cons_bind, fold_append, List.foldlM_cons]; simp only [ih]; rfl

theorem fold_filter {α β σ : Type} (xs : List α) (g : α → Option β)
    (f : σ → β → Option σ) (s : σ) :
    (xs.filterMap g).foldlM f s = xs.foldlM (fun t i => (g i).elim (some t) (f t)) s := by
  induction xs generalizing s with
  | nil => rfl
  | cons a l ih =>
    rw [List.filterMap_cons, List.foldlM_cons]
    cases g a with
    | none => exact ih s
    | some b => simp only [List.foldlM_cons, ih]; rfl

end Grid.WriterRun
