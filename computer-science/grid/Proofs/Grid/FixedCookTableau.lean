import Grid.FixedCookAction

namespace Grid.FixedCook
open Complexity.CookTableau MatchCost FiniteProgram
open FiniteProgram.Realized
variable {α β : Type} [Data α] [Data β]
variable {q a r T B : ℕ}

def copies (q a T B i : ℕ) : WideCNF ℕ :=
  (List.range B).bind (fun p => (List.range a).bind (fun s =>
    [[(head q T B i p,true),(cell q a T B i p s,false),(cell q a T B (i+1) p s,true)]]))

theorem paint_copies (q a r T B : ℕ) (i : Fin T) :
    paint tag (copyClauses q a r T B i) = copies q a T B i.val := by
  unfold copyClauses copies
  apply paint_each; intro p; apply paint_each; intro s; rfl

theorem copies_code (q a : ℕ) {t b i : α → ℕ} (ht : Realized t) (hb : Bounded b)
    (hi : Realized i) : Realized (fun x => copies q a (t x) (b x) (i x)) := by
  have hh : Realized (fun z : (α × ℕ) × ℕ => head q (t z.1.1) (b z.1.1) (i z.1.1) z.1.2) :=
    head_code q (ht.comp fst.left) (hb.val.comp fst.left) (hi.comp fst.left) fst.right
  have hs : Realized (fun z : (α × ℕ) × ℕ => cell q a (t z.1.1) (b z.1.1) (i z.1.1) z.1.2 z.2) :=
    cell_code q a (ht.comp fst.left) (hb.val.comp fst.left) (hi.comp fst.left) fst.right snd
  have hw : Realized (fun z : (α × ℕ) × ℕ => cell q a (t z.1.1) (b z.1.1) (i z.1.1+1) z.1.2 z.2) :=
    cell_code q a (ht.comp fst.left) (hb.val.comp fst.left)
      ((hi.comp fst.left).add (const 1)) fst.right snd
  have h := (hh.pair (const true)).cons ((hs.pair (const false)).cons
    ((hw.pair (const true)).cons (const [])))
  exact hb.range.bind ((const (List.range a)).bind (h.cons (const [])))

def history (M : Machine q a r) (xs : List ℕ) (T B : ℕ) : WideCNF ℕ :=
  exclusive q a r T B ++ boundary M xs T B ++
    (List.range T).bind (fun i => (List.finRange r).bind (action M T B i) ++
      copies q a T B i)

theorem paint_tableau (M : Machine q a r) (xs : List (Fin a)) (T : ℕ) :
    paint tag (tableau M xs T) = history M (xs.map Fin.val) T (band xs.length T) := by
  rw [tableau,paint_append,paint_append,paint_unique,paint_endpoints,history]
  congr 1
  apply paint_each; intro i
  rw [paint_append,paint_copies]
  congr 1
  simp only [paint,each,List.bind_map]
  congr 1; exact funext (paint_action M xs.length T i)

theorem history_code (M : Machine q a r) {t b : α → ℕ} {l : α → List ℕ}
    (hl : Realized l) (ht : Bounded t) (hb : Bounded b) :
    Realized (fun x => history M (l x) (t x) (b x)) := by
  have hd : Realized (fun z : α × ℕ =>
      (List.finRange r).bind (action M (t z.1) (b z.1) z.2)) :=
    finite_bind _ (fun z => action M (t z.1) (b z.1) z.2)
      (fun k => action_code M k (ht.val.comp fst) (hb.comp fst) snd)
  exact ((exclusive_code q a r ht hb).append (boundary_code M hl ht.val hb)).append
    (ht.range.bind (hd.append (copies_code q a (ht.val.comp fst) (hb.comp fst) snd)))

end Grid.FixedCook
