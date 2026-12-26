import Grid.FixedCookAddress

namespace Grid.FixedCook
open Complexity.CookTableau MatchCost FiniteProgram
open FiniteProgram.Realized
variable {α β : Type} [Data α] [Data β]
variable {q a r T B : ℕ}

def unique (n : ℕ) (f : ℕ → ℕ) : WideCNF ℕ :=
  [(List.range n).map (fun i => (f i,true))] ++
    (List.range n).bind (fun i => (List.range n).bind (fun j =>
      if i = j then [] else [[(f i,false),(f j,false)]]))

theorem paint_one {δ : Type} (e : δ → ℕ) {n : ℕ} (f : Fin n → δ) (g : ℕ → ℕ)
    (h : ∀ i, e (f i) = g i.val) : paint e (oneHot f) = unique n g := by
  rw [oneHot,paint_append,unique]
  congr 1
  · rw [← List.map_coe_finRange]
    simp only [paint,List.map_cons,List.map_nil,List.map_map,Function.comp_def,renameLit,h]
  · apply paint_each
    intro i; apply paint_each
    intro j; by_cases he : i = j
    · subst j; simp [paint]
    · have hne : i.val ≠ j.val := fun h => he (Fin.ext h)
      simp [paint,he,hne,renameLit,h]

theorem unique_code {n : α → ℕ} {f : α → ℕ → ℕ} (hn : Bounded n)
    (hf : Realized (fun z : α × ℕ => f z.1 z.2)) :
    Realized (fun x => unique (n x) (f x)) := by
  have hh := hn.range.map (hf.pair (const true))
  have hi : Realized (fun z : (α × ℕ) × ℕ => f z.1.1 z.1.2) := hf.comp fst
  have hj : Realized (fun z : (α × ℕ) × ℕ => f z.1.1 z.2) := hf.comp (fst.left.pair snd)
  have hc := (hi.pair (const false)).cons ((hj.pair (const false)).cons (const []))
  have hd := (fst.right.eqNum snd).branch (const []) (hc.cons (const []))
  apply ((hh.cons (const [])).append (hn.range.bind ((hn.range.comp fst).bind hd))).congr
  intro x; simp only [unique,decide_eq_true_eq]

def exclusive (q a r T B : ℕ) : WideCNF ℕ :=
  (List.range (T+1)).bind (fun i => unique q (state q i) ++ unique B (head q T B i) ++
    (List.range B).bind (fun p => unique a (cell q a T B i p))) ++
    (List.range T).bind (fun i => unique r (choice q a r T B i))

theorem paint_unique (q a r T B : ℕ) :
    paint tag (uniqueness q a r T B) = exclusive q a r T B := by
  rw [uniqueness,paint_append,exclusive]
  congr 1
  · apply paint_each; intro i
    rw [paint_append,paint_append]
    refine congrArg₂ List.append (congrArg₂ List.append (paint_one _ _ _ ?_)
      (paint_one _ _ _ ?_)) (paint_each _ _ _ _ ?_)
    · intro; rfl
    · intro; rfl
    · intro p; apply paint_one; intro; rfl
  · apply paint_each; intro i; apply paint_one; intro; rfl

end Grid.FixedCook
