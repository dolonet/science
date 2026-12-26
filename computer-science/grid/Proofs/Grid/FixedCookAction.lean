import Grid.FixedCookMotion

namespace Grid.FixedCook
open Complexity.CookTableau MatchCost FiniteProgram
open FiniteProgram.Realized
variable {α β : Type} [Data α] [Data β]
variable {q a r T B : ℕ}

variable {t b i p : α → ℕ}

theorem written_code (u : Instruction q a) (r k : ℕ)
    (ht : Realized t) (hb : Realized b) (hi : Realized i) (hp : Realized p) :
    Realized (fun x => written u r (t x) (b x) (i x) k (p x)) := by
  have hc := (choice_code q a r ht hb hi (const k)).pair (const false)
  have hh := (head_code q ht hb hi hp).pair (const false)
  have hv := (cell_code q a ht hb hi hp (const u.read.val)).pair (const true)
  have hw := (cell_code q a ht hb (hi.add (const 1)) hp (const u.write.val)).pair (const true)
  have h1 := hc.cons (hh.cons (hv.cons (const [])))
  have h2 := hc.cons (hh.cons (hw.cons (const [])))
  have h0 := (hc.cons (hh.cons (const []))).cons (const [])
  have hj : Realized (fun z : α × ℕ => head q (t z.1) (b z.1) (i z.1+1) z.2) :=
    head_code q (ht.comp fst) (hb.comp fst) ((hi.comp fst).add (const 1)) snd
  have h3 := ((hc.comp fst).cons ((hh.comp fst).cons
    ((hj.pair (const true)).cons (const [])))).cons (const [])
  have hm := (moved_code u.motion hb hp).casesOpt h0 h3
  apply ((h1.cons (h2.cons (const []))).append hm).congr
  intro x; unfold written
  cases moved u.motion (b x) (p x) <;> rfl

def action (M : Machine q a r) (T B i : ℕ) (k : Fin r) : WideCNF ℕ :=
  let u := M.commands k
  let c := (choice q a r T B i k.val,false)
  [[c,(state q i u.source.val,true)],[c,(state q (i+1) u.target.val,true)]] ++
    (List.range B).bind (written u r T B i k.val)

theorem paint_action (M : Machine q a r) (n T : ℕ) (i : Fin T) (k : Fin r) :
    paint tag (actionClauses M n T i k) = action M T (band n T) i.val k := by
  rw [actionClauses,paint_append,action]
  exact congrArg₂ List.append rfl (paint_each _ _ _ _ (paint_fires M n T i k))

theorem action_code (M : Machine q a r) (k : Fin r) (ht : Realized t) (hb : Bounded b)
    (hi : Realized i) : Realized (fun x => action M (t x) (b x) (i x) k) := by
  have hc := (choice_code q a r ht hb.val hi (const k.val)).pair (const false)
  have hs := (state_code q hi (const (M.commands k).source.val)).pair (const true)
  have hd := (state_code q (hi.add (const 1)) (const (M.commands k).target.val)).pair (const true)
  exact ((hc.cons (hs.cons (const []))).cons ((hc.cons (hd.cons (const []))).cons (const []))).append
    (hb.range.bind (written_code (M.commands k) r k.val (ht.comp fst) (hb.val.comp fst)
      (hi.comp fst) snd))

end Grid.FixedCook
