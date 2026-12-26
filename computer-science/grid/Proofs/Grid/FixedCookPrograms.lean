import Grid.FixedCookUnique

namespace Grid.FixedCook
open Complexity.CookTableau MatchCost FiniteProgram
open FiniteProgram.Realized
variable {α β : Type} [Data α] [Data β]
variable {q a r T B : ℕ}

variable {t b i s p : α → ℕ}

theorem state_code (q : ℕ) (hi : Realized i) (hs : Realized s) :
    Realized (fun x => state q (i x) (s x)) := hs.add ((const q).mul hi)

theorem head_code (q : ℕ) (ht : Realized t) (hb : Realized b) (hi : Realized i)
    (hp : Realized p) : Realized (fun x => head q (t x) (b x) (i x) (p x)) :=
  ((ht.add (const 1)).mul (const q)).add (hp.add (hb.mul hi))

theorem cell_code (q a : ℕ) (ht : Realized t) (hb : Realized b) (hi : Realized i)
    (hp : Realized p) (hs : Realized s) :
    Realized (fun x => cell q a (t x) (b x) (i x) (p x) (s x)) :=
  let v := ht.add (const 1)
  ((v.mul (const q)).add (v.mul hb)).add
    ((hs.add ((const a).mul hp)).add ((hb.mul (const a)).mul hi))

theorem choice_code (q a r : ℕ) (ht : Realized t) (hb : Realized b) (hi : Realized i)
    (hs : Realized s) :
    Realized (fun x => choice q a r (t x) (b x) (i x) (s x)) :=
  let v := ht.add (const 1)
  ((v.mul (const q)).add (v.mul hb)).add
    ((v.mul (hb.mul (const a))).add (hs.add ((const r).mul hi)))

theorem exclusive_code (q a r : ℕ) (ht : Bounded t) (hb : Bounded b) :
    Realized (fun x => exclusive q a r (t x) (b x)) := by
  have hs : Realized (fun z : α × ℕ => unique q (state q z.2)) :=
    unique_code (Bounded.const _) (state_code q fst.right snd)
  have hh : Realized (fun z : α × ℕ => unique (b z.1) (head q (t z.1) (b z.1) z.2)) :=
    unique_code (hb.comp fst) (head_code q (ht.val.comp fst.left) (hb.val.comp fst.left)
      fst.right snd)
  have hc : Realized (fun z : (α × ℕ) × ℕ =>
      unique a (cell q a (t z.1.1) (b z.1.1) z.1.2 z.2)) :=
    unique_code (Bounded.const _) (cell_code q a (ht.val.comp fst.left.left)
      (hb.val.comp fst.left.left) fst.left.right fst.right snd)
  have hd : Realized (fun z : α × ℕ => unique r (choice q a r (t z.1) (b z.1) z.2)) :=
    unique_code (Bounded.const _) (choice_code q a r (ht.val.comp fst.left)
      (hb.val.comp fst.left) fst.right snd)
  exact ((ht.add (Bounded.const 1)).range.bind
    ((hs.append hh).append ((hb.range.comp fst).bind hc))).append (ht.range.bind hd)

end Grid.FixedCook
