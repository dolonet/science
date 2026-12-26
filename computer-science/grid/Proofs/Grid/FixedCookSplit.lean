import Grid.FixedCookTriples

namespace Grid.FixedCook
open Complexity.CookTableau MatchCost FiniteProgram
open FiniteProgram.Realized
variable {α β : Type} [Data α] [Data β]
variable {q a r T B : ℕ}

variable {l : α → RawLiteral} {n w j : α → ℕ}

theorem unit_code (h : Realized l) : Realized (fun x => unit (l x)) := h.pair (h.pair h)

theorem flags_code {p s : α → ℕ} (h : Realized l) (hp : Realized p) (hs : Realized s) :
    Realized (fun x => flags (l x) (p x) (s x)) := by
  have hh := hs.pair (const true)
  have he := hh.pair hh
  have ha := (h.left.pair h.right.not).pair he
  have hb := (hp.pair (const false)).pair he
  have hc := h.pair ((hp.pair (const true)).pair (hs.pair (const false)))
  exact ha.cons (hb.cons (hc.cons (const [])))

theorem split_code {c : α → List RawLiteral} (hn : Realized n) (hw : Realized w)
    (hj : Realized j) (hc : Realized c) :
    Realized (fun x => splitClause (n x) (w x) (j x) (c x)) := by
  have ht := (hw.add (const 1)).mul hj
  have h0 := unit_code ((hn.add ((const 0).add ht)).pair (const false))
  have h1 := unit_code ((hn.add (hc.len.add ht)).pair (const true))
  have hv : Realized (fun z : α × ℕ => n z.1 + (z.2+(w z.1+1)*j z.1)) :=
    (hn.comp fst).add (snd.add (ht.comp fst))
  have hu : Realized (fun z : α × ℕ => n z.1 + (z.2+1+(w z.1+1)*j z.1)) :=
    (hn.comp fst).add ((snd.add (const 1)).add (ht.comp fst))
  exact (h0.cons (h1.cons (const []))).append (hc.rangeLen.bind
    (flags_code (((hc.comp fst).get snd).orDefault (const (0,false))) hv hu))

theorem triples_code {C : α → WideCNF ℕ} (hn : Realized n) (hw : Realized w) (hc : Realized C) :
    Realized (fun x => triples (n x) (w x) (C x)) :=
  hc.rangeLen.bind (split_code (hn.comp fst) (hw.comp fst) snd
    (((hc.comp fst).get snd).orDefault (const [])))

end Grid.FixedCook
