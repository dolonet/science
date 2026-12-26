import Grid.FixedCookPrograms

namespace Grid.FixedCook
open Complexity.CookTableau MatchCost FiniteProgram
open FiniteProgram.Realized
variable {α β : Type} [Data α] [Data β]
variable {q a r T B : ℕ}

def symbol (blank : ℕ) (xs : List ℕ) (T p : ℕ) :=
  if T ≤ p then (xs.get? (p-T)).getD blank else blank

theorem symbol_eq (blank : Fin a) (input : List (Fin a)) (T : ℕ)
    (p : Fin (band input.length T)) :
    (initialTape blank input (address input.length T p)).val =
      symbol blank.val (input.map Fin.val) T p.val := by
  simp only [initialTape,address,symbol,List.get?_map]
  by_cases h : T ≤ p.val
  · rw [if_pos (by omega),if_pos h,← Int.ofNat_sub h,Int.toNat_natCast]
    cases input.get? (p.val-T) <;> rfl
  · rw [if_neg (by omega),if_neg h]

theorem symbol_code (blank : ℕ) {t p : α → ℕ} {l : α → List ℕ} (hl : Realized l)
    (ht : Realized t) (hp : Realized p) :
    Realized (fun x => symbol blank (l x) (t x) (p x)) := by
  apply ((ht.le hp).branch ((hl.get (hp.sub ht)).orDefault (const blank)) (const blank)).congr
  intro x; simp only [symbol,decide_eq_true_eq]

def boundary (M : Machine q a r) (xs : List ℕ) (T B : ℕ) : WideCNF ℕ :=
  [[(state q 0 M.start.val,true)],[(head q T B 0 T,true)],[(state q T M.accept.val,true)]] ++
    (List.range B).bind (fun p => [[(cell q a T B 0 p (symbol M.blank.val xs T p),true)]])

theorem paint_endpoints (M : Machine q a r) (xs : List (Fin a)) (T : ℕ) :
    paint tag (endpoints M xs T) = boundary M (xs.map Fin.val) T (band xs.length T) := by
  rw [endpoints,paint_append,boundary]
  congr 1
  · simp [paint,renameLit,Machine.boundedInitial,position]
  · apply paint_each
    intro p
    simp only [paint,List.map_cons,List.map_nil,renameLit,Machine.boundedInitial,tag_cell,
      Fin.val_zero,symbol_eq]

theorem boundary_code (M : Machine q a r) {t b : α → ℕ} {l : α → List ℕ}
    (hl : Realized l) (ht : Realized t) (hb : Bounded b) :
    Realized (fun x => boundary M (l x) (t x) (b x)) := by
  have hh := ((head_code q ht hb.val (const 0) ht).pair (const true)).cons (const [])
  have hs := ((state_code q ht (const M.accept.val)).pair (const true)).cons (const [])
  have hv : Realized (fun z : α × ℕ =>
      cell q a (t z.1) (b z.1) 0 z.2 (symbol M.blank.val (l z.1) (t z.1) z.2)) :=
    cell_code q a (ht.comp fst) (hb.val.comp fst) (const 0) snd
      (symbol_code M.blank.val (hl.comp fst) (ht.comp fst) snd)
  exact ((const [(state q 0 M.start.val,true)]).cons (hh.cons (hs.cons (const [])))).append
    (hb.range.bind (((hv.pair (const true)).cons (const [])).cons (const [])))

end Grid.FixedCook
