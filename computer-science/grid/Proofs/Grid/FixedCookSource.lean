import Grid.FixedCookSplit

/-! A uniform constructor with a fixed polynomial source deadline.
The variable count is computed here as well as the ordered triples. -/
namespace Grid.FixedCook
open Complexity.CookTableau MatchCost FiniteProgram
open FiniteProgram.Realized
variable {α β : Type} [Data α] [Data β]
variable {q a r T B : ℕ}

open Pipeline Languages

theorem band_code {n t : α → ℕ} (hn : Bounded n) (ht : Bounded t) :
    Bounded (fun x => band (n x) (t x)) :=
  (hn.add ((Bounded.const 2).mul ht)).add (Bounded.const 1)

theorem base_code (q a r : ℕ) {t b : α → ℕ} (ht : Realized t) (hb : Realized b) :
    Realized (fun x => baseVariables q a r (t x) (b x)) :=
  let v := ht.add (const 1)
  ((v.mul (const q)).add (v.mul hb)).add
    ((v.mul (hb.mul (const a))).add (ht.mul (const r)))

theorem width_code (q a r : ℕ) {b : α → ℕ} (hb : Realized b) :
    Realized (fun x => maxWidth q a r (b x)) :=
  ((const (q+a+r)).add hb).add (const 3)

theorem symbols_code (zero one : Fin a) :
    Realized (fun x => (inputSymbols zero one x).map Fin.val) := by
  have hs : Realized (fun z : List Bool × Bool => if z.2 then one.val else zero.val) :=
    snd.branch (const one.val) (const zero.val)
  apply (ident.map hs).congr
  intro x; rw [inputSymbols,List.map_map]
  apply congrArg (fun f => x.map f)
  funext b; cases b <;> rfl

theorem horizon {L : Language} (S : Source q a L) : Bounded S.time :=
  (Bounded.const S.coefficient).mul
    (((Bounded.len ident).add (Bounded.const 1)).pow S.degree)

def clauses (P : ListedMachine q a) (zero one : Fin a) (x : List Bool) (T : ℕ) :=
  (emit P zero one x T).clauses.map eraseClause

theorem compiler (P : ListedMachine q a) (zero one : Fin a)
    {t : List Bool → ℕ} (ht : Bounded t) :
    Realized (fun x => clauses P zero one x (t x)) := by
  let r := P.instructions.length+a
  have hs := symbols_code zero one
  have hb : Bounded (fun x => band (inputSymbols zero one x).length (t x)) := by
    simpa only [List.length_map] using band_code (Bounded.len hs) ht
  apply (triples_code (base_code q a r ht.val hb.val) (width_code q a r hb.val)
    (history_code P.toMachine.padded hs ht hb)).congr
  intro x
  rw [clauses,emit,triples_exact,← paint_tableau]
  rfl

theorem source_code {L : Language} (S : Source q a L) :
    Realized (fun x => clauses S.machine S.zero S.one x (S.time x)) :=
  compiler _ _ _ (horizon S)

end Grid.FixedCook
