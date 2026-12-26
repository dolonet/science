import Grid.FixedCookSource

/-! Address space for the signed-file writer. The bound also covers
the auxiliary identifiers for clause splitting. -/
namespace Grid.FixedCook
open Complexity.CookTableau MatchCost FiniteProgram
open FiniteProgram.Realized
variable {α β : Type} [Data α] [Data β]
variable {q a r T B : ℕ}

open Languages

theorem base_bound (q a r : ℕ) {t b : α → ℕ} (ht : Bounded t) (hb : Bounded b) :
    Bounded (fun x => baseVariables q a r (t x) (b x)) :=
  let v := ht.add (Bounded.const 1)
  ((v.mul (Bounded.const q)).add (v.mul hb)).add
    ((v.mul (hb.mul (Bounded.const a))).add (ht.mul (Bounded.const r)))

theorem width_bound (q a r : ℕ) {b : α → ℕ} (hb : Bounded b) :
    Bounded (fun x => maxWidth q a r (b x)) :=
  ((Bounded.const (q+a+r)).add hb).add (Bounded.const 3)

theorem variable_bound (P : ListedMachine q a) (zero one : Fin a) {t : List Bool → ℕ}
    (ht : Bounded t) :
    Bounded (fun x => (emit P zero one x (t x)).variableCount) := by
  let r := P.instructions.length+a
  have hs := symbols_code zero one
  have hb : Bounded (fun x => band (inputSymbols zero one x).length (t x)) := by
    simpa only [List.length_map] using band_code (Bounded.len hs) ht
  have hh := Bounded.len (history_code P.toMachine.padded hs ht hb)
  have hc := (base_bound q a r ht hb).add (hh.mul ((width_bound q a r hb).add (Bounded.const 1)))
  apply hc.range.congr
  intro x; rw [← paint_tableau]
  simp only [paint,List.length_map,emit,numberedStream,r]

theorem source_bound {L : Language} (S : Source q a L) :
    Bounded (fun x => (emit S.machine S.zero S.one x (S.time x)).variableCount) :=
  variable_bound _ _ _ (horizon S)

end Grid.FixedCook
