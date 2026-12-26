import Grid.TripartiteBudget
import Mathlib.Logic.Equiv.Fin

namespace Grid.Tripartite
open Finset
variable {n : ℕ}

/-- An executable indexing of the three coordinate blocks and two parity guards. -/
def numericIndex (n : ℕ) : Guarded (Slots n) ≃ Fin (outputWidth n) :=
  let pair := (Equiv.prodCongr (Equiv.refl (Fin (codeWidth n))) finTwoEquiv.symm).trans
    finProdFinEquiv
  let blocks := (Equiv.prodCongr (Equiv.refl (Fin 3)) pair).trans finProdFinEquiv
  ((Equiv.sumCongr blocks finTwoEquiv.symm).trans finSumFinEquiv).trans
    (finCongr (by unfold outputWidth; ring))

def isPoint (part : Fin n → Fin 3) (x : Word (Slots n)) : Bool :=
  decide (∃ i : Fin n, x = blockPoint part i)

def isAllowed (part : Fin n → Fin 3) (sets : Finset (Finset (Fin n))) (x : Word (Slots n)) : Bool :=
  decide (∃ S ∈ sets, ∀ j, x j = true → edgeWord part S j = true)

def isHole (part : Fin n → Fin 3) (sets : Finset (Finset (Fin n))) (x : Word (Slots n)) : Bool :=
  isAllowed part sets x && !isPoint part x

theorem isHole_correct (part : Fin n → Fin 3) (sets : Finset (Finset (Fin n))) (x : Word (Slots n)) :
    isHole part sets x = true ↔ Hole (positive (blockPoint part)) (allowed sets (edgeWord part)) x := by
  simp [isHole, isAllowed, isPoint, Hole, positive, allowed, Below, Bool.not_eq_true]

def bitTable (part : Fin n → Fin 3) (sets : Finset (Finset (Fin n)))
    (y : Word (Guarded (Slots n))) : Bool :=
  (isAllowed part sets (inside y) && y (.inr false) && y (.inr true)) ||
    (isHole part sets (inside y) &&
      (y (.inr false) == parity (inside y)) &&
      (y (.inr true) == !parity (inside y)))

theorem bitTable_correct (part : Fin n → Fin 3) (sets : Finset (Finset (Fin n)))
    (y : Word (Guarded (Slots n))) :
    bitTable part sets y = true ↔ total (positive (blockPoint part)) (allowed sets (edgeWord part)) y := by
  simp [bitTable, isAllowed, isHole_correct, total, allowed, Below, and_assoc]

def countedHoles (part : Fin n → Fin 3) (sets : Finset (Finset (Fin n))) : ℕ :=
  (univ.filter (fun x => isHole part sets x = true)).card

theorem countedHoles_correct (part : Fin n → Fin 3) (sets : Finset (Finset (Fin n))) :
    countedHoles part sets = holeCount (positive (blockPoint part)) (allowed sets (edgeWord part)) := by
  classical
  unfold countedHoles holeCount
  rw [Fintype.card_subtype]
  congr 1
  exact filter_congr (fun x _ => isHole_correct part sets x)

def coversUniverse (sets : Finset (Finset (Fin n))) : Bool :=
  decide (∀ v : Fin n, ∃ S ∈ sets, v ∈ S)

theorem coversUniverse_correct (sets : Finset (Finset (Fin n))) :
    coversUniverse sets = true ↔ UniverseCovered sets := Iff.of_eq decide_eq_true_eq

/-- A computable row evaluator and budget for the complete reduction. -/
def generated (part : Fin n → Fin 3) (sets : Finset (Finset (Fin n))) (k : ℕ) :
    Σ m : ℕ, (Complexity.Image m → Bool) × ℕ :=
  if coversUniverse sets then
    ⟨outputWidth n, fun x => bitTable part sets (x ∘ numericIndex n), k + countedHoles part sets⟩
  else ⟨0, fun _ => true, 0⟩

theorem generated_correct {part : Fin n → Fin 3} {sets : Finset (Finset (Fin n))}
    (hp : Partite part sets) (k : ℕ) :
    CoverBudget sets k ↔ Complexity.DNF (fun x => (generated part sets k).2.1 x = true)
      (generated part sets k).2.2 := by
  classical
  by_cases hs : coversUniverse sets = true
  · rw [generated, if_pos hs]
    have hc := (coversUniverse_correct sets).mp hs
    have budget : k + countedHoles part sets = compactBudget part sets k := by
      rw [countedHoles_correct, compactBudget]
    have func : (fun x : Complexity.Image (outputWidth n) =>
      bitTable part sets (x ∘ numericIndex n) = true) =
      fun x => total (positive (blockPoint part)) (allowed sets (edgeWord part)) (x ∘ numericIndex n) := by
      funext x
      exact propext (bitTable_correct part sets _)
    change CoverBudget sets k ↔ Complexity.DNF
      (fun x : Complexity.Image (outputWidth n) => bitTable part sets (x ∘ numericIndex n) = true)
      (k + countedHoles part sets)
    rw [func, budget]
    exact (tripartite_partial hp k).trans
      ((gimpel_budget (covered_positives hp hc)).trans (rename_total _ _ _))
  · have hn : ¬ UniverseCovered sets := fun h => hs ((coversUniverse_correct sets).mpr h)
    have h := output_correct hp k
    unfold output at h
    rw [if_neg hn] at h
    rw [generated, if_neg hs]
    simpa using h

theorem generated_width_agrees (part : Fin n → Fin 3) (sets : Finset (Finset (Fin n))) (k : ℕ) :
    (generated part sets k).1 = (output part sets k).1 := by
  classical
  by_cases hs : UniverseCovered sets
  · have hb := (coversUniverse_correct sets).mpr hs
    simp [generated, output, hs, hb]
  · have hb := (coversUniverse_correct sets).not.mpr hs
    simp [generated, output, hs, hb]

theorem generated_table_bound (part : Fin n → Fin 3) (sets : Finset (Finset (Fin n))) (k : ℕ) :
    Fintype.card (Complexity.Image (generated part sets k).1) ≤ 256 * (max 1 n)^6 := by
  rw [generated_width_agrees]
  exact output_table_bound part sets k

theorem generated_row_search {part : Fin n → Fin 3} {sets : Finset (Finset (Fin n))}
    (hp : Partite part sets) (k : ℕ) (full : Bool) :
    CoverBudget sets k ↔
      Certificate.Dictionary (Complexity.Row.cells ((generated part sets k).1 + 2)) full
        (Complexity.Row.rowTable (Complexity.guarded (fun x => (generated part sets k).2.1 x = true)))
        (generated part sets k).2.2 :=
  (generated_correct hp k).trans (Complexity.Row.finite_minDNF _ _ full).symm

end Grid.Tripartite
