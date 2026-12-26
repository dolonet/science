import Grid.SignedTape

/-! Uniform row maps. N counts the explicit input vertices and records,
plus a header. Each live integer fits in N.size + 6 bits. -/
namespace Grid.Complexity.Stream
open Finset Guard Row Succinct

variable {m k : ℕ}

def realizes (n p q d N : ℕ) (xs : List Record) (P : Prop) :=
  let X := cells n
  let D := (tape xs).toFinset
  let f := models X D
  within N xs ∧ Clean X (prune D) ∧ (∀ u ∈ prune D, bounded p q d u) ∧
  (∀ mode, f ∈ Recognition.family (length n) mode ↔ P) ∧
    (Grid.Dictionary X f ↔ P) ∧ (White.Closed X f ↔ P)

theorem of_tape {xs : List Record} {N p q d : ℕ} {P : Prop} {Q : Finset (Step m)}
    (hw : within N xs) (he : (tape xs).toFinset = (Guard.guarded Q).image place)
    (h : represents Q P) (hc : Clean (cells (m+3)) (output Q))
    (hb : ∀ u ∈ output Q, bounded p q d u) : realizes (m+3) p q d N xs P := by
  unfold realizes
  dsimp only
  rw [he,← (clean_prune (place_on Q)).2.1]
  exact ⟨hw,hc,hb,h⟩

theorem graph_reduction (L : List (Fin m × Fin m)) (a b : Fin m) :
    realizes (m+3) 1 1 2 (m+L.length+4) (recordsGraph L a b) (path L.toFinset a b) := by
  obtain ⟨h,hc,_,hb⟩ := reachability L.toFinset a b
  exact of_tape (graph_space L a b) (graph_tape L a b) h hc hb

theorem circuit_reduction (p : Bool) (C : Circuit m) :
    realizes (m+3) (if p then 2 else 1) (if p then 1 else 2) 3 (m+4)
      (recordsCircuit p C) (Guard.run C m C.out = true) := by
  obtain ⟨h,hc,_,hb⟩ := circuit_value p C
  exact of_tape (circuit_space p C) (circuit_tape p C) h hc hb

theorem unsat_reduction (F : ThreeSAT.Formula m k) :
    realizes (m+k+3) 2 2 3 (m+k+4) (recordsFormula F) (¬ThreeSAT.Sat F) := by
  obtain ⟨h,hc,_,hb⟩ := signed_unsat F
  exact of_tape (formula_space F) (formula_tape F) h hc hb

end Grid.Complexity.Stream
