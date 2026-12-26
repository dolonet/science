import Grid.FixedBudgetExact

/-! The finite right-hand reducer accepts the binary labels of the
matching and emits the same budget instance checked by the verifier. -/
namespace Grid.FixedBudget
open FiniteProgram
open MatchCost Tripartite ThreeMatching BudgetVerify
open Complexity.Row (cells rowTable)

def guarded {a : ℕ} (L : List (ThreeMatching.Triple a)) :
    Σ n : ℕ, (Complexity.Image n → Bool) × ℕ :=
  guardPacked (Tripartite.generated blockPart (tripartiteSets L.toFinset) a)

theorem print_guarded {a : ℕ} (L : List (ThreeMatching.Triple a)) :
    print (wire L) = printInstance (printRows (guarded L),(guarded L).2.2) := by
  rw [print_exact,tableMeter_value,listed_eq,setLists_eq]
  rfl

theorem print_decodes {a : ℕ} (L : List (ThreeMatching.Triple a)) :
    Pipeline.readOutput (print (wire L)) =
      some ((guarded L).1,printRows (guarded L),(guarded L).2.2) := by
  rw [print_guarded]
  apply Pipeline.printed_roundtrip
  simp only [printRows,List.length_map,List.length_finRange]

theorem print_verified {a : ℕ} (L : List (ThreeMatching.Triple a)) (full : Bool) :
    HasPerfect L.toFinset ↔
      ∃ cert, cert.length ≤ cap (print (wire L)).length ∧ (runRow full (print (wire L)) cert).1 = true := by
  let G := Tripartite.generated blockPart (tripartiteSets L.toFinset) a
  let T := guarded L
  let b := printRows T
  have hn : 0 < T.1 := by change 0 < G.1+2; omega
  have ht : b.length = 2^T.1 := by simp only [b,printRows,List.length_map,List.length_finRange]
  have hr (r : Fin (2^T.1)) : b.get (Fin.cast ht.symm r) = T.2.1 (inputRow T.1 r) := by
    change ((List.finRange _).map _).get _ = _
    rw [List.get_map,List.get_finRange]
    rfl
  have hFrame : (fun x => T.2.1 x = true) = Complexity.guarded (fun x => G.2.1 x = true) := by
    funext x
    apply propext
    simp [T,guarded,guardPacked,G,Complexity.guarded,Complexity.bothEnds,Bool.and_eq_true,and_assoc]
  have hS := (perfect_iff_cover L.toFinset).trans ((cover_iff_setCover _).trans
    (Tripartite.generated_row_search (tripartite L.toFinset) a full))
  have hT := printed_row_correct T.1 T.2.2 b hn ht T.2.1 hr full
  rw [hFrame] at hT
  rw [print_guarded]
  simpa only [runRow_value] using hS.trans hT

theorem print_polynomial :
    ∃ p : Code Input (List Bool), p.safe ∧ ∃ K d : ℕ,
      ∀ x, (p.exec x).1 = print x ∧ width (print x) + (p.exec x).2 ≤ K*(width x+1)^d :=
  print_code.polynomial

end Grid.FixedBudget
