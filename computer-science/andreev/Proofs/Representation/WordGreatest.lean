import WidthBits
import WordFirst
import WordCompare
import WordArith

namespace Andreev.Bit

/-- Search the indices in decreasing order, with zero as a fallback. -/
theorem WordTime.greatest {I : Type*} {A : Type} [Fintype A]
    {x : I → List A} {n : I → ℕ}
    (f : I → ℕ → Prop) [∀ t, DecidablePred (f t)]
    (count : WordTime x (fun t => marks (n t)))
    (elem : WordTime
      (fun k : (t : I) × Fin (n t + 1) => wordPair (x k.1) (marks k.2.val))
      (fun k => [decide (f k.1 k.2.val)])) :
    WordTime x (fun t => marks (Nat.findGreatest (f t) (n t))) := by
  let K := (t : I) × Fin (n t + 1)
  let test (t : I) (i : Fin (n t + 1)) :=
    decide (i.val = n t) || decide (f t (n t - i.val))
  let rev (k : K) : K :=
    ⟨k.1, ⟨n k.1 - k.2.val, Nat.lt_succ_of_le (Nat.sub_le _ _)⟩⟩
  let best (t : I) := Nat.findGreatest (f t) (n t)
  let pos (t : I) : Fin (n t + 1) :=
    ⟨n t - best t, Nat.lt_succ_of_le (Nat.sub_le _ _)⟩
  have restore (t : I) : n t - (pos t).val = best t := by
    have bound : best t ≤ n t := Nat.findGreatest_le _
    dsimp [pos]
    omega
  have queries : WordTime
      (fun k : K => wordPair (x k.1) (marks k.2.val))
      (fun k => [test k.1 k.2]) := by
    let env (k : K) := x k.1
    let idx (k : K) := marks k.2.val
    have old := WordTime.fst env idx
    have index := WordTime.snd env idx
    have cap := old.trans (count.reindex Sigma.fst)
    have last : WordTime _ (fun k : K => [decide (k.2.val = n k.1)]) := by
      refine (index.listEq cap).congr (fun _ => rfl) ?_
      intro k
      have eq : idx k = marks (n k.1) ↔ k.2.val = n k.1 :=
        ⟨fun h => by simpa only [idx, marks_length] using congrArg List.length h,
          fun h => by simp only [idx, h]⟩
      simp only [eq]
    exact last.two ((old.pair (cap.sub index)).trans (elem.reindex rev)) (· || ·)
  have first (t : I) : (List.finRange (n t + 1)).find? (test t) = some (pos t) := by
    apply firstFin_iff.mpr
    constructor
    · by_cases h : best t = 0
      · simp [test, pos, h]
      · have hit : f t (best t) := Nat.findGreatest_of_ne_zero rfl h
        simp [test, restore t, hit]
    · intro i hi
      have lt : i.val < (pos t).val := hi
      have spec : best t < n t - i.val := by
        dsimp [pos] at lt
        omega
      have ne : i.val ≠ n t := by
        dsimp [pos] at lt
        omega
      have miss := Nat.findGreatest_is_greatest (P := f t) spec (Nat.sub_le (n t) i.val)
      simp [test, ne, miss]
  have found := WordTime.firstFin test (count.add (WordTime.fixed x (marks 1))) queries pos first
  refine (count.sub found).congr (fun _ => rfl) ?_
  intro t
  rw [restore t]

#print axioms WordTime.greatest

end Andreev.Bit
