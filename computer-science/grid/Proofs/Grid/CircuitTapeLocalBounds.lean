import Grid.CircuitTapeReduction

/-! The decoder reuses the same arithmetic workspace at each mixed-radix
division. The prefixes here are actual states of the repeated-subtraction
program. -/
namespace Grid.TimeCircuit
open Grid.CircuitTape
open Grid.Complexity.CookTableau Grid.Complexity.Guard Grid.Complexity.Stream

def dividesWithin (U d x : ℕ) :=
  ∀ j ≤ x, let p := divideLoop d j x 0
    p.1.size ≤ U.size ∧ p.2.size ≤ U.size

theorem body_divisions {S B T : ℕ} (hS : 0 < S) (hB : 0 < B) (i : Fin (bodySize S B T)) :
    let U := gateCount S B T + 4
    let a := splitProduct (u := T+1) (v := B*(S*slots S)) i
    let b := splitProduct (u := B) (v := S*slots S) a.2
    dividesWithin U (B*(S*slots S)) i.val ∧
      dividesWithin U (S*slots S) a.2.val ∧ dividesWithin U (slots S) b.2.val := by
  dsimp only
  let U := gateCount S B T + 4
  let a := splitProduct (u := T+1) (v := B*(S*slots S)) i
  let b := splitProduct (u := B) (v := S*slots S) a.2
  have ha : B*(S*slots S) ≤ U := layout_words hS hB _ (by simp)
  have hb : S*slots S ≤ U := layout_words hS hB _ (by simp)
  have hc : slots S ≤ U := layout_words hS hB _ (by simp)
  have hi : i.val ≤ U := i.isLt.le.trans (layout_words hS hB _ (by simp))
  refine ⟨?_, ?_, ?_⟩
  · intro j hj
    exact (splitProduct_words i hi ha j hj).2.2
  · intro j hj
    exact (splitProduct_words a.2 (a.2.isLt.le.trans ha) hb j hj).2.2
  · intro j hj
    exact (splitProduct_words b.2 (b.2.isLt.le.trans hb) hc j hj).2.2

theorem decoder_words_in_source {q a r : ℕ} {L : List Bool → Prop}
    (P : PolynomialDecider (q := q) (a := a) (r := r) L) (bits : List Bool) :
    let S := alphabetSize q a
    let T := clock P.coefficient P.degree bits.length
    let B := band bits.length T
    let W := wordWidth S P.coefficient P.degree bits.length
    ∀ i : Fin (bodySize S B T), ∀ j ≤ i.val,
      (divideLoop (B*(S*slots S)) j i.val 0).1.size ≤ W ∧
      (divideLoop (B*(S*slots S)) j i.val 0).2.size ≤ W := by
  dsimp only
  let S := alphabetSize q a
  let T := clock P.coefficient P.degree bits.length
  let B := band bits.length T
  have hS : 0 < S := by
    exact Nat.mul_pos (Nat.zero_lt_of_lt P.machine.blank.isLt) (Nat.succ_pos _)
  have hB : 0 < B := by dsimp only [B, band]; omega
  have h := control_gate_bound S P.coefficient P.degree bits.length
  have hw : (gateCount S B T+4).size ≤ wordWidth S P.coefficient P.degree bits.length :=
    (Nat.size_le_size h).trans (Nat.le_add_right ..)
  intro i j hj
  obtain ⟨hq,hr⟩ := (body_divisions hS hB i).1 j hj
  exact ⟨hq.trans hw, hr.trans hw⟩

end Grid.TimeCircuit
