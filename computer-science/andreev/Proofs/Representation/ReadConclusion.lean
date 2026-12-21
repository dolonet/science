import ReadRows
import ReadMachine
import JohnsonField

namespace Andreev.Bit

open Andreev.Projection Andreev.Network Turing

/-- The same finite machine decodes all fitting polynomials. A template
is fixed before the input polynomial is supplied. Every variable token
is a copy of one bit of one coefficient in unary notation. -/
theorem decode_table {K : Type} [Field K] {q k n : ℕ} {P : (Fin n → Bool) → Prop}
    (e : Fin q ≃ K) (w : ReadableTable K k P) (hk : k < q) :
    ∃ t : List (Piece q k), t.length ≤ n * (12 * (q+1)^4) ∧
      ∀ f : {f : BoundedPolynomial K k // ∀ x, w.matrix x (f.val.eval x) = true},
        Nonempty (TM2OutputsInTime readMachine (t.map (fill e f.val))
          (some ((List.finRange n).map (w.equiv f).val)) (n * (12 * (q+1)^4) + 1)) := by
  classical
  let l := (List.finRange n).reverse
  have ht : (script e w l).length ≤ n * (12 * (q+1)^4) := by
    simpa [l] using script_length e w l hk
  refine ⟨script e w l,ht,fun f => ?_⟩
  have result := readMachine_outputs (instructions_run e w f l)
  have size := congrArg List.length (fill_script e w f.val l)
  rw [List.length_map] at size
  have output : (l.map (w.equiv f).val).reverse = (List.finRange n).map (w.equiv f).val :=
    by simp [l, List.map_reverse]
  rw [fill_script, ← output]
  exact ⟨⟨result.toEvalsTo, result.steps_le_m.trans (Nat.add_le_add_right (size ▸ ht) 1)⟩⟩

#print axioms decode_table

end Andreev.Bit
