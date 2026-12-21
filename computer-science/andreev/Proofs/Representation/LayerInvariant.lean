import LayerEquations
import LayerSeed

namespace Andreev.Unroll

open Andreev.Bit

variable {b d L n T : ℕ} {C : Type} {r : LayerRule C d} {e : C ≃ Fin b}
  {x : List Bool} {w : Fin n → Bool} {z : ℕ → Bool}

theorem agrees_layer (h : (layerProgram r e x L n T).Agrees w z)
    {t j : ℕ} (ht : t ≤ T) (hj : j ≤ L) (a : Fin b) :
    z (bitPos b L t j a.val) = oneHot e (r.row (wordPair x (List.ofFn w)) L t j) a := by
  induction t generalizing j a with
  | zero =>
    rw [agrees_bit h ht hj a, LayerRule.row]
    simp only [rowPort, rowTable, if_true, seedFunction, seedSymbol_eq, oneHot]
  | succ t ih =>
    rw [agrees_bit h ht hj a, LayerRule.row]
    have prev (s : Slot d) :
        (fun c : Fin b => z (bitPos b L t (min (locate d j s) L) c.val)) =
          oneHot e (r.row (wordPair x (List.ofFn w)) L t (min (locate d j s) L)) :=
      funext (fun c => ih (Nat.le_of_succ_le ht) (Nat.min_le_right _ _) c)
    simp only [rowPort, rowTable, Nat.succ_ne_zero, if_false, Nat.succ_sub_one,
      nextFunction,sourceValue_block]
    simp only [prev, recover_oneHot]
    rfl

theorem agrees_read (h : (layerProgram r e x L n T).Agrees w z) :
    z (basePos b L (T+1)) = r.read (r.row (wordPair x (List.ofFn w)) L T 0) := by
  rw [agrees_last h]
  have prev : (fun c : Fin b => z (bitPos b L T 0 c.val)) =
      oneHot e (r.row (wordPair x (List.ofFn w)) L T 0) :=
    funext (fun c => agrees_layer h (le_refl _) (Nat.zero_le _) c)
  simp only [lastFunction,sourceValue_block,prev,recover_oneHot]

#print axioms agrees_layer
#print axioms agrees_read

end Andreev.Unroll
