import LayerTable

namespace Andreev.Unroll

open Andreev.Bit

variable {b d L n T : ℕ} {C : Type} {r : LayerRule C d} {e : C ≃ Fin b}
  {x : List Bool} {w : Fin n → Bool} {z : ℕ → Bool}

theorem agrees_bit (h : (layerProgram r e x L n T).Agrees w z)
    {t j : ℕ} (ht : t ≤ T) (hj : j ≤ L) (a : Fin b) :
    z (bitPos b L t j a.val) = rowTable r e x n t j a.val
      (fun u => sourceValue w z (rowPort L x.length n t j u)) := by
  have inside := bitPos_lt_basePos ht hj a
  have step := h ⟨_,Nat.lt_succ_of_lt inside⟩
  simpa only [layerProgram,programTable,programPort,if_pos inside,timePos_bitPos hj a,
    colPos_bitPos hj a,symPos_bitPos hj a] using step

theorem agrees_last (h : (layerProgram r e x L n T).Agrees w z) :
    z (basePos b L (T+1)) = lastFunction r e
      (fun u => sourceValue w z (n+1+bitPos b L T 0 u.2.val)) := by
  have step := h (Fin.last (basePos b L (T+1)))
  simpa only [layerProgram,programTable,programPort,Fin.val_last,lt_self_iff_false,if_false] using step

#print axioms agrees_bit
#print axioms agrees_last

end Andreev.Unroll
