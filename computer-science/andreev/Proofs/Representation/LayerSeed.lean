import LayerTable

namespace Andreev.Unroll

open Andreev.Bit

theorem seedSymbol_eq {n : ℕ} (x : List Bool) (w : Fin n → Bool) (z : ℕ → Bool) (j : ℕ) :
    seedSymbol (x.get? j) (decide (j < x.length + n))
      (sourceValue w z (seedPort x.length n j)) = (wordPair x (List.ofFn w)).get? j := by
  unfold wordPair
  by_cases hx : j < x.length
  · have hmap : j < (x.map (Sum.inl : Bool → Bool ⊕ Bool)).length := by simpa using hx
    rw [List.get?_append hmap, List.get?_map, List.get?_eq_get hx]
    rfl
  · have hj : x.length ≤ j := Nat.le_of_not_gt hx
    have hmap : (x.map (Sum.inl : Bool → Bool ⊕ Bool)).length ≤ j := by simpa using hj
    rw [List.get?_append_right hmap, List.length_map, List.get?_map, List.get?_len_le hj]
    by_cases hw : j < x.length + n
    · have hsub : j - x.length < n := by omega
      simp [seedSymbol, seedPort, hx, hw, hsub, Nat.min_eq_left (Nat.le_of_lt hsub),
        sourceValue, List.ofFnNthVal]
    · have hsub : n ≤ j - x.length := by omega
      have hlen : (List.ofFn w).length ≤ j - x.length := by simpa using hsub
      rw [List.get?_len_le hlen]
      simp [seedSymbol, hw]

theorem sourceValue_block {n : ℕ} (w : Fin n → Bool) (z : ℕ → Bool) (i : ℕ) :
    sourceValue w z (n+1+i) = z i := by
  have hlt : ¬ n+1+i < n := by omega
  have hne : ¬ n+1+i = n := by omega
  have hsub : n+1+i-(n+1) = i := by omega
  simp [sourceValue, hlt, hne, hsub]

#print axioms seedSymbol_eq
#print axioms sourceValue_block

end Andreev.Unroll
