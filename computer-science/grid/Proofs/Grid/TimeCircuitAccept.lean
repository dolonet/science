import Grid.TimeCircuitValues

namespace Grid.TimeCircuit
open Grid.Complexity.Guard
variable {S B : ℕ}

def acceptedCell (C : LocalModel S B) (T : ℕ) (i : Fin (B*S)) : Prop :=
  let v := (finProdFinEquiv : Fin B × Fin S ≃ _).symm i
  C.accepting v.2 = true ∧ C.values T v.1 = v.2

theorem final_prefix (C : LocalModel S B) (T : ℕ) (j : ℕ) (hj : j ≤ B*S) :
    signal C T (outId (S := S) (B := B) (T := T) ⟨j, by omega⟩) = true ↔
      ∃ i : Fin (B*S), i.val < j ∧ acceptedCell C T i := by
  induction j with
  | zero =>
    rw [signal_final]
    simp [finalGate, Gate.eval]
  | succ j ih =>
    rw [signal_final, finalGate]
    have hn : (⟨j+1, Nat.lt_succ_of_le hj⟩ : Fin (B*S+1)).val ≠ 0 :=
      Nat.succ_ne_zero j
    rw [dif_neg hn]
    let i : Fin (B*S) := ⟨j, by omega⟩
    let v := (finProdFinEquiv : Fin B × Fin S ≃ _).symm i
    change (signal C T (outId ⟨j, by omega⟩) ||
      signal C T (if C.accepting v.2 then bodyId (Fin.last T) v.1 v.2 (lastSlot S)
        else constId false)) = true ↔ _
    rw [Bool.or_eq_true, ih (by omega)]
    have test : signal C T
        (if C.accepting v.2 then bodyId (Fin.last T) v.1 v.2 (lastSlot S) else constId false) = true
        ↔ acceptedCell C T i := by
      have hh := layers_correct C T (by rfl : T ≤ T) v.1 v.2
      change signal C T (bodyId (Fin.last T) v.1 v.2 (lastSlot S)) =
        decide (C.values T v.1 = v.2) at hh
      change (signal C T
        (if C.accepting v.2 then bodyId (Fin.last T) v.1 v.2 (lastSlot S) else constId false) = true)
        ↔ C.accepting v.2 = true ∧ C.values T v.1 = v.2
      cases h : C.accepting v.2
      · simp [h, signal_const]
      · simp [h, hh]
    rw [test]
    constructor
    · rintro (⟨k, hk, ha⟩ | ha)
      · exact ⟨k, by omega, ha⟩
      · exact ⟨i, by change j < j + 1; omega, ha⟩
    · rintro ⟨k, hk, ha⟩
      by_cases e : k.val = j
      · exact Or.inr ((show k = i from Fin.ext e) ▸ ha)
      · exact Or.inl ⟨k, by omega, ha⟩

theorem finite_circuit_value (C : LocalModel S B) (T : ℕ) :
    run (C.circuit T) (gateCount S B T) (C.circuit T).out = true ↔
      ∃ p, C.accepting (C.values T p) = true := by
  have hh : Fin.last (B*S) = (⟨B*S, Nat.lt_succ_self _⟩ : Fin (B*S+1)) := rfl
  change signal C T (outId (S := S) (B := B) (T := T) (Fin.last (B*S))) = true ↔ _
  rw [hh, final_prefix C T (B*S) le_rfl]
  constructor
  · rintro ⟨i, _, ha⟩
    let v := (finProdFinEquiv : Fin B × Fin S ≃ _).symm i
    have hh : C.accepting v.2 = true ∧ C.values T v.1 = v.2 := ha
    exact ⟨v.1, hh.2.symm ▸ hh.1⟩
  · rintro ⟨p, hp⟩
    let i := finProdFinEquiv (p, C.values T p)
    exact ⟨i, i.isLt, by simp [acceptedCell, i, hp]⟩

end Grid.TimeCircuit
