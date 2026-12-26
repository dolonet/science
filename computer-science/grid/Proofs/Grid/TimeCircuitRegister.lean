import Grid.TimeCircuitStream

namespace Grid.TimeCircuit
open Grid.Complexity.CookTableau Grid.Complexity.Guard Grid.Complexity.Stream
variable {S B T : ℕ}

def addressRegisters : Address S B T → List ℕ
  | .inl b => [if b then 1 else 0]
  | .inr (.inl (t,p,a,k)) => [t.val,p.val,a.val,k.val]
  | .inr (.inr j) => [j.val]

private theorem bodyBounds (hS : 0 < S) (hB : 0 < B) :
    T+1 ≤ bodySize S B T ∧ B ≤ bodySize S B T ∧
      S ≤ bodySize S B T ∧ slots S ≤ bodySize S B T := by
  have hk : 0 < slots S := by unfold slots; omega
  have ht : 0 < T+1 := by omega
  have hsk : 0 < S * slots S := Nat.mul_pos hS hk
  have hb : 0 < B * (S * slots S) := Nat.mul_pos hB hsk
  unfold bodySize
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa using Nat.mul_le_mul_left (T+1) hb
  · have h : B ≤ B * (S * slots S) := by simpa using Nat.mul_le_mul_left B hsk
    exact h.trans (by simpa using Nat.mul_le_mul_right (B * (S * slots S)) ht)
  · have h : S ≤ S * slots S := by simpa using Nat.mul_le_mul_left S hk
    have hh : S * slots S ≤ B * (S * slots S) := by simpa using Nat.mul_le_mul_right (S * slots S) hB
    exact h.trans (hh.trans (by simpa using Nat.mul_le_mul_right (B * (S * slots S)) ht))
  · have h : slots S ≤ S * slots S := by simpa using Nat.mul_le_mul_right (slots S) hS
    have hh : S * slots S ≤ B * (S * slots S) := by simpa using Nat.mul_le_mul_right (S * slots S) hB
    exact h.trans (hh.trans (by simpa using Nat.mul_le_mul_right (B * (S * slots S)) ht))

/-- The gate-address tuple uses four counters, each fitting in the gate-index bit width. -/
theorem address_registers_bound (hS : 0 < S) (hB : 0 < B) (i : Address S B T) :
    (addressRegisters i).length ≤ 4 ∧
      ∀ v ∈ addressRegisters i, Nat.size v ≤ Nat.size (gateCount S B T) := by
  refine ⟨?_, ?_⟩
  · rcases i with _b | ⟨_t,_p,_a,_k⟩ | _j <;> simp [addressRegisters]
  · intro v hv
    apply Nat.size_le_size
    have hb : bodySize S B T ≤ gateCount S B T :=
      (Nat.le_add_right _ _).trans (Nat.le_add_left _ _)
    rcases i with b | ⟨t,p,a,k⟩ | j
    · cases b
      · simp [addressRegisters] at hv
        rw [hv]
        exact Nat.zero_le _
      · simp [addressRegisters] at hv
        rw [hv]
        exact (by decide : 1 ≤ 2).trans (Nat.le_add_right _ _)
    · obtain ⟨ht, hp, ha, hk⟩ := bodyBounds (T := T) hS hB
      simp [addressRegisters] at hv
      rcases hv with rfl | rfl | rfl | rfl
      · exact t.isLt.le.trans (ht.trans hb)
      · exact p.isLt.le.trans (hp.trans hb)
      · exact a.isLt.le.trans (ha.trans hb)
      · exact k.isLt.le.trans (hk.trans hb)
    · have h : B*S+1 ≤ gateCount S B T :=
        (Nat.le_add_left _ _).trans (Nat.le_add_left _ _)
      simp [addressRegisters] at hv
      subst v
      exact j.isLt.le.trans h

end Grid.TimeCircuit
