import Grid.ScanWalkCorrect

/-! A concrete register layout once the caller supplies cursor indices.
The verifier's dynamic state contains no list of choices or edges. -/
namespace Grid.Scan
open Finset

abbrev CursorIndex (X : Finset G) := Fin (2*X.card)

abbrev WalkRegisters (X : Finset G) :=
  Fin 3 ⊕ (CursorIndex X × CursorIndex X × PathCounter X × Bool)

def WalkState.registers {X : Finset G}
    (index : Cursor X → CursorIndex X) : WalkState X → WalkRegisters X
  | .await => .inl 0
  | .accept => .inl 1
  | .reject => .inl 2
  | .walking start here fuel returning => .inr (index start,index here,fuel,returning)

theorem WalkState.registers_injective {X : Finset G}
    {index : Cursor X → CursorIndex X} (hi : Function.Injective index) :
    Function.Injective (WalkState.registers index) := by
  intro s t h
  cases s <;> cases t <;> simp [registers,Fin.ext_iff] at h ⊢
  exact ⟨hi (Fin.ext h.1),hi (Fin.ext h.2.1),h.2.2.1,h.2.2.2⟩

def WalkChoice.registers {X : Finset G} (index : Cursor X → CursorIndex X) :
    WalkChoice X → Option (Bool × CursorIndex X)
  | .start u => some (false,index u)
  | .next v => some (true,index v)
  | .stop => none

theorem WalkChoice.registers_injective {X : Finset G}
    {index : Cursor X → CursorIndex X} (hi : Function.Injective index) :
    Function.Injective (WalkChoice.registers index) := by
  intro s t h
  cases s <;> cases t <;> simp [registers] at h ⊢
  · exact hi h
  · exact hi h

theorem walk_registers_card (X : Finset G) :
    Fintype.card (WalkRegisters X) = 3+(2*X.card)*(2*X.card)*((2*X.card+1)*2) := by
  simp only [WalkRegisters,CursorIndex,PathCounter,Fintype.card_sum,Fintype.card_fin,
    Fintype.card_prod,Fintype.card_bool]
  simp only [Nat.mul_assoc]

/-- At most four words of the bit width of (2|X|+2) encode one
dynamic verifier state, including its accepting/rejecting tags. -/
theorem walk_state_bits {X : Finset G} {index : Cursor X → CursorIndex X}
    (hi : Function.Injective index) :
    ∃ pack : WalkState X → Fin (2^(4*(2*X.card+2).size)), Function.Injective pack := by
  let w := (2*X.card+2).size
  let b := 2^w
  have hb : 2*X.card+2 < b := Nat.lt_size_self _
  have hb4 : 4 ≤ b := by
    by_cases h : X.card = 0
    · simp [b,w,h]; decide
    · omega
  have hc : 2*X.card ≤ b := by omega
  have hf : 2*X.card+1 ≤ b := by omega
  have hcube : 2*X.card*(2*X.card)*(2*X.card+1) ≤ b^3 := by
    simpa only [pow_succ,pow_zero,one_mul] using Nat.mul_le_mul (Nat.mul_le_mul hc hc) hf
  have hpos : 2 ≤ b^3 := by
    exact (by omega : 2 ≤ b).trans (by
      calc
        b = b^1 := (pow_one b).symm
        _ ≤ b^3 := Nat.pow_le_pow_right (by omega) (by decide))
  have hs : Fintype.card (WalkRegisters X) ≤ 2^(4*w) := by
    rw [walk_registers_card,← Nat.mul_assoc (2*X.card*(2*X.card)) (2*X.card+1) 2,mul_comm 4 w,pow_mul]
    change 3+(2*X.card*(2*X.card)*(2*X.card+1))*2 ≤ b^4
    calc
      _ ≤ 4*b^3 := by omega
      _ ≤ b^4 := by
        rw [show b^4 = b*b^3 by exact pow_succ' b 3]
        exact Nat.mul_le_mul_right _ hb4
  exact inject_into (WalkState.registers index) (WalkState.registers_injective hi) (by simpa using hs)

end Grid.Scan
