import WideFamily

namespace Andreev.Bit.WideFamily

open Andreev.Network DG285.Membership.FieldInput

variable {u : UniversalFamily} {I : Type*} {A : Type}
variable {x : I → List A} {s : I → WideFamily u}

theorem encode_length (len : ∀ i, (x i).length ≤ 22 * (Q (s i).f)^2) (z : Accept s) :
    (encodeWord x z).length ≤ 23 * (Q (s z.1).f)^2 := by
  simp only [encodeWord, wordPair_length, List.length_ofFn]
  have hi := (s z.1).inputs
  have hq := Nat.le_self_pow (by decide : 2 ≠ 0) (Q (s z.1).f)
  have hl := len z.1
  omega

theorem decode_length {w : ∀ i, (s i).Table} (len : ∀ i, (x i).length ≤ 22 * (Q (s i).f)^2)
    (z : Fit s w) : (decodeWord x z).length ≤ 24 * (Q (s z.1).f)^2 := by
  simp only [decodeWord, wordPair_length, List.length_ofFn, bitTape_length]
  have hi := (s z.1).inputs
  have hq := Nat.le_self_pow (by decide : 2 ≠ 0) (Q (s z.1).f)
  have hk := Nat.mul_le_mul_right (Q (s z.1).f) (Nat.succ_le_of_lt (s z.1).below)
  rw [← pow_two, Nat.succ_eq_add_one] at hk
  have hl := len z.1
  omega

theorem setting_length (len : ∀ i, (x i).length ≤ 22 * (Q (s i).f)^2) (i : I)
    (σ : (s i).Program) : (wordPair (x i) (List.ofFn σ)).length ≤ 23 * (Q (s i).f)^2 := by
  simp only [wordPair_length, List.length_ofFn]
  have hi := (s i).inputs
  have hq := Nat.le_self_pow (by decide : 2 ≠ 0) (Q (s i).f)
  have hl := len i
  omega

end Andreev.Bit.WideFamily

#print axioms Andreev.Bit.WideFamily.encode_length
#print axioms Andreev.Bit.WideFamily.decode_length
#print axioms Andreev.Bit.WideFamily.setting_length
