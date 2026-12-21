import ExtraSites

namespace Andreev.OddPack

theorem below_cast {F : Type} [Field F] {p : ℕ} [CharP F p] {x y : ℕ}
    (hx : x < p) (hy : y < p) (eq : (x : F) = y) : x = y :=
  ((CharP.natCast_eq_natCast F p).mp eq).eq_of_lt_of_lt hx hy

-- Translate the four signed ranges by 16B before casting.
private def shifted (B x : ℕ) : ℕ → ℕ
  | 0 => 16 * B + x
  | 1 => 16 * B - 2 * x
  | 2 => 16 * B + 4 * x
  | _ => 16 * B - 8 * x

private theorem shifted_lt {B x i : ℕ} (hxx : x < 2 * B) (hi : i ≤ 3) :
    shifted B x i < 32 * B := by
  interval_cases i <;> simp only [shifted] <;> omega

private theorem cast_shifted {F : Type} [Field F] {B x i : ℕ}
    (hxx : x < 2 * B) (hi : i ≤ 3) :
    (shifted B x i : F) = 16 * (B : F) + (-2 : F)^i * x := by
  have h₂ : 2 * x ≤ 16 * B := by omega
  have h₈ : 8 * x ≤ 16 * B := by omega
  interval_cases i <;>
    push_cast [shifted, Nat.cast_sub h₂, Nat.cast_sub h₈] <;> ring

theorem scale_ne {F : Type} [Field F] {p : ℕ} [CharP F p] {B : ℕ}
    (room : 32*B < p) {x y : ℕ} (hx : B ≤ x) (hxx : x < 2*B)
    (hy : B ≤ y) (hyy : y < 2*B) {i j : ℕ} (lt : i < j) (le : j ≤ 3) :
    (-2 : F)^i * x ≠ (-2 : F)^j * y := by
  intro eq
  have hi : i ≤ 3 := by omega
  have cast_eq : (shifted B x i : F) = shifted B y j := by
    rw [cast_shifted hxx hi, cast_shifted hyy le, eq]
  have equal := below_cast (p := p) ((shifted_lt hxx hi).trans room)
    ((shifted_lt hyy le).trans room) cast_eq
  interval_cases i <;> interval_cases j <;> simp only [shifted] at equal <;> omega

end Andreev.OddPack

#print axioms Andreev.OddPack.below_cast
#print axioms Andreev.OddPack.scale_ne
