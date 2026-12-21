import LiteralInterpolation
import ParityMatrix

/-! The exponent k+1 cannot be replaced by k. Even the two-element
field and constant fitting polynomials witness the difference. -/
namespace DG29.Literal
open DG29.Specialize

theorem tight_control :
    ∃ T : ZMod 2 → ZMod 2 → Cell (Fin 2),
      Width T 1 ∧ ComputesEven T 0 ∧
      2^(2-1 : ℕ) = (2*1 : ℕ)^(0+1 : ℕ) ∧ ¬ 2^(2-1 : ℕ) ≤ (2*1 : ℕ)^0 := by
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨T,hw,hy⟩ := once_upper (ZMod 2) (n := 2) (k := 0)
    (by decide) (by decide) (by rw [ZMod.card])
  exact ⟨T,hw,hy,by decide,by decide⟩

#print axioms tight_control
end DG29.Literal
