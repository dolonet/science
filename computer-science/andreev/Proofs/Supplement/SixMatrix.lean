import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fintype.Card

namespace Andreev.Six

private def applyColumns (u : Fin 64) (c₀ c₁ c₂ c₃ c₄ c₅ : Nat) : Fin 64 :=
  let column (j c : Nat) := if u.val.testBit j then c else 0
  Fin.ofNat (column 0 c₀ ^^^ column 1 c₁ ^^^ column 2 c₂ ^^^
    column 3 c₃ ^^^ column 4 c₄ ^^^ column 5 c₅)

/-- The columns are in increasing switch-weight order. -/
def phi (u : Fin 64) : Fin 64 :=
  applyColumns u 33 23 48 62 21 18

def phiInv (v : Fin 64) : Fin 64 :=
  applyColumns v 55 18 21 11 50 54

theorem phi_leftInverse : Function.LeftInverse phiInv phi := by
  show ∀ u : Fin 64, phiInv (phi u) = u
  decide

theorem phi_rightInverse : Function.RightInverse phiInv phi := by
  show ∀ v : Fin 64, phi (phiInv v) = v
  decide

theorem phi_bijective : Function.Bijective phi :=
  ⟨phi_leftInverse.injective, phi_rightInverse.surjective⟩

/-- The check at address 273346, in terms of the program bits. -/
def skip (u : Fin 64) : Bool :=
  xor (xor (xor (u.val.testBit 1) (u.val.testBit 2)) (u.val.testBit 3))
    (u.val.testBit 4)

theorem skip_eq_phi_bits :
    ∀ u : Fin 64, skip u = xor ((phi u).val.testBit 0) ((phi u).val.testBit 5) := by
  decide

theorem skip_false_card :
    (Finset.univ.filter (fun u : Fin 64 => skip u = false)).card = 32 := by
  decide

theorem phi_zero : phi 0 = 0 := by decide
theorem phi_equality : phi 35 = 36 := by decide
theorem phi_xor : phi 57 = 24 := by decide
theorem phi_and : phi 54 = 32 := by decide
theorem phi_switch5 : phi 16 = 21 := by decide
theorem phi_xor_remove_switch1 : phi 56 = 57 := by decide
theorem phi_xor_add_switch3 : phi 61 = 40 := by decide

theorem skip_zero : skip 0 = false := by decide
theorem skip_switch5 : skip 16 = true := by decide

end Andreev.Six

#print axioms Andreev.Six.phi_bijective
#print axioms Andreev.Six.skip_eq_phi_bits
#print axioms Andreev.Six.skip_false_card
