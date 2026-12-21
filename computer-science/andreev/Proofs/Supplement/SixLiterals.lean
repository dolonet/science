import SixRead

namespace Andreev.Six

/-- The manuscript prints switch 1 first, at weight 1. -/
def printedProgram (u₁ u₂ u₃ u₄ u₅ u₆ : Bool) : Fin 64 :=
  Fin.ofNat (u₁.toNat + 2 * u₂.toNat + 4 * u₃.toNat +
    8 * u₄.toNat + 16 * u₅.toNat + 32 * u₆.toNat)

theorem printed_programs :
    printedProgram false false false false false false = 0 ∧
    printedProgram true true false false false true = 35 ∧
    printedProgram true false false true true true = 57 ∧
    printedProgram false true true false true true = 54 ∧
    printedProgram false false false false true false = 16 ∧
    printedProgram false false false true true true = 56 ∧
    printedProgram true false true true true true = 61 := by
  decide

theorem gate_zero : gate 0 = fun _ _ => false := by
  funext x y
  cases x <;> cases y <;> decide

theorem gate_equality : gate 35 = fun x y => x == y := by
  funext x y
  cases x <;> cases y <;> decide

theorem gate_xor : gate 57 = fun x y => xor x y := by
  funext x y
  cases x <;> cases y <;> decide

theorem gate_and : gate 54 = fun x y => x && y := by
  funext x y
  cases x <;> cases y <;> decide

theorem switch5_bits :
    phi 16 = Fin.ofNat (1 + 4 + 16) ∧
    shift (phi 16) = (true, false) ∧
    table (phi 16) false false = true ∧
    table (phi 16) true false = false ∧
    table (phi 16) false true = true ∧
    table (phi 16) true true = false := by
  decide

theorem gate_switch5 : gate 16 = fun x _ => x := by
  funext x y
  cases x <;> cases y <;> decide

theorem xor_switch_words :
    Fin.ofNat (57 ^^^ 1) = (56 : Fin 64) ∧
    Fin.ofNat (57 ^^^ 4) = (61 : Fin 64) := by
  decide

theorem gate_xor_remove_switch1 : gate 56 = fun x y => xor x true || y := by
  funext x y
  cases x <;> cases y <;> decide

theorem gate_xor_add_switch3 : gate 61 = fun x _ => x := by
  funext x y
  cases x <;> cases y <;> decide

theorem j_first_two_columns :
    phi 1 = 33 ∧ (shift (phi 1)).2 = false ∧
    phi 2 = 23 ∧ (shift (phi 2)).2 = true := by
  decide

/-- The second, fourth and sixth columns contribute to the second shift. -/
theorem j_all_programs : ∀ u : Fin 64, (shift (phi u)).2 =
    xor (xor (u.val.testBit 1) (u.val.testBit 3)) (u.val.testBit 5) := by
  decide

end Andreev.Six

#print axioms Andreev.Six.printed_programs
#print axioms Andreev.Six.gate_zero
#print axioms Andreev.Six.gate_equality
#print axioms Andreev.Six.gate_xor
#print axioms Andreev.Six.gate_and
#print axioms Andreev.Six.switch5_bits
#print axioms Andreev.Six.gate_switch5
#print axioms Andreev.Six.xor_switch_words
#print axioms Andreev.Six.gate_xor_remove_switch1
#print axioms Andreev.Six.gate_xor_add_switch3
#print axioms Andreev.Six.j_first_two_columns
#print axioms Andreev.Six.j_all_programs
