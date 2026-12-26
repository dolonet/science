module

public import Wagstaff.ParityCheck
import Mathlib.Tactic.NormNum.Prime

namespace Wagstaff

/-- The example in the text, including the actual residues before taking the gcd. -/
public theorem example17 :
    number 17 = 43691 ∧ 2 * 17 * 5 = 170 ∧
    43691 = 170^2 + 87 * 170 + 1 ∧ 43691 / 170^2 = 1 ∧
    (43691 - 1) / 5 = 8738 ∧
    3^43690 % 43691 = 1 ∧ 3^8738 % 43691 = 39106 ∧
    Nat.gcd 39105 43691 = 1 := by
  decide +kernel

public theorem parity_17 : Nat.Prime (number 17) :=
  parity_of_checks (L := [5]) (by norm_num) (by decide)
    (by simp only [List.mem_singleton]; intro q h; subst q; norm_num) (rfl : true = true)

end Wagstaff
