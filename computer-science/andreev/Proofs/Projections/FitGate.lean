import SomeBit
import ResidueTest

namespace Andreev.Modular

variable {p n : ℕ}

theorem or_gate (x : Fin n → Bool) :
    (Op.someBit (p := p) true true).eval x = true ↔ ∃ i, x i = true := by
  simp [Op.eval]

theorem and_gate (x : Fin n → Bool) :
    (Op.someBit (p := p) false false).eval x = true ↔ ∀ i, x i = true := by
  simp [Op.eval]

theorem not_gate (x : Fin 1 → Bool) :
    (Op.someBit (p := p) false true).eval x = !x 0 := by
  simp [Op.eval, Fin.exists_fin_one]

theorem fits_gate [Fact p.Prime] {I : Type} [DecidableEq I] [Fintype I] {t : ℕ}
    (ht : 0 < t) (g : Op p) (b : Fin n → Finset I → Bool) : Fits t g b := by
  cases g with
  | someBit target result => exact fits_some t target result b
  | residue a => exact fits_residue ht a b

#print axioms or_gate
#print axioms and_gate
#print axioms not_gate
#print axioms fits_gate

end Andreev.Modular
