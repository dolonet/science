import ReadPair
import KeepTests
import SelectColumns

namespace Andreev.Bit

open Polynomial Andreev.Trace

noncomputable def testColumns {K : Type} [Field K] {p h : ℕ} [Fact p.Prime]
    [Algebra (ZMod p) K] (e : K ≃ₗ[ZMod p] (Fin h → ZMod p))
    (C M : K[X]) (D : ℕ) :
    Matrix (Fin h × Fin (D + 1)) (K × Fin h) (ZMod p) :=
  fun r j => e (tr p h (M.eval j.1 * (e.symm (Pi.single r.1 1) * j.1 ^ r.2.val) /
    C.eval j.1 ^ p)) j.2

#print axioms testColumns

end Andreev.Bit
