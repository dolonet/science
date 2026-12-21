import MatrixGate

namespace Andreev.MatrixGate

open DG285.Grid Matrix

variable {F : Type} [Field F] {n s : ℕ}

theorem wire_apply (c : Circuit n s) (u : F) (v : Fin s → Bool) (j : Fin s) :
    (mat c u *ᵥ vector F v) j =
      pack u (makeRecord j v (c.node j)).left (makeRecord j v (c.node j)).right := by
  cases h : c.node j <;>
    simp [mulVec, dotProduct, mat, h, wire, vector, makeRecord, pack, add_mul,
      Finset.sum_add_distrib, ite_mul]

theorem make_compare (j i : Fin s) (v : Fin s → Bool) (a : Node n j.val) :
    Compare j i (v i) (makeRecord j v a) a := by
  cases a <;> simp [Compare, makeRecord] <;> aesop

#print axioms Andreev.MatrixGate.wire_apply
#print axioms Andreev.MatrixGate.make_compare

end Andreev.MatrixGate
