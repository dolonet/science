import Shift
import ReadableTable

namespace Andreev.Network

open DG29.Shift

/-- Shift the distinguished solution to zero and remove exactly that
solution from the count. The other solutions need no extra choices. -/
theorem zero_lists {K : Type} [Field K] [Fintype K] {n k : ℕ}
    {P : (Fin n → Bool) → Prop} (w : ReadableTable K k P) {W : Type}
    (e : {b // P b} ≃ Option W) :
    ∃ S : K → Finset K, (∀ x, 0 ∈ S x) ∧
      Nonempty ({f : Fitting S k // f.val.val ≠ 0} ≃ W) := by
  classical
  let A := fun x => Finset.univ.filter (fun y => w.matrix x y = true)
  let a : Fitting A k ≃ Option W :=
    (Equiv.subtypeEquiv (Equiv.refl _) (by intro f; simp [A])).trans (w.equiv.trans e)
  let f₀ := a.symm none
  exact ⟨shiftedLists A f₀.val.val, zero_mem_shiftedLists f₀,
    ⟨nonzeroFittingEquiv f₀ a (a.apply_symm_apply none)⟩⟩

#print axioms zero_lists

end Andreev.Network
