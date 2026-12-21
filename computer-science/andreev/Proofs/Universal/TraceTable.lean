import ShiftProgram
import Andreev.Padding

namespace Andreev.Bit

open DG29.TraceControls Andreev.Projection

/-- A common table for every program. The input labels are singletons and the
two switch lists are the fibers of a surjective binary linear functional. -/
structure TraceTable (K W : Type) [Field K] [Algebra Bit K] (s k : ℕ)
    (accepts : (W → Bit) → (Fin s → Bool) → Prop) where
  address : Fin s ↪ K
  switch : W ↪ K
  separate : ∀ i j, address i ≠ switch j
  label : Fin s → Bool → K
  distinct : ∀ i, Function.Injective (label i)
  plane : W → K →ₗ[Bit] Bit
  onto : ∀ j, Function.Surjective (plane j)
  rows : (W → Bit) → K → Set K
  data : ∀ u i y, y ∈ rows u (address i) ↔ ∃ b, y = label i b
  control : ∀ u j y, y ∈ rows u (switch j) ↔ plane j y = u j
  fixed : ∀ u v r, (∀ j, switch j ≠ r) → rows u r = rows v r
  equiv : ∀ u, {V : BoundedPolynomial K k // ∀ r, V.val.eval r ∈ rows u r} ≃
    {x // accepts u x}
  reads : ∀ u V i, V.val.val.eval (address i) = label i ((equiv u V).val i)

#print axioms TraceTable

end Andreev.Bit
