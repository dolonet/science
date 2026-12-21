import MarkedAlign
import MarkedMove
import Mathlib.FieldTheory.Finite.GaloisField

namespace Andreev.Marked

open Andreev.Network Andreev.Routing

variable {V E I K L : Type} {H : Graph V E I}
  [Field K] [DecidableEq K] [Field L] [DecidableEq L] {c : K} {m : ℕ}

/-- Transport the whole placement along a field isomorphism. -/
noncomputable def Model.send (M : Model H LEnd (REnd c) m) (e : K ≃+* L) :
    Model H LEnd (REnd (e c)) m where
  B := M.B
  T := M.T
  finite := M.finite
  bound := M.bound
  edge := M.edge.trans e.toEquiv.toEmbedding.optionMap
  vertex := M.vertex.trans (sendVertex e)
  u := M.u
  v := M.v
  left i := by
    change sendVertex e (M.vertex (M.u i)) = LEnd (Option.map e (M.edge i))
    rw [M.left, send_left]
  right i := by
    change sendVertex e (M.vertex (M.v i)) = REnd (e c) (Option.map e (M.edge i))
    rw [M.right, send_right]
  copy := M.copy

theorem orbit_sparse [Fintype K] (hc : c ≠ 0) (M : Model H LEnd (REnd c) m) :
    Sparse (touch c) m M.mark := by
  apply M.sparse
  intro i j h
  obtain ⟨b, hi, hj⟩ := h
  rcases hi with rfl | rfl <;> rcases hj with hj | hj
  · exact Finset.mem_union_left _ ((orb_eq one_ne_zero _ _).mp (Sum.inl.inj hj))
  · exact Sum.noConfusion hj
  · exact Sum.noConfusion hj
  · exact Finset.mem_union_right _ ((orb_eq hc _ _).mp (Sum.inr.inj hj))

/-- The order alone suffices to select a field for the enumeration. -/
def AtOrder (H : Graph V E I) (q m : ℕ) : Prop :=
  ∃ (F : Type) (_ : Field F) (_ : DecidableEq F) (_ : Fintype F),
    Fintype.card F = q ∧ ∃ c : F, c ≠ 0 ∧ Nonempty (Model H LEnd (REnd c) m)

theorem at_fixed_field [Fintype K] (h : AtOrder H (Fintype.card K) m) :
    ∃ c : K, c ≠ 0 ∧ Nonempty (Model H LEnd (REnd c) m) := by
  obtain ⟨F, f, d, k, hk, c, hc, ⟨M⟩⟩ := h
  let e : F ≃+* K := FiniteField.ringEquivOfCardEq hk
  exact ⟨e c, (map_ne_zero_iff e e.injective).mpr hc, ⟨M.send e⟩⟩

#print axioms Model.send
#print axioms orbit_sparse
#print axioms at_fixed_field

end Andreev.Marked
