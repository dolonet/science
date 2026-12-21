import PointedOrders
import Mathlib.Data.Finset.Sort

namespace Andreev.Cuts

open scoped Classical

theorem restrict_order {V : Type} [Fintype V] [DecidableEq V]
    (S : Finset V) (a : S) (e : Orders a.val) :
    ∃ f : Orders a, ∀ x y : S,
      f.val.symm x < f.val.symm y ↔ e.val.symm x.val < e.val.symm y.val := by
  let T := S.map e.val.symm.toEmbedding
  have card : T.card = Fintype.card S :=
    (Finset.card_map e.val.symm.toEmbedding).trans (Fintype.card_coe S).symm
  let ordered := T.orderIsoOfFin card
  let rank : S ≃ T := e.val.symm.subtypeEquiv (fun x => by
    change x ∈ S ↔ e.val.symm x ∈ T
    rw [Finset.mem_map]
    constructor
    · exact fun hx => ⟨x, hx, rfl⟩
    · rintro ⟨y, hy, eq⟩
      exact e.val.symm.injective eq ▸ hy)
  refine ⟨⟨ordered.toEquiv.trans rank.symm, ?_⟩, ?_⟩
  · intro i hi
    have root_zero : (e.val.symm a.val).val = 0 := by
      let z : Fin (Fintype.card V) := ⟨0, Fintype.card_pos_iff.mpr ⟨a.val⟩⟩
      exact congrArg Fin.val (e.val.symm_apply_eq.mpr (e.property z rfl).symm)
    have bound : ordered i ≤ rank a :=
      ordered.symm.le_iff_le.mp (by
        rw [ordered.symm_apply_apply]
        exact Fin.le_def.mpr (hi.trans_le (Nat.zero_le _)))
    change (ordered i).val.val ≤ (e.val.symm a.val).val at bound
    rw [root_zero] at bound
    have eq : ordered i = rank a :=
      Subtype.ext (Fin.ext ((Nat.eq_zero_of_le_zero bound).trans root_zero.symm))
    change rank.symm (ordered i) = a
    rw [eq, rank.symm_apply_apply]
  · intro x y
    exact ordered.symm.lt_iff_lt

#print axioms Andreev.Cuts.restrict_order

end Andreev.Cuts
