import VisitCells
import VisitArc

namespace Andreev.Direct

open Andreev.Cuts DG285.HCProjection
open scoped Classical

variable {F : Type} [Field F] {d M : ℕ}

private noncomputable def decodeCity (e : Fin (M+1) ↪ F) (root : Fin M) (x : F) : Fin M :=
  if h : ∃ i : Fin M, e i.succ = x then h.choose else root

private theorem decodeCity_apply (e : Fin (M+1) ↪ F) (root i : Fin M) :
    decodeCity e root (e i.succ) = i := by
  have h : ∃ k : Fin M, e k.succ = e i.succ := ⟨i, rfl⟩
  rw [decodeCity, dif_pos h]
  exact Fin.succ_injective M (e.injective h.choose_spec)

noncomputable def edgeLabel (e : Fin (M+1) ↪ F) (root : Fin M) (p : Route d M)
    (u : Place d) (x y : F) : Option (Arc (Fin M)) :=
  match indexOfCity p u with
  | none => none
  | some j => some (decodeCity e root x, if j.val+1 < M then decodeCity e root y else root)

theorem edge_label (e : Fin (M+1) ↪ F) (root : Fin M) (p : Route d M) (t : Tours root)
    (f : Place d → F)
    (start : rowAt f ⟨0,by omega⟩ = initialPacket e (cityWord p.path (visitOrder t)))
    (j : Fin M) :
    edgeLabel e root p (firstSite p j) (f (firstSite p j))
        (((firstRead p (firstSite p j)).map f).sum) =
      some (visitOrder t j, t.val (visitOrder t j)) := by
  simp only [edgeLabel, first_index, first_at e p (visitOrder t) f start, decodeCity_apply]
  by_cases h : j.val+1 < M
  · rw [if_pos h, next_at e p (visitOrder t) f start j h, decodeCity_apply,
      visit_next t j ⟨j.val+1,h⟩ rfl]
  · rw [if_neg h, visit_last t j h]

theorem edge_none (e : Fin (M+1) ↪ F) (root : Fin M) (p : Route d M)
    (u : Place d) (h : ∀ j, firstSite p j ≠ u) (x y : F) : edgeLabel e root p u x y = none := by
  have noIndex : ¬∃ j, firstSite p j = u := fun ⟨j, hj⟩ => h j hj
  simp only [edgeLabel, indexOfCity, dif_neg noIndex]

#print axioms Andreev.Direct.edge_label
#print axioms Andreev.Direct.edge_none

end Andreev.Direct
