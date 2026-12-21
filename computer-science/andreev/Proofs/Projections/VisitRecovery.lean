import RouteOrder

namespace Andreev.Direct

open Andreev.Cuts

theorem visit_recovery {M : ℕ} (root : Fin M) (v : Fin M → Fin M) :
    (begins root v ∧ Function.Bijective v) ↔
      ∃! t : Tours root, v = (visitOrder t : Fin M → Fin M) := by
  constructor
  · rintro ⟨first, bijective⟩
    let reindex := finCongr (Fintype.card_fin M)
    let e := reindex.trans (Equiv.ofBijective v bijective)
    obtain ⟨t, orbit⟩ := order_tour root e (fun i hi => first (reindex i) hi)
    have recover : v = (visitOrder t : Fin M → Fin M) := by
      funext i
      rw [visit_at]
      exact (congrArg v (reindex.apply_symm_apply i)).symm.trans (orbit (reindex.symm i)).symm
    refine ⟨t, recover, fun u hu => tour_equal u t root (fun i => ?_)⟩
    calc
      (u.val : Fin M → Fin M)^[i.val] root = visitOrder u (reindex i) :=
        (visit_at u (reindex i)).symm
      _ = visitOrder t (reindex i) := congrFun (hu.symm.trans recover) (reindex i)
      _ = (t.val : Fin M → Fin M)^[i.val] root := visit_at t (reindex i)
  · rintro ⟨t, rfl, _⟩
    exact ⟨visit_begins t, (visitOrder t).bijective⟩

#print axioms Andreev.Direct.visit_recovery

end Andreev.Direct
