import Andreev.Projection
import Mathlib.Data.Finset.Sort
import Mathlib.Order.Interval.Finset.Fin

namespace Andreev.Cuts

variable {K : Type} [Fintype K]

/-- The first `j` selected rows end at a selected row. -/
theorem split_row (e : K ≃ Fin (Fintype.card K)) (T : Finset K)
    (j : ℕ) (hj : 0 < j) (ht : j ≤ T.card) :
    ∃ t ∈ T, (T.filter (fun x => e x ≤ e t)).card = j := by
  let S := T.map e.toEmbedding
  have hS : S.card = T.card := Finset.card_map _
  let r := S.orderIsoOfFin rfl
  let i : Fin S.card := ⟨j - 1, by omega⟩
  have rows (k : Fin S.card) : e.symm (r k).val ∈ T := by
    obtain ⟨x, hx, he⟩ := Finset.mem_map.mp (r k).property
    simpa [← he] using hx
  let t := e.symm (r i).val
  refine ⟨t, rows i, ?_⟩
  have hcard : (Finset.Iic i).card = (T.filter (fun x => e x ≤ e t)).card := by
    refine Finset.card_bij (fun k _ => e.symm (r k).val) ?_ ?_ ?_
    · intro k hk
      have hki := Finset.mem_Iic.mp hk
      have hr := r.monotone hki
      exact Finset.mem_filter.mpr ⟨rows k, by simpa [t] using hr⟩
    · intro a _ b _ hab
      exact r.injective (Subtype.ext (e.symm.injective hab))
    · intro x hx
      obtain ⟨hxT, hxt⟩ := Finset.mem_filter.mp hx
      let y : S := ⟨e x, Finset.mem_map.mpr ⟨x, hxT, rfl⟩⟩
      have hy : y ≤ r i := by simpa [y, t] using hxt
      have hk : r.symm y ≤ i := by simpa using r.symm.monotone hy
      exact ⟨r.symm y, Finset.mem_Iic.mpr hk, by simp [y]⟩
  rw [← hcard, Fin.card_Iic]
  change j - 1 + 1 = j
  omega

/-- Strict boundaries represent all prefix sizes, including zero and the full size. -/
theorem split_row_strict (e : K ≃ Fin (Fintype.card K)) (T : Finset K) (j : ℕ) :
    (∃ b : Fin (Fintype.card K + 1),
      (T.filter (fun x => (e x).castSucc < b)).card = j) ↔ j ≤ T.card := by
  constructor
  · rintro ⟨b, hb⟩
    rw [← hb]
    exact Finset.card_filter_le _ _
  · intro ht
    by_cases hj : j = 0
    · subst j
      refine ⟨0, Finset.card_eq_zero.mpr ?_⟩
      ext x
      simp
    · obtain ⟨t, _, htj⟩ := split_row e T j (Nat.pos_of_ne_zero hj) ht
      refine ⟨(e t).succ, ?_⟩
      have hprefix : T.filter (fun x => (e x).castSucc < (e t).succ) =
          T.filter (fun x => e x ≤ e t) := by
        ext x
        simp only [Finset.mem_filter]
        change (x ∈ T ∧ (e x).val < (e t).val + 1) ↔ (x ∈ T ∧ (e x).val ≤ (e t).val)
        rw [Nat.lt_succ_iff]
      rw [hprefix, htj]

end Andreev.Cuts

#print axioms Andreev.Cuts.split_row
#print axioms Andreev.Cuts.split_row_strict
