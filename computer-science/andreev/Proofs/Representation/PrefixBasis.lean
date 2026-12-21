import InverseNumber
import Mathlib.LinearAlgebra.LinearIndependent
import Mathlib.Data.Matrix.Basic

namespace Andreev.Bit

open scoped BigOperators
open Matrix

variable {C R K : Type} [Field K]

/-- A column is selected when it is outside the span of all earlier columns. -/
def leadingCol (f : Numbering C) (a : C → R → K) (c : C) : Prop :=
  a c ∉ Submodule.span K (a '' {d | (f.rank d).val < (f.rank c).val})

theorem leadingCol_linearIndependent (f : Numbering C) (a : C → R → K) :
    LinearIndependent K (fun c : {c // leadingCol f a c} => a c.val) := by
  classical
  rw [linearIndependent_iff']
  intro s g hsum i hi
  by_contra hgi
  let t := s.filter (fun j => g j ≠ 0)
  have ht : t.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨hi, hgi⟩⟩
  obtain ⟨j, hj, hjmax⟩ := Finset.exists_max_image t (fun j => (f.rank j.val).val) ht
  have ⟨hjs, hgj⟩ := Finset.mem_filter.mp hj
  let p := Submodule.span K (a '' {d | (f.rank d).val < (f.rank j.val).val})
  have hrest : (∑ k ∈ s.erase j, g k • a k.val) ∈ p := by
    apply Submodule.sum_mem
    intro k hk
    by_cases hgk : g k = 0
    · simp [hgk]
    · have hkt : k ∈ t := Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase hk, hgk⟩
      have hlt : (f.rank k.val).val < (f.rank j.val).val := by
        apply lt_of_le_of_ne (hjmax k hkt)
        intro heq
        have hkj : k = j := Subtype.ext (f.elem.symm.injective (Fin.ext heq))
        exact (Finset.ne_of_mem_erase hk) hkj
      exact p.smul_mem _ (Submodule.subset_span ⟨k.val, hlt, rfl⟩)
  have hzero : (∑ k ∈ s.erase j, g k • a k.val) + g j • a j.val = 0 :=
    (Finset.sum_erase_add s (fun k => g k • a k.val) hjs).trans hsum
  have hmem : g j • a j.val ∈ p := by
    have hneg : g j • a j.val = -(∑ k ∈ s.erase j, g k • a k.val) :=
      add_eq_zero_iff_eq_neg.mp (by simpa only [add_comm] using hzero)
    exact hneg.symm ▸ p.neg_mem hrest
  exact j.property ((Submodule.smul_mem_iff p hgj).mp hmem)

theorem leadingCol_span (f : Numbering C) (a : C → R → K) :
    Submodule.span K (Set.range (fun c : {c // leadingCol f a c} => a c.val)) =
      Submodule.span K (Set.range a) := by
  classical
  let p := Submodule.span K (Set.range (fun c : {c // leadingCol f a c} => a c.val))
  change p = Submodule.span K (Set.range a)
  apply le_antisymm
  · exact Submodule.span_mono (by rintro _ ⟨c, rfl⟩; exact ⟨c.val, rfl⟩)
  · apply Submodule.span_le.mpr
    rintro _ ⟨c, rfl⟩
    induction c using (measure fun d => (f.rank d).val).wf.induction with
    | h c ih =>
      by_cases hc : leadingCol f a c
      · exact Submodule.subset_span ⟨⟨c, hc⟩, rfl⟩
      · apply (Submodule.span_le.mpr ?_) (not_not.mp hc)
        rintro _ ⟨d, hd, rfl⟩
        exact ih d hd

theorem mem_span_range_iff_exists_mulVec [Fintype C] (a : C → R → K) (b : R → K) :
    b ∈ Submodule.span K (Set.range a) ↔ ∃ z, (Matrix.of fun r c => a c r) *ᵥ z = b := by
  rw [mem_span_range_iff_exists_fun]
  apply exists_congr
  intro z
  have hsum : ∑ c, z c • a c = (Matrix.of fun r c => a c r) *ᵥ z := by
    funext r
    simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
  rw [hsum]

#print axioms leadingCol
#print axioms leadingCol_linearIndependent
#print axioms leadingCol_span
#print axioms mem_span_range_iff_exists_mulVec

end Andreev.Bit
