import CutSwap
import CostPrograms

namespace Andreev.NearTable

open Andreev.Projection Andreev.Cuts DG285.ProgramCost

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {S : Finset K} {s k : ℕ}

def prefixRows (T : Table S s) (j : ℕ) : Finset K :=
  (Finset.univ.filter (fun i : Fin s => i.val < j)).image T.dataAddress

private theorem dataAddress_mem_prefixRows (T : Table S s) (j : ℕ) (i : Fin s) :
    T.dataAddress i ∈ prefixRows T j ↔ i.val < j := by
  constructor
  · intro hi
    obtain ⟨a, ha, e⟩ := Finset.mem_image.mp hi
    rw [T.dataAddress.injective e] at ha
    exact (Finset.mem_filter.mp ha).2
  · intro hi
    exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, rfl⟩

theorem table_mix {T : Table S s} {u : Program S} {x y : Input s}
    {f g : BoundedPolynomial K k}
    (hf : ProgramTableFits T u x f) (hg : ProgramTableFits T u y g) {j : ℕ}
    (he : state k (prefixRows T j) f.val.eval = state k (prefixRows T j) g.val.eval) :
    Accepts T k u (fun i => if i.val < j then x i else y i) := by
  obtain ⟨h, eval_h⟩ := swap_suffix (prefixRows T j) f g he
  refine ⟨h, ?_, ?_, ?_⟩
  · intro z hz
    rw [eval_h]
    split_ifs
    · exact hf.1 z hz
    · exact hg.1 z hz
  · intro i
    by_cases hi : i.val < j
    · simpa only [eval_h, if_pos hi, if_pos ((dataAddress_mem_prefixRows T j i).2 hi)]
        using hf.2.1 i
    · simpa only [eval_h, if_neg hi, if_neg (mt (dataAddress_mem_prefixRows T j i).1 hi)]
        using hg.2.1 i
  · intro z
    have hz : (z : K) ∉ prefixRows T j := by
      intro hz
      obtain ⟨i, _, e⟩ := Finset.mem_image.mp hz
      exact T.dataOutsideSwitch i (e ▸ z.property)
    rw [eval_h, if_neg hz]
    exact hg.2.2 z

end Andreev.NearTable

#print axioms Andreev.NearTable.table_mix
