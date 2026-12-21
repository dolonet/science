import InverseNumber
import SumNumber
import Mathlib.Data.Finset.Sort

open scoped BigOperators

namespace Andreev.Bit

variable {V : Type}

private noncomputable def indexFilter {n : ℕ} (p : Fin n → Prop) :
    Finset (Fin n) := by
  classical
  exact Finset.univ.filter p

private theorem mem_indexFilter {n : ℕ} (p : Fin n → Prop) (j : Fin n) :
    j ∈ indexFilter p ↔ p j := by
  classical
  simp [indexFilter]

private def selectedEquiv (e : Numbering V) (p : V → Prop) :
    ↥(indexFilter (fun j => p (e.elem j))) ≃ {v // p v} where
  toFun j := ⟨e.elem j.val, (mem_indexFilter (fun j => p (e.elem j)) j.val).mp j.property⟩
  invFun v := ⟨e.rank v.val, (mem_indexFilter (fun j => p (e.elem j)) _).mpr
    (by simpa only [Numbering.rank, Equiv.apply_symm_apply] using v.property)⟩
  left_inv j := Subtype.ext (e.elem.symm_apply_apply j.val)
  right_inv v := Subtype.ext (e.elem.apply_symm_apply v.val)

/-- Retain the selected elements in increasing order of their original indices. -/
noncomputable def Numbering.subtype (e : Numbering V) (p : V → Prop) :
    Numbering {v // p v} :=
  ⟨(indexFilter (fun j => p (e.elem j))).card,
    ((indexFilter (fun j => p (e.elem j))).orderIsoOfFin rfl).toEquiv.trans (selectedEquiv e p)⟩

private theorem card_filter_eq_sum_truthBit {n : ℕ} (p : Fin n → Prop) :
    (indexFilter p).card =
      ∑ j : Fin n, (if truthBit (p j) then 1 else 0 : ℕ) := by
  classical
  unfold indexFilter
  rw [← Nat.cast_id ((Finset.univ.filter p).card), ← Finset.sum_boole]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : p j <;> simp [truthBit, h]

theorem Numbering.subtype_size (e : Numbering V) (p : V → Prop) :
    (e.subtype p).size = ∑ j : Fin e.size, (if truthBit (p (e.elem j)) then 1 else 0 : ℕ) :=
  card_filter_eq_sum_truthBit (fun j => p (e.elem j))

theorem Numbering.rank_subtype_lt_rank_subtype (e : Numbering V) (p : V → Prop)
    (u v : {v // p v}) :
    (e.subtype p).rank u < (e.subtype p).rank v ↔ e.rank u.val < e.rank v.val := by
  change ((indexFilter (fun j => p (e.elem j))).orderIsoOfFin rfl).symm ((selectedEquiv e p).symm u) <
    ((indexFilter (fun j => p (e.elem j))).orderIsoOfFin rfl).symm ((selectedEquiv e p).symm v) ↔ _
  exact ((indexFilter (fun j => p (e.elem j))).orderIsoOfFin rfl).symm.lt_iff_lt

theorem Numbering.subtype_rank (e : Numbering V) (p : V → Prop) (v : {v // p v}) :
    ((e.subtype p).rank v).val = ∑ j : Fin e.size,
      (if truthBit (p (e.elem j) ∧ j.val < (e.rank v.val).val) then 1 else 0 : ℕ) := by
  classical
  let s := e.subtype p
  let earlier (j : Fin e.size) := p (e.elem j) ∧ j.val < (e.rank v.val).val
  let before := indexFilter earlier
  have pick (j : Fin e.size) (hj : j ∈ before) : p (e.elem j) :=
    ((mem_indexFilter earlier j).mp hj).1
  rw [← card_filter_eq_sum_truthBit]
  change (s.rank v).val = before.card
  rw [← Fin.card_Iio]
  refine Finset.card_bij'
    (fun i _ => e.rank (s.elem i).val)
    (fun j hj => s.rank ⟨e.elem j, pick j hj⟩) ?_ ?_ ?_ ?_
  · intro i hi
    have hlt : s.rank (s.elem i) < s.rank v := by
      simpa only [Numbering.rank, Equiv.symm_apply_apply] using Finset.mem_Iio.mp hi
    apply (mem_indexFilter earlier _).mpr
    simpa only [earlier, Numbering.rank, Equiv.apply_symm_apply] using
      And.intro (s.elem i).property ((e.rank_subtype_lt_rank_subtype p _ _).mp hlt)
  · intro j hj
    apply Finset.mem_Iio.mpr
    apply (e.rank_subtype_lt_rank_subtype p _ _).mpr
    simpa only [Numbering.rank, Equiv.symm_apply_apply] using
      ((mem_indexFilter earlier j).mp hj).2
  · intro i _
    apply s.elem.injective
    simp only [Numbering.rank, Equiv.apply_symm_apply]
  · intro j hj
    simp only [Numbering.rank, Equiv.apply_symm_apply, Equiv.symm_apply_apply]

#print axioms Numbering.subtype
#print axioms Numbering.subtype_size
#print axioms Numbering.subtype_rank
#print axioms Numbering.rank_subtype_lt_rank_subtype

end Andreev.Bit
