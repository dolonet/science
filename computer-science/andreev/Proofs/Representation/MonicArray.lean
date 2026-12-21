import PresentedReadout
import WordPower
import ArrayCheck

namespace Andreev.Bit

open Polynomial DG285.Membership.FieldInput

private theorem numericTable_injective {d p : ℕ} :
    Function.Injective (numericTable : (Fin d → Fin p) → List Bool) := by
  intro a b h
  have cells := List.ofFn_injective h
  have bit (i : Fin d) (j : Fin p) :
      decide (j.val < (a i).val) = decide (j.val < (b i).val) := by
    simpa only [Equiv.symm_apply_apply] using
      congrFun cells (finProdFinEquiv (i, j))
  funext i
  apply Fin.ext
  apply le_antisymm
  · by_contra! lt
    simpa [lt] using bit i (b i)
  · by_contra! lt
    simpa [lt] using bit i (a i)

private theorem lowerArray_table_cast {p d : ℕ} [Fact p.Prime]
    (f : Polynomial (ZMod p)) (h : f.natDegree = d) :
    numericTable (fun i : Fin d => lowerArray f (Fin.cast h.symm i)) =
      numericTable (lowerArray f) := by
  subst d
  rfl

/-- At a fixed degree, the array below the leading term determines a monic polynomial. -/
theorem monicArray_injective {p : ℕ} [Fact p.Prime] {f g : Polynomial (ZMod p)}
    (hf : f.Monic) (hg : g.Monic) (hd : f.natDegree = g.natDegree)
    (he : numericTable (lowerArray f) = numericTable (lowerArray g)) : f = g := by
  letI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have lower := numericTable_injective ((lowerArray_table_cast f hd).trans he)
  ext j
  rcases lt_trichotomy j g.natDegree with lt | eq | gt
  · exact ZMod.val_injective p (congrArg Fin.val (congrFun lower ⟨j, lt⟩))
  · rw [eq, ← hd, hf.coeff_natDegree, hd, hg.coeff_natDegree]
  · rw [coeff_eq_zero_of_natDegree_lt (hd.trans_lt gt), coeff_eq_zero_of_natDegree_lt gt]

private theorem monicFromDigits_coeff_below {p d : ℕ} [Fact p.Prime]
    (a : Fin d → ZMod p) (i : Fin d) : (monicFromDigits a).coeff i.val = a i := by
  simp only [monicFromDigits, coeff_add, coeff_X_pow, i.isLt.ne, if_false, zero_add,
    representative, finset_sum_coeff, coeff_monomial, Fin.val_eq_val]
  simpa only [Finset.mem_univ, if_true] using Finset.sum_ite_eq' Finset.univ i a

/-- A valid lower-coefficient array encodes exactly one monic polynomial of the given degree. -/
theorem monicArray_iff {p d : ℕ} [Fact p.Prime] {w : List Bool} :
    validArray d p w = true ↔ ∃! f : Polynomial (ZMod p),
      f.Monic ∧ f.natDegree = d ∧ numericTable (lowerArray f) = w := by
  rw [validArray_iff]
  constructor
  · rintro ⟨a, ha⟩
    let digits : Fin d → ZMod p := fun i => (a i).val
    let f := monicFromDigits digits
    have hm : f.Monic := monicFromDigits_monic digits
    have hd : f.natDegree = d := monicFromDigits_degree digits
    have harray : numericTable (lowerArray f) = w := by
      rw [← lowerArray_table_cast f hd, ← ha]
      apply congrArg numericTable
      funext i
      apply Fin.ext
      change (f.coeff i.val).val = (a i).val
      rw [monicFromDigits_coeff_below digits i]
      exact ZMod.val_natCast_of_lt (a i).isLt
    refine ⟨f, ⟨hm, hd, harray⟩, ?_⟩
    rintro g ⟨hgm, hgd, hgw⟩
    exact monicArray_injective hgm hm (hgd.trans hd.symm) (hgw.trans harray.symm)
  · rintro ⟨f, ⟨_, hd, hfw⟩, _⟩
    exact ⟨_, (lowerArray_table_cast f hd).trans hfw⟩

#print axioms monicArray_injective
#print axioms monicArray_iff

end Andreev.Bit
