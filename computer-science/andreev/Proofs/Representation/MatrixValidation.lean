import MatrixCost

namespace Andreev.Bit

open DG285.Membership.FieldInput

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {r : I → RawMatrix} {t : I → MatrixData}

theorem MatrixCost.irreducible (h : MatrixCost x (fun i => (t i).raw)) :
    WordTime x (fun i => [truthBit (Irreducible (t i).f)]) := by
  refine (h.modulus.trial h.base h.degree h.order).congr (fun _ => rfl) ?_
  intro i
  apply congrArg (fun b => [b])
  apply Bool.eq_iff_iff.mpr
  rw [truthBit_iff,trialIrreducible_correct _ (t i).hm]

/-- The order computation is capped by the number of supplied cells
before the machine attempts the irreducibility test. -/
theorem MatrixCost.valid (h : MatrixCost x r) :
    WordTime x (fun i => [truthBit (r i).valid]) := by
  refine h.shaped.cases ?_ ?_
  · let J := {i : I // truthBit (r i).shaped = true}
    let s (j : J) := j.val
    have hex (j : J) := (r (s j)).shaped_iff.mp ((truthBit_iff _).mp j.property)
    choose t ht using hex
    have data : MatrixCost (fun j => x (s j)) (fun j => (t j).raw) :=
      (funext ht).symm ▸ h.reindex s
    refine data.irreducible.congr (fun _ => rfl) ?_
    intro j
    rw [← ht j,MatrixData.valid_iff]
  · refine (WordTime.fixed _ [false]).congr (fun _ => rfl) ?_
    intro j
    apply congrArg (fun b => [b])
    apply Bool.eq_iff_iff.mpr
    rw [truthBit_iff]
    refine ⟨by simp,?_⟩
    rintro ⟨t,he,_⟩
    exact j.property.symm.trans ((truthBit_iff _).mpr ((r j.val).shaped_iff.mpr ⟨t,he⟩))

#print axioms MatrixCost.irreducible
#print axioms MatrixCost.valid

end Andreev.Bit
