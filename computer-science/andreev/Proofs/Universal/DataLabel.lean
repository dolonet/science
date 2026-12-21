import LocalLists
import Andreev.Padding

namespace Andreev.Two
open DG29.TraceControls

variable {F K X Y D R : Type} [Field F] [Field K] [Algebra F K] {T : Finset K}
  (S : RowSystem F K X Y D R T) (op : K ≃ K)

/-- The retained data-row symbol for a bit after padding. -/
noncomputable def dataSymbol (a : X) (v : Bool → F) (Z : Finset K) (b : Bool) : K :=
  (Andreev.rootProduct Z).eval (S.siteAddress a) * op.symm ((S.readings a).symm (v b, 0))

theorem data_symbols [DecidableEq K] (P : X → F → F → Prop) (a : X)
    (v : Bool → F) (inj : Function.Injective v)
    (hp : ∀ t w, P a t w ↔ (∃ b, t = v b) ∧ w = 0)
    (U Z : Finset K) (hd : Disjoint U Z) (ha : S.siteAddress a ∈ U)
    (L : K → Set K)
    (eq : ∀ t, t ∈ L (S.siteAddress a) ↔ t ∈ localLists S op P (S.siteAddress a)) :
    Function.Injective (dataSymbol S op a v Z) ∧
    (∀ y, y ∈ Andreev.paddedRow U Z L (S.siteAddress a) ↔
      ∃ b, y = dataSymbol S op a v Z b) ∧
    ∀ y b, y = dataSymbol S op a v Z b ↔
      S.readings a (op (y / (Andreev.rootProduct Z).eval (S.siteAddress a))) = (v b, 0) := by
  let c := (Andreev.rootProduct Z).eval (S.siteAddress a)
  have hc : c ≠ 0 := fun h =>
    Finset.disjoint_left.mp hd ha ((Andreev.eval_rootProduct_eq_zero_iff Z _).mp h)
  have decode (y : K) (b : Bool) : y = dataSymbol S op a v Z b ↔
      S.readings a (op (y / c)) = (v b, 0) := by
    constructor
    · rintro rfl
      change S.readings a (op ((c * op.symm ((S.readings a).symm (v b, 0))) / c)) = _
      rw [mul_comm c, mul_div_cancel_right₀ _ hc]
      simp
    · intro h
      have h' : y / c = op.symm ((S.readings a).symm (v b, 0)) := by
        simpa using congrArg (fun p => op.symm ((S.readings a).symm p)) h
      change y = c * _
      rw [mul_comm]
      exact (div_eq_iff hc).mp h'
  refine ⟨?_, ?_, decode⟩
  · intro b b' h
    have e := (decode _ b).mp rfl
    have e' := (decode _ b').mp h
    exact inj (congrArg Prod.fst (e.symm.trans e'))
  · intro y
    simp only [Andreev.paddedRow, if_pos ha, Set.mem_image]
    constructor
    · rintro ⟨t, ht, rfl⟩
      obtain ⟨⟨b, hb⟩, hzero⟩ := (hp _ _).mp ((mem_local_site S op P a t).mp ((eq t).mp ht))
      exact ⟨b, (decode _ b).mpr (by
        change S.readings a (op ((c * t) / c)) = _
        rw [mul_comm c, mul_div_cancel_right₀ _ hc]
        exact Prod.ext hb hzero)⟩
    · rintro ⟨b, rfl⟩
      refine ⟨op.symm ((S.readings a).symm (v b, 0)), ?_, rfl⟩
      apply (eq _).mpr
      rw [mem_local_site, Equiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
      exact (hp _ _).mpr ⟨⟨b, rfl⟩, rfl⟩

#print axioms Andreev.Two.dataSymbol
#print axioms Andreev.Two.data_symbols

end Andreev.Two
