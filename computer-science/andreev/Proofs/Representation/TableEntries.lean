import OffsetEquiv

namespace Andreev.Bit

open Andreev.Network Andreev.Projection

variable {K : Type} [Field K] {q k n : ℕ} {P : (Fin n → Bool) → Prop}
  (e : Fin q ≃ K) (w : ReadableTable K k P)

/-- Row-major bit matrix in the supplied field numbering. -/
def entries (v : Fin (q*q)) : Bool :=
  let u := finProdFinEquiv.symm v
  w.matrix (e u.1) (e u.2)

theorem entries_iff (g : BoundedPolynomial K k) :
    FitsMatrix e (entries e w) g ↔ ∀ x, w.matrix x (g.val.eval x) = true := by
  simp only [FitsMatrix,entries,Equiv.symm_apply_apply,Equiv.apply_symm_apply]
  exact ⟨fun h x => by simpa using h (e.symm x), fun h i => h (e i)⟩

def entriesEquiv : {g : BoundedPolynomial K k // FitsMatrix e (entries e w) g} ≃
    {a // P a} :=
  (Equiv.subtypeEquivRight (entries_iff e w)).trans w.equiv

def entriesEligible : {g : BoundedPolynomial K k // Eligible e (entries e w) false g} ≃
    {a // P a} :=
  (Equiv.subtypeEquivRight (by intro g; simp [Eligible])).trans (entriesEquiv e w)

def forwardPoly (a : {a // P a}) : BoundedPolynomial K k :=
  (w.equiv.symm a).val

theorem forward_fits (a : {a // P a}) : FitsMatrix e (entries e w) (forwardPoly w a) :=
  (entries_iff e w _).mpr (w.equiv.symm a).property

noncomputable def offsetEntries (a : {a // P a}) :
    {g : BoundedPolynomial K k //
      Eligible e (offsetMatrix e (entries e w) (forwardPoly w a)) true g} ≃
      {z : {a // P a} // z.val ≠ a.val} := by
  refine (offsetEquiv e _ _).trans (Equiv.subtypeEquiv (entriesEquiv e w) ?_)
  intro g
  have hh : g.val = forwardPoly w a ↔ (entriesEquiv e w g).val = a.val := by
    change g.val = ((entriesEquiv e w).symm a).val ↔ _
    rw [Subtype.val_inj,Subtype.val_inj,Equiv.eq_symm_apply]
  exact not_congr hh

#print axioms entries_iff
#print axioms entriesEquiv
#print axioms entriesEligible
#print axioms forward_fits
#print axioms offsetEntries

end Andreev.Bit
