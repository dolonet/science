import TraceControls

namespace Andreev.Two

open DG29.TraceControls

variable {F K X Y D R : Type} [Field F] [Field K] [Algebra F K] {T : Finset K}
  (S : RowSystem F K X Y D R T) (op : K → K) (P : X → F → F → Prop)

/-- At a site test both local coordinates. At each auxiliary address
require the value of its functional to vanish. Other rows are open. -/
def localLists (r : K) : Set K := {v |
  (∀ a, S.siteAddress a = r →
    P a (S.readings a (op v)).1 (S.readings a (op v)).2) ∧
  ∀ y, S.auxAddress y = r → S.auxiliary y (op v) = 0}

theorem mem_local_site (a : X) (v : K) :
    v ∈ localLists S op P (S.siteAddress a) ↔
      P a (S.readings a (op v)).1 (S.readings a (op v)).2 := by
  refine ⟨fun h => h.1 a rfl, fun h => ⟨?_,?_⟩⟩
  · intro b eq
    have e : Sum.inl b = (Sum.inl a : X ⊕ Y) := S.address.injective (Subtype.ext eq)
    exact Sum.inl.inj e ▸ h
  · intro y eq
    have e : Sum.inr y = (Sum.inl a : X ⊕ Y) := S.address.injective (Subtype.ext eq)
    cases e

theorem mem_local_aux (y : Y) (v : K) :
    v ∈ localLists S op P (S.auxAddress y) ↔ S.auxiliary y (op v) = 0 := by
  refine ⟨fun h => h.2 y rfl, fun h => ⟨?_,?_⟩⟩
  · intro a eq
    have e : Sum.inl a = (Sum.inr y : X ⊕ Y) := S.address.injective (Subtype.ext eq)
    cases e
  · intro b eq
    have e : Sum.inr b = (Sum.inr y : X ⊕ Y) := S.address.injective (Subtype.ext eq)
    exact Sum.inr.inj e ▸ h

theorem mem_local_outside {r : K} (hr : r ∉ T) (v : K) :
    v ∈ localLists S op P r :=
  ⟨fun a he => (hr (he ▸ (S.address (.inl a)).property)).elim,
   fun y he => (hr (he ▸ (S.address (.inr y)).property)).elim⟩

theorem pass_local (w : K → K) :
    (∀ r ∈ T, w r ∈ localLists S op P r) ↔
      (∀ a, P a (S.readings a (op (w (S.siteAddress a)))).1
        (S.readings a (op (w (S.siteAddress a)))).2) ∧
      (∀ y, S.auxiliary y (op (w (S.auxAddress y))) = 0) := by
  constructor
  · intro h
    exact ⟨fun a => (mem_local_site S op P a _).mp (h _ (S.address (.inl a)).property),
      fun y => (mem_local_aux S op P y _).mp (h _ (S.address (.inr y)).property)⟩
  · rintro ⟨hp,hy⟩ r _
    exact ⟨fun a eq => eq ▸ hp a,fun y eq => eq ▸ hy y⟩

#print axioms mem_local_site
#print axioms mem_local_aux
#print axioms mem_local_outside
#print axioms pass_local

end Andreev.Two
