import CopyMap

namespace Andreev.Routing

open Andreev.Network

variable {V E I A X : Type}

def AtVertex (s t : A → X) (F : Finset A) (x : X) : Prop :=
  ∃ i ∈ F, s i = x ∨ t i = x

def Linked (s t : A → X) (F : Finset A) : Prop :=
  ∀ P : X → Prop, (∀ i ∈ F, P (s i) ↔ P (t i)) →
    ∀ x y, AtVertex s t F x → AtVertex s t F y → P x → P y

def Meets (s t : A → X) (F G : Finset A) : Prop :=
  ∃ x, AtVertex s t F x ∧ AtVertex s t G x

def Regions (s t : A → X) (R : V → Finset A) : Prop :=
  (∀ v, (R v).Nonempty ∧ Linked s t (R v)) ∧ ∀ u v, Meets s t (R u) (R v) → u = v

structure Segments (H : Graph V E I) (s t : A → X) (R : V → Finset A) (M : E → Finset A) : Prop where
  regions : Regions s t R
  links : ∀ e, Linked s t (M e)
  separate : ∀ e f, Meets s t (M e) (M f) → e = f
  left : ∀ e, Meets s t (M e) (R (H.src e))
  right : ∀ e, Meets s t (M e) (R (H.dst e))
  incident : ∀ e v, Meets s t (M e) (R v) → v = H.src e ∨ v = H.dst e

def Crosses (H : Graph V E I) (s t : A → X) (R : V → Finset A) (e : E) (i : A) : Prop :=
  (AtVertex s t (R (H.src e)) (s i) ∧ AtVertex s t (R (H.dst e)) (t i)) ∨
  (AtVertex s t (R (H.dst e)) (s i) ∧ AtVertex s t (R (H.src e)) (t i))

theorem Segments.eq_of_shared_address {H : Graph V E I} {s t : A → X}
    {R : V → Finset A} {M : E → Finset A} (h : Segments H s t R M)
    {e f : E} {i : A} (he : i ∈ M e) (hf : i ∈ M f) : e = f :=
  h.separate e f ⟨s i, ⟨i, he, Or.inl rfl⟩, ⟨i, hf, Or.inl rfl⟩⟩

#print axioms Segments.eq_of_shared_address

end Andreev.Routing
