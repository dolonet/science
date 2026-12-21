import JumpCore

namespace Andreev.Trace.Jump

open Polynomial

variable {K Y T A : Type} [Field K]

def constrained (S : K → Set K) (x : T → K) (read : T → K → Y)
    (R : T → Y → Prop) (z : K) : Set K :=
  {a | a ∈ S z ∧ ∀ t, x t = z → R t (read t a)}

theorem restrict_fit {k : ℕ} {S : K → Set K} (e : A ≃ Fit k S)
    (x : T → K) (read : T → K → Y) (r : A → T → Y)
    (ok : ∀ a t, read t ((e a).val.eval (x t)) = r a t) (R : T → Y → Prop) :
    ∃ g : {a : A // ∀ t, R t (r a t)} ≃ Fit k (constrained S x read R),
      ∀ a, (g a).val = (e a.val).val := by
  let passes (P : K[X]) : Prop := ∀ t, R t (read t (P.eval (x t)))
  have hpasses (a : A) : (∀ t, R t (r a t)) ↔ passes (e a).val := by
    simp only [passes, ok]
  let lift := Equiv.subtypeEquiv (q := fun P : Fit k S => passes P.val) e hpasses
  let flatten := Equiv.subtypeSubtypeEquivSubtypeInter
    (fun P : K[X] => P.natDegree ≤ k ∧ ∀ z, P.eval z ∈ S z) passes
  let fit := Equiv.subtypeEquivRight (fun P : K[X] => show
      (P.natDegree ≤ k ∧ ∀ z, P.eval z ∈ S z) ∧ passes P ↔
        P.natDegree ≤ k ∧ ∀ z, P.eval z ∈ constrained S x read R z from by
    constructor
    · rintro ⟨⟨hdeg, hrows⟩, hpass⟩
      exact ⟨hdeg, fun z => ⟨hrows z, fun t ht => ht ▸ hpass t⟩⟩
    · rintro ⟨hdeg, hrows⟩
      exact ⟨⟨hdeg, fun z => (hrows z).1⟩, fun t => (hrows (x t)).2 t rfl⟩)
  exact ⟨(lift.trans flatten).trans fit, fun _ => rfl⟩

theorem restrict_pair {B : Type} (P : A → Prop) :
    ∃ g : ({a : A // P a} × B) ≃ {w : A × B // P w.1},
      ∀ a b, (g (a, b)).val = (a.val, b) := by
  let g : ({a : A // P a} × B) ≃ {w : A × B // P w.1} :=
    { toFun := fun w => ⟨(w.1.val, w.2), w.1.property⟩
      invFun := fun w => (⟨w.val.1, w.property⟩, w.val.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact ⟨g, fun _ _ => rfl⟩

#print axioms Andreev.Trace.Jump.restrict_fit
#print axioms Andreev.Trace.Jump.restrict_pair

end Andreev.Trace.Jump
