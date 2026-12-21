import BooleanVerifier
import BooleanChecks

namespace Andreev.ShortTour

open Andreev.Network Andreev.VNP

theorem exact_compile {W T : Type} {s n : ℕ} {p : (W → Bool) → Prop}
    (h : Checks id s p) (e : W ≃ Fin n) (equiv : {z // p z} ≃ T) :
    ∃ (m : ℕ) (c : RawCircuit n m), m ≤ n + s + 3 ∧
      ∃ (f : {x // c.accepted x} ≃ T), ∀ (x : {x // c.accepted x}),
        (equiv.symm (f x)).val = x.val ∘ e := by
  obtain ⟨formula, hsize, heval⟩ := h
  obtain ⟨m, c, hbound, hcheck⟩ := compile_boolean e formula
  have accepts (x : Fin n → Bool) : c.accepted x ↔ p (x ∘ e) :=
    (hcheck x).trans (heval (x ∘ e))
  let reindex : {x // c.accepted x} ≃ {z // p z} :=
    { toFun := fun x => ⟨x.val ∘ e, (accepts x.val).mp x.property⟩
      invFun := fun z => ⟨z.val ∘ e.symm, (accepts _).mpr (by
        simpa [Function.comp_def] using z.property)⟩
      left_inv := fun x => Subtype.ext (funext fun i => by simp)
      right_inv := fun z => Subtype.ext (funext fun i => by simp) }
  refine ⟨m, c, hbound.trans ?_, reindex.trans equiv, ?_⟩
  · omega
  · intro x
    change (equiv.symm (equiv (reindex x))).val = (reindex x).val
    rw [equiv.symm_apply_apply]

#print axioms Andreev.ShortTour.exact_compile

end Andreev.ShortTour
