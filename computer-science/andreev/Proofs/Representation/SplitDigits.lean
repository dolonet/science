import DigitLabels
import OrderedProducts

open Polynomial Andreev.CubicFiber DG285.SignedRecovery
open scoped BigOperators

namespace Andreev.Digits

variable {E T : Type*} [Field E] [Fintype T] {y : T → E} {e : T}
  {V : Submodule (ZMod 3) (T → ZMod 3)} {χ : Eˣ →* Multiplicative (ZMod 3)}

/-- In the split case the three exponents are independent. The resulting
trace is the sum of the two explicit products and has degree at most six
per factor, including the empty product. -/
theorem exact_split_digits (B : FactorBasis y e V χ) (g : Eˣ) :
    ∃ F : (Fin B.n → Fin 3) ≃ OrderedProducts (∏ j, B.H j) (y e) g (RingHom.id E) False,
      (∀ c, (F c).p + (F c).m = plus B.H g c + minus B.H g c) ∧
      ∀ c, ((F c).p + (F c).m).natDegree ≤ 6 * B.n ∧
        ∀ t, Reads χ (F c).p (∏ j, B.H j) (y t) (Multiplicative.toAdd (χ g) +
          ∑ i, (((c i).val : ZMod 3) - 1) * Multiplicative.toAdd (χ (B.val i t))) := by
  let f (c : Fin B.n → Fin 3) : OrderedProducts (∏ j, B.H j) (y e) g (RingHom.id E) False :=
    ⟨plus B.H g c, minus B.H g c, (pair B.H g c).prod_eq, (anchors B.H g c B.anchor).1,
      (anchors B.H g c B.anchor).2, fun h => h.elim⟩
  have hp (p : OrderedProducts (∏ j, B.H j) (y e) g (RingHom.id E) False) :
      ∃! c, f c = p := by
    let r : DG285.Sign.Roots (∏ j, B.H j) (p.p + p.m) := ⟨p.p, p.m, rfl, p.product⟩
    obtain ⟨c, ⟨h₁, h₂⟩, huniq⟩ := anchored_root_exponents B.H B.irred
      (fun i j h he => h (B.separate i j he)) (y e) B.anchor g r p.first
    refine ⟨c, OrderedProducts.ext _ _ h₁.symm h₂.symm, ?_⟩
    intro b hb
    exact huniq b ⟨congrArg OrderedProducts.p hb.symm, congrArg OrderedProducts.m hb.symm⟩
  have hf : Function.Bijective f := by
    constructor
    · intro a b hab
      exact (hp (f b)).unique hab rfl
    · exact fun p => (hp p).exists
  refine ⟨Equiv.ofBijective f hf, fun _ => rfl, fun c => ⟨?_, fun t => ?_⟩⟩
  · simpa only [Fintype.card_fin] using degree_bound B.H g c B.degree
  · exact exists_plus_div_label χ g B.H (y t) (fun j => B.val j t) (fun j => B.eval j t) c

/-- The split trace has bounded degree and reads all chosen digits. -/
theorem split_digits (B : FactorBasis y e V χ) (g : Eˣ) :
    ∃ F : (Fin B.n → Fin 3) ≃ OrderedProducts (∏ j, B.H j) (y e) g (RingHom.id E) False,
      ∀ c, ((F c).p + (F c).m).natDegree ≤ 6 * B.n ∧
        ∀ t, Reads χ (F c).p (∏ j, B.H j) (y t) (Multiplicative.toAdd (χ g) +
          ∑ i, (((c i).val : ZMod 3) - 1) * Multiplicative.toAdd (χ (B.val i t))) := by
  obtain ⟨F, _, hF⟩ := exact_split_digits B g
  exact ⟨F, hF⟩

#print axioms exact_split_digits
#print axioms split_digits

end Andreev.Digits
