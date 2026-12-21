import TraceReadout

namespace Andreev.Digits

open Polynomial Multiplicative Andreev.CubicFiber

/-- Row tests that force passage on a dense set preserve the exact trace. -/
theorem exact_of_dense {K E T : Type} [Field K] [Field E] [Fintype K] [Fintype T]
    {ι : K →+* E} {x : T → K} {e : T} {V : Submodule (ZMod 3) (T → ZMod 3)}
    {χ : Eˣ →* Multiplicative (ZMod 3)} {W : K[X]} {g : Eˣ} {D : ℕ}
    {B : FactorBasis (ι ∘ x) e V χ} {φ : Fin 3 ≃ ZMod 3}
    {S : (Fin B.n → Fin 3) → E[X]} {U : Finset K}
    (dense : ∀ R : Finset K, 2 * Fintype.card K ≤ 3 * R.card → ExactTrace ι x e V χ W g R D B φ S)
    (test : ∀ Z : K[X], Pass ι W (x e) g U D Z →
      ∃ R : Finset K, 2 * Fintype.card K ≤ 3 * R.card ∧ Pass ι W (x e) g R D Z) :
    ExactTrace ι x e V χ W g U D B φ S := by
  have restrict {R : Finset K} {Z : K[X]} (h : Pass ι W (x e) g Finset.univ D Z) :
      Pass ι W (x e) g R D Z :=
    ⟨h.1, h.2.1, fun a _ => h.2.2 a (Finset.mem_univ a)⟩
  have univ_dense : 2 * Fintype.card K ≤ 3 * (Finset.univ : Finset K).card := by
    rw [Finset.card_univ]
    omega
  obtain ⟨full, hread, hcode⟩ := dense Finset.univ univ_dense
  letI : Finite {δ : T → ZMod 3 // δ ∈ V ∧ δ e = toAdd (χ g)} :=
    Finite.of_injective _ Subtype.val_injective
  letI : Finite {Z : K[X] // Pass ι W (x e) g Finset.univ D Z} :=
    Finite.of_injective full.symm full.symm.injective
  have pass_iff (Z : K[X]) : Pass ι W (x e) g Finset.univ D Z ↔ Pass ι W (x e) g U D Z := by
    refine ⟨restrict, ?_⟩
    intro hZ
    obtain ⟨R, hR, hpass⟩ := test Z hZ
    obtain ⟨other, _, _⟩ := dense R hR
    let include : {P : K[X] // Pass ι W (x e) g Finset.univ D P} →
        {P : K[X] // Pass ι W (x e) g R D P} := fun P => ⟨P.val, restrict P.property⟩
    have surj : Function.Surjective include :=
      (Finite.injective_iff_surjective_of_equiv (full.symm.trans other)).mp
        (fun _ _ h => Subtype.ext (congrArg (fun Q => Q.val) h))
    obtain ⟨P, hP⟩ := surj ⟨Z, hpass⟩
    have heq : P.val = Z := congrArg Subtype.val hP
    rw [← heq]
    exact P.property
  exact ⟨full.trans (Equiv.subtypeEquivRight pass_iff), hread, hcode⟩

#print axioms Andreev.Digits.exact_of_dense

end Andreev.Digits
