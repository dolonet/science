import ExtendBase
import DescendValues

namespace Andreev.Raise

open Polynomial Andreev.Projection

variable {F K : Type} [Field F] [Field K] [Fintype F] (e : F →+* K)

abbrev Fits (F : Type) [Field F] (k : ℕ) (S : F → Set F) :=
  {P : BoundedPolynomial F k // ∀ x, P.val.eval x ∈ S x}

theorem extend_fit {k : ℕ} (hk : k < Fintype.card F) (S : F → Set F) :
    ∃ b : Fits F k S ≃ {P : K[X] // Old (kept e) (source e S) k P},
      ∀ P, (b P).val = P.val.val.map e := by
  let f (P : Fits F k S) : {P : K[X] // Old (kept e) (source e S) k P} :=
    ⟨P.val.val.map e, by rw [natDegree_map_eq_of_injective e.injective]; exact P.val.property,
      (eval_source e S _).mpr P.property⟩
  have inj : Function.Injective f := by
    intro P Q h
    exact Subtype.ext (Subtype.ext (Polynomial.map_injective e e.injective
      (congrArg Subtype.val h)))
  have sur : Function.Surjective f := by
    intro P
    have vals (x : F) : ∃ y : F, e y = P.val.eval (e x) := by
      obtain ⟨z,_,hz⟩ := (mem_source e S x _).mp (P.property.2 _ (mem_kept e x))
      exact ⟨z,hz⟩
    obtain ⟨g,hd,eq⟩ := descend e hk P.val P.property.1 vals
    have rows := P.property.2
    rw [← eq] at rows
    exact ⟨⟨⟨g,hd⟩,(eval_source e S g).mp rows⟩,Subtype.ext eq⟩
  exact ⟨Equiv.ofBijective f ⟨inj,sur⟩,fun _ => rfl⟩

#print axioms extend_fit

end Andreev.Raise
