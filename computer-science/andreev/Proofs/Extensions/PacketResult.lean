import PacketAux
import PacketEquiv

namespace Andreev.Subfield

open Function Finset Polynomial Andreev.Two Matrix

variable {F K V : Type} [Field F] [Field K] [Algebra F K] [Fintype F] [Fintype K]
  [Fintype V] {r : ℕ} {q : Extension F K r} {a : Sites q V}
  {b : OrbitBasis a} {g : Front a} [DecidableEq K] {t : Tune q}
  {M : Matrix V V F} (s : Setting b g t M)

open DG29.TraceControls

def Setting.allowed := s.lists (fun _ _ _ => True)

abbrev Setting.Accepted :=
  {Z : Poly K g.A.card // ∀ z ∈ b.rows g, Z.val.eval z ∈ s.allowed z}

noncomputable def Setting.encode (d : V → F) : s.Accepted :=
  ⟨⟨s.poly d,(s.poly_fits d).1⟩,(s.matches _ _ (s.poly_fits d).1).mpr
    ⟨d,fun _ => trivial,rfl⟩⟩

theorem Setting.bijective : Bijective s.encode := by
  constructor
  · intro d e h
    exact s.injective (congrArg (fun Z : s.Accepted => Z.val.val) h)
  · intro Z
    obtain ⟨d,_,eq⟩ := (s.matches _ _ Z.val.property).mp Z.property
    exact ⟨d,Subtype.ext (Subtype.ext eq.symm)⟩

noncomputable def Setting.readings : (V → F) ≃ s.Accepted :=
  Equiv.ofBijective s.encode s.bijective

theorem Setting.readings_site (Z : s.Accepted) (j : V) :
    Z.val.val.eval (a.x j) =
      siteSymbol g b t j (s.readings.symm Z j, (M *ᵥ s.readings.symm Z) j) := by
  have eq : s.poly (s.readings.symm Z) = Z.val.val :=
    congrArg (fun y : s.Accepted => y.val.val) (s.readings.apply_symm_apply Z)
  exact (congrArg (Polynomial.eval (a.x j)) eq.symm).trans (s.poly_site _ _)

#print axioms Setting.allowed
#print axioms Setting.encode
#print axioms Setting.bijective
#print axioms Setting.readings
#print axioms Setting.readings_site

end Andreev.Subfield
