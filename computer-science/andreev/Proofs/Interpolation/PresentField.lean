import ExplicitOrder
import Mathlib.FieldTheory.Finite.GaloisField

namespace Andreev.Network

open DG285.Membership.FieldInput DG29.Presentation

/-- Present a finite field using the modulus selected for its prime-power order. -/
theorem present_field (K : Type) [Field K] [Fintype K] :
    ∃ (p : ℕ) (_ : Fact p.Prime) (f : Polynomial (ZMod p)) (_ : Fact (Irreducible f)),
       f.Monic ∧ Q f = Fintype.card K ∧ Nonempty (AdjoinRoot f ≃+* K) := by
  obtain ⟨p, d, hp, hK⟩ := FiniteField.card' K
  letI : Fact p.Prime := ⟨hp⟩
  let f := modulus p d
  have hf : f.Monic := monic p d
  letI : Fact (Irreducible f) := ⟨irreducible p d (PNat.ne_zero d)⟩
  letI : Fintype (AdjoinRoot f) := residueFintype f hf
  have hq : Q f = Fintype.card K :=
    (congrArg (fun i => p ^ i) (degree p d)).trans hK.symm
  have hc : Fintype.card (AdjoinRoot f) = Fintype.card K := (card_residue f hf).trans hq
  exact ⟨p, inferInstance, f, inferInstance, hf, hq, ⟨FiniteField.ringEquivOfCardEq hc⟩⟩

#print axioms Andreev.Network.present_field

end Andreev.Network
