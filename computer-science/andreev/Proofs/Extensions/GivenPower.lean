import PresentField

namespace Andreev.Network

open DG285.Membership.FieldInput DG29.Presentation

/-- Present a finite field using the modulus for the prescribed prime power. -/
theorem given_power (K : Type) [Field K] [Fintype K] (p h : ℕ) [Fact p.Prime]
    (hh : 0 < h) (card : Fintype.card K = p ^ h) :
    ∃ (f : Polynomial (ZMod p)) (_ : Fact (Irreducible f)),
       f.Monic ∧ f.natDegree = h ∧ Q f = Fintype.card K ∧
         Nonempty (AdjoinRoot f ≃+* K) := by
  let d : ℕ+ := ⟨h, hh⟩
  let f := modulus p d
  have hf : f.Monic := monic p d
  letI : Fact (Irreducible f) := ⟨irreducible p d (PNat.ne_zero d)⟩
  letI : Fintype (AdjoinRoot f) := residueFintype f hf
  have hd : f.natDegree = h := degree p d
  have hq : Q f = Fintype.card K := (congrArg (fun i => p ^ i) hd).trans card.symm
  have hc : Fintype.card (AdjoinRoot f) = Fintype.card K := (card_residue f hf).trans hq
  exact ⟨f, inferInstance, hf, hd, hq, ⟨FiniteField.ringEquivOfCardEq hc⟩⟩

#print axioms Andreev.Network.given_power

end Andreev.Network
