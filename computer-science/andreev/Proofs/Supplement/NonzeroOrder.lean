import NonzeroInterval
import ZeroCertificate
import Modulus

namespace Andreev.Network

open DG285.Plane DG285.Membership DG285.Membership.FieldInput DG29.Presentation
open Polynomial

def NonzeroCertified {p : ℕ} [Fact p.Prime] (f : (ZMod p)[X]) (hm : f.Monic)
    (k : ℕ) (X : Type) : Prop :=
  ∃ hi : Irreducible f, letI : Fact (Irreducible f) := ⟨hi⟩;
    ∃ A : Fin (Q f) → Fin (Q f) → Bool, (∀ x, A x (zeroIndex f) = true) ∧
      Nonempty ({g : MatrixSolutions f hm A k // g.val.val ≠ 0} ≃ X) ∧
      Nonempty ({b : Bits (Q f) k // validatedVerifier f A b = true ∧
        b ≠ polynomialBits (index f hm) (k := k) ⟨0, by simp⟩} ≃ X)

/-- Digit-indexed nonzero version at every admissible prime power. -/
theorem nonzero_order {s n m k : ℕ} (c : RawCircuit n m) (hm : m ≤ s)
    (p d : ℕ) [Fact p.Prime] (hd : 0 < d)
    (h : (2 : ℝ)^128 * ((4 * (s + 1) : ℕ) : ℝ)^2 *
      (Real.logb 2 (4 * (s + 1) : ℕ))^3 ≤ ((p^d : ℕ) : ℝ))
    (hl : johnson (p^d) ≤ k) (hu : k ≤ p^d / 3) :
    NonzeroCertified (modulus p d) (monic p d) k {b // c.accepted b} := by
  classical
  let f := modulus p d
  have hf : f.Monic := monic p d
  letI : Fact (Irreducible f) := ⟨irreducible p d hd.ne'⟩
  let K := AdjoinRoot f
  letI : Fintype K := residueFintype f hf
  have hc : Fintype.card K = p^d :=
    (card_residue f hf).trans (congrArg (fun i => p^i) (degree p d))
  obtain ⟨S,hz,⟨e⟩⟩ := nonzero_interval c hm K (by rwa [hc]) (k := k)
    (by rwa [hc]) (by rwa [hc])
  let L := index f hf
  let A := fun x y => decide (L y ∈ S (L x))
  let a : MatrixSolutions f hf A k ≃ DG29.Shift.Fitting S k :=
    Equiv.subtypeEquiv (Equiv.refl _) (by
      intro g
      simp only [A, Equiv.refl_apply, Equiv.apply_symm_apply, decide_eq_true_eq]
      constructor
      · intro hh x
        obtain ⟨i,rfl⟩ := L.surjective x
        exact hh i
      · exact fun hh i => hh (L i))
  let E : {g : MatrixSolutions f hf A k // g.val.val ≠ 0} ≃ {b // c.accepted b} :=
    (Equiv.subtypeEquiv a (fun _ => Iff.rfl)).trans e
  obtain ⟨r⟩ := zero_certificate (k := k) f hf A
  refine ⟨Fact.out,A,?_,⟨E⟩,⟨r.symm.trans E⟩⟩
  intro x
  simp [A,L,zeroIndex_correct f hf,hz]

#print axioms nonzero_order

end Andreev.Network
