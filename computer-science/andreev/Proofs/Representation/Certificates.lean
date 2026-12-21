import JohnsonField
import Modulus

namespace Andreev.Network

open DG285.Plane DG285.Membership DG285.Membership.FieldInput DG29.Presentation
open Polynomial

/-- Two exact correspondences for the same digit-indexed matrix. The gate
bound concerns the Boolean verifier after the operation tables are given. -/
def Certified {p : ℕ} [Fact p.Prime] (f : (ZMod p)[X]) (hm : f.Monic)
    (k : ℕ) (X : Type) : Prop :=
  ∃ hi : Irreducible f, letI : Fact (Irreducible f) := ⟨hi⟩;
    ∃ A : Fin (Q f) → Fin (Q f) → Bool,
      (verifier (zeroIndex f) k).gates ≤ 24 * (Q f + 1)^6 ∧
      Fintype.card (Slot (Fin (Q f)) k × Fin (Q f)) ≤ (Q f + 1)^3 ∧
      Nonempty (MatrixSolutions f hm A k ≃ X) ∧
      Nonempty ({b : Bits (Q f) k // validatedVerifier f A b = true} ≃ X)

theorem certify_table {p n k : ℕ} [Fact p.Prime] (f : (ZMod p)[X]) (hm : f.Monic)
    [hi : Fact (Irreducible f)] {P : (Fin n → Bool) → Prop}
    (w : ReadableTable (AdjoinRoot f) k P) (hk : k < Q f) :
    Certified f hm k {b // P b} := by
  let L := index f hm
  let A := fun x y => w.matrix (L x) (L y)
  let E : MatrixSolutions f hm A k ≃ {b // P b} :=
    (Equiv.subtypeEquiv (Equiv.refl _) (by
      intro g
      simp only [A, Equiv.refl_apply, Equiv.apply_symm_apply]
      constructor
      · intro hh x
        obtain ⟨i,rfl⟩ := L.surjective x
        exact hh i
      · exact fun hh i => hh (L i))).trans w.equiv
  have he (b : Bits (Q f) k) : validatedVerifier f A b = true ↔
      (verifier (zeroIndex f) k).eval ((operationTables f A).wire b) = true := by
    simp [validatedVerifier, (trialIrreducible_correct _ hm).mpr hi.out]
  exact ⟨hi.out,A,verifier_gate_bound_pow _ hk,certificate_bit_bound hk,⟨E⟩,
    ⟨(Equiv.subtypeEquivRight he).trans ((matrixCertificates f hm A k).symm.trans E)⟩⟩

#print axioms certify_table

end Andreev.Network
