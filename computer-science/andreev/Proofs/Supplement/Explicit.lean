import Modulus
import LiteralCells
import NearInterpolation

/-! Composition in the actual prime-field polynomial presentation.
The finite search is specified mathematically. No Turing-machine time
bound follows from the size bound on the resulting matrix. -/
namespace DG29.Presentation
open Polynomial DG285 DG285.Grid DG285.Plane DG285.Membership DG285.Membership.FieldInput
open scoped Classical
noncomputable section

variable {p : ℕ} [hp : Fact p.Prime] {I W : Type} {n s : ℕ}
    (c : Circuit n s) (e : (I ⊕ W) ≃ Fin n)

def Presented (f : (ZMod p)[X]) (hm : f.Monic) (k : ℕ) : Prop :=
  ∃ hi : Irreducible f, letI : Fact (Irreducible f) := ⟨hi⟩;
    ∃ S : Fin (Q f) → Fin (Q f) → Specialize.Cell I,
      (∀ i b, ∃! z : Fin (Q f) × Fin (Q f), S z.1 z.2 = Specialize.Cell.literal i b) ∧
      (verifier (zeroIndex f) k).gates ≤ 24 * (Q f+1)^6 ∧
      Fintype.card (Slot (Fin (Q f)) k × Fin (Q f)) ≤ (Q f+1)^3 ∧
      ∀ u : I → Bool,
        let A := fun x y => Specialize.Cell.bit u (S x y)
        Nonempty (MatrixSolutions f hm A k ≃ Specialize.Yes c e u) ∧
        Nonempty ({b : Bits (Q f) k // validatedVerifier f A b = true} ≃ Specialize.Yes c e u)

theorem present (f : (ZMod p)[X]) (hm : f.Monic) [hi : Fact (Irreducible f)]
    {k : ℕ} (hk : k < Q f) (h : letI := residueFintype f hm; Exact (AdjoinRoot f) c k) : Presented c e f hm k := by
  obtain ⟨_,r,_⟩ := h
  let L := index f hm
  let S := fun x y => Specialize.build c e r (L x) (L y)
  have once (i : I) (b : Bool) :
      ∃! z : Fin (Q f) × Fin (Q f), S z.1 z.2 = Specialize.Cell.literal i b := by
    obtain ⟨z,hz,hu⟩ := Literal.single c e r i b
    let E := Equiv.prodCongr L L
    obtain ⟨z,rfl⟩ := E.surjective z
    exact ⟨z,hz,fun a ha => E.injective (hu (E a) ha)⟩
  refine ⟨hi.out,S,once,verifier_gate_bound_pow _ hk,certificate_bit_bound hk,?_⟩
  intro u
  let A := fun x y => Specialize.Cell.bit u (S x y)
  let E : MatrixSolutions f hm A k ≃ Specialize.Yes c e u :=
    (Specialize.numbered c e r L u).trans (Specialize.solutionEquiv c e r u)
  have he (b : Bits (Q f) k) : validatedVerifier f A b = true ↔
      (verifier (zeroIndex f) k).eval ((operationTables f A).wire b) = true := by
    simp [validatedVerifier,(trialIrreducible_correct _ hm).mpr hi.out]
  exact ⟨⟨E⟩,⟨(Equiv.subtypeEquivRight he).trans ((matrixCertificates f hm A k).symm.trans E)⟩⟩

variable (p : ℕ) [hp' : Fact p.Prime]

theorem strict_table :
    ∃ d : ℕ, d ≠ 0 ∧ p^d ≤ p^4 * 1048576 * ((p+1)*s+1)^6 ∧
      Presented c e (modulus p d) (monic p d) (johnson (p^d)) := by
  obtain ⟨m,b,hm,_,large,hu,margin,hq⟩ :=
    fixed_size hp'.out (size_ge_two c) (le_refl ((p+1)*s))
  let d := m * 4
  have hd : d ≠ 0 := Nat.mul_ne_zero hm (by decide)
  let f := modulus p d
  have hf : f.Monic := monic p d
  letI : Fact (Irreducible f) := ⟨irreducible p d hd⟩
  let K := AdjoinRoot f
  letI : Fintype K := residueFintype f hf
  letI : CharP K p := charP_of_injective_algebraMap' (ZMod p) K p
  have hcard : Fintype.card K = p^d := (card_residue f hf).trans
    (congrArg (fun i => p^i) (degree p d))
  have hd4 : p^d = (p^m)^4 := pow_mul p m 4
  refine ⟨d,hd,hd4.le.trans (hq.trans (cost_poly _ _)),?_⟩
  have par := gridParams p m (hcard.trans hd4) hm hu large margin
  have hk : johnson (p^d) < Q f := by
    have hg : 2 ≤ p^d := hcard ▸ (Fintype.one_lt_card (α := K))
    rw [Q,show f.natDegree = d from degree p d]
    exact NW.cutoff_lt hg
  apply present c e f hf hk
  have he := exact_at_room par.tower c par.room
  rw [hcard] at he
  exact he

#print axioms present
#print axioms strict_table

theorem ranged_table (k : ℕ → ℕ) {N r : ℕ} (hr : 2 ≤ r)
    (margin : Wide.Margin p k N r) (hk : ∀ q ≥ 2, k q < q) :
    ∃ d : ℕ, d ≠ 0 ∧ p^d ≤ (p*(N+8*s+3))^(2*r) ∧
      Presented c e (modulus p d) (monic p d) (k (p^d)) := by
  obtain ⟨m,hm,hl,hu⟩ := Wide.choose_base p N s
  let d := m * (2*r)
  have hd : d ≠ 0 := Nat.mul_ne_zero hm (by omega)
  let f := modulus p d
  have hf : f.Monic := monic p d
  letI : Fact (Irreducible f) := ⟨irreducible p d hd⟩
  let K := AdjoinRoot f
  letI : Fintype K := residueFintype f hf
  letI : CharP K p := charP_of_injective_algebraMap' (ZMod p) K p
  have hcard : Fintype.card K = p^d := (card_residue f hf).trans
    (congrArg (fun i => p^i) (degree p d))
  refine ⟨d,hd,(pow_mul p m (2*r)).le.trans (Nat.pow_le_pow_left hu _),?_⟩
  have hlk : k (p^d) < Q f := by
    rw [Q,show f.natDegree = d from degree p d]
    exact hk _ (hcard ▸ (Fintype.one_lt_card (α := K)))
  apply present c e f hf hlk
  have he := generalLinesExact p m r hm hr hcard c
    (Wide.size_room p k N r hm hr hl hcard margin)
  rw [hcard] at he
  exact he

theorem near_table :
    ∃ d : ℕ, d ≠ 0 ∧ p^d ≤ (p*(0+8*s+3))^6 ∧
      Presented c e (modulus p d) (monic p d) (Wide.near (p^d)) :=
  ranged_table c e p Wide.near (by decide : 2 ≤ 3) (Wide.near_margin p)
    (fun _ h => Wide.near_lt h)

#print axioms ranged_table
#print axioms near_table
end
end DG29.Presentation
