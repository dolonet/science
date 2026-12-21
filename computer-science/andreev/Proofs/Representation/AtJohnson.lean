import Cutoff
import Tower
import Programs

/-! A direct circuit-to-NW theorem at the strict integer cutoff.
The caller supplies the finite fields and an embedding, but no orbit data,
internal representation, decoding, interpolation or truth assignment. -/

namespace DG285.Plane
open Grid Andreev.Projection
open scoped BigOperators Classical
noncomputable section

/-- All input assumptions for the fourth-power specialization.
No computation-time or construction algorithm is encoded in this structure. -/
structure Parameters (F K : Type) [Field F] [Fintype F] [Field K] [Fintype K] (s : ℕ) where
  emb : F →+* K
  p : ℕ
  m : ℕ
  prime : p.Prime
  characteristic : (p : K) = 0
  base : Fintype.card F = p ^ m
  extension : Fintype.card K = Fintype.card F ^ 4
  b : ℕ
  upper : Fintype.card F ≤ 2 ^ b
  large : 8*(s-1) < Fintype.card F
  margin : 16*b*(s-1)^2 < Fintype.card F ^ 2

variable {F K : Type} [Field F] [Fintype F] [Field K] [Fintype K]
    {s n : ℕ} (a : Parameters F K s) (c : Circuit n s)

def Parameters.tower (v : Parameters F K s) : Tower F K :=
  buildTower v.emb v.extension (by
    rw [v.base]
    exact frobenius_add v.prime v.characteristic)

theorem Parameters.room (v : Parameters F K s) : Room F K s (johnson (Fintype.card K)) := by
  apply room_at_cutoff v.extension v.large
  rw [v.extension]
  exact degree_fits Fintype.card_pos v.upper v.margin

def fromCircuit : Result K c (johnson (Fintype.card K)) :=
  reduction a.tower c a.room

abbrev Deg (K : Type) [Field K] [Fintype K] :=
  BoundedPolynomial K (johnson (Fintype.card K))

attribute [local instance] boundedPolynomialFintype

/-- All four guarantees refer to the SAME table. -/
theorem at_johnson (a : Parameters F K s) (c : Circuit n s) :
    let k := johnson (Fintype.card K)
    let T := (fromCircuit a c).rep
    (strictCap (Fintype.card K) k ∧ ∀ d, strictCap (Fintype.card K) d → d ≤ k) ∧
    Symbols T ∧
    ((∃ p : Deg K, ∀ x, T.marked x (p.val.eval x)) ↔ ∃ x, accepted c x) ∧
    Fintype.card {p : Deg K // ∀ x, T.marked x (p.val.eval x)} =
      Fintype.card {x // accepted c x} ∧
    ∀ (R S : Type) [CommSemiring R] [CommSemiring S] (φ : R →+* S),
      MvPolynomial.eval₂Hom (MvPolynomial.C.comp φ)
        (fun cell => T.cellWeight (fun i b => MvPolynomial.X (i,b)) cell.1 cell.2)
        (nisanWigderson K R k) =
        ∑ x : {x // accepted c x}, ∏ i,
          (MvPolynomial.X (i,x.val i) : MvPolynomial (Fin n × Bool) S) := by
  refine ⟨maximal Fintype.one_lt_card, (fromCircuit a c).singleton,
    existence_iff c a.tower a.room, solution_count c a.tower a.room, ?_⟩
  intro R S _ _ φ
  exact projection c a.tower a.room φ

/-- A circuit whose inputs have been partitioned into program bits and data bits.
This does not assert that the circuit is universal. -/
theorem all_programs (a : Parameters F K s) (c : Circuit n s)
    {Switch Data : Type} [Fintype Switch] [Fintype Data]
    (e : (Switch ⊕ Data) ≃ Fin n)
    {R S : Type} [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) (P : Switch → Bool → S) (Y : Data → Bool → S) :
    MvPolynomial.eval₂Hom φ
      (fun cell => (fromCircuit a c).rep.cellWeight
        (Sum.elim P Y ∘ e.symm) cell.1 cell.2)
      (nisanWigderson K R (johnson (Fintype.card K))) =
      ∑ u : Switch → Bool, (∏ j, P j (u j)) *
        ∑ x : {x : Data → Bool // accepted c (Sum.elim u x ∘ e.symm)},
          ∏ i, Y i (x.val i) :=
  joint_projection a.tower c a.room e φ P Y

#print axioms fromCircuit
#print axioms at_johnson
#print axioms all_programs
end
end DG285.Plane
