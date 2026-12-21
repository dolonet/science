import Andreev.Projection

/-! The directed Hamiltonian cycle polynomial as a projection by arc bits. -/

open Function
open scoped BigOperators
open Andreev.Projection (Representation BoundedPolynomial nisanWigderson
  boundedPolynomialFintype)

namespace DG285.HCProjection

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

abbrev Arc (V : Type*) := V × V

/-- Starting at a given vertex, the orbit lists all vertices exactly once
before returning to the start. -/
def CyclicOrder (σ : Equiv.Perm V) (root : V) : Prop :=
  (∃ order : Fin (Fintype.card V) ≃ V, ∀ i, order i = (σ : V → V)^[i.val] root) ∧
  (σ : V → V)^[Fintype.card V] root = root

/-- The iterate test used by the verifier. -/
def FirstReturn (σ : Equiv.Perm V) (root : V) : Prop :=
  (σ : V → V)^[Fintype.card V] root = root ∧
  ∀ t, 0 < t → t < Fintype.card V → (σ : V → V)^[t] root ≠ root

theorem cyclicOrder_iff_firstReturn (σ : Equiv.Perm V) (root : V) :
    CyclicOrder σ root ↔ FirstReturn σ root := by
  constructor
  · rintro ⟨⟨order, horbit⟩, hreturn⟩
    refine ⟨hreturn, ?_⟩
    intro t ht hn hval
    let zero : Fin (Fintype.card V) := ⟨0, by omega⟩
    let pos : Fin (Fintype.card V) := ⟨t, hn⟩
    have hvisit : order pos = order zero := by
      rw [horbit, horbit]
      exact hval
    have hidx : t = 0 := congrArg Fin.val (order.injective hvisit)
    omega
  · rintro ⟨hreturn, hfirst⟩
    let visit (i : Fin (Fintype.card V)) := (σ : V → V)^[i.val] root
    have strictly (i j : Fin (Fintype.card V)) (hij : i.val < j.val) :
        visit i ≠ visit j := by
      intro heq
      have hsum : i.val + (j.val - i.val) = j.val := by omega
      change (σ : V → V)^[i.val] root = (σ : V → V)^[j.val] root at heq
      rw [← hsum, iterate_add_apply] at heq
      have hpos : 0 < j.val - i.val := by omega
      exact hfirst (j.val - i.val) hpos (by omega) ((σ.injective.iterate i.val heq).symm)
    have hinj : Injective visit := by
      intro i j heq
      apply Fin.ext
      rcases lt_trichotomy i.val j.val with h | h | h
      · exact (strictly i j h heq).elim
      · exact h
      · exact (strictly j i h heq.symm).elim
    have hbij : Bijective visit :=
      (Fintype.bijective_iff_injective_and_card visit).mpr ⟨hinj, Fintype.card_fin _⟩
    exact ⟨⟨Equiv.ofBijective visit hbij, fun _ => rfl⟩, hreturn⟩

/-- This predicate treats a directed cycle as an arc set, with a distinguished
starting vertex only for choosing the cyclic order. -/
def Hamiltonian (root : V) (C : Finset (Arc V)) : Prop :=
  ∃ σ : Equiv.Perm V, CyclicOrder σ root ∧
    ∀ v w, (v, w) ∈ C ↔ σ v = w

/-- A directed graph encodes a permutation precisely when it has one
outgoing arc and one incoming arc at every vertex. -/
theorem permutation_iff_degree_one (C : Finset (Arc V)) :
    (∃ σ : Equiv.Perm V, ∀ v w, (v, w) ∈ C ↔ σ v = w) ↔
      (∀ v, ∃! w, (v, w) ∈ C) ∧ (∀ w, ∃! v, (v, w) ∈ C) := by
  constructor
  · rintro ⟨σ, harcs⟩
    constructor
    · intro v
      exact ⟨σ v, (harcs v _).mpr rfl, fun w hw => ((harcs v w).mp hw).symm⟩
    · intro w
      exact ⟨σ.symm w, (harcs _ w).mpr (σ.apply_symm_apply w), fun v hv =>
        σ.injective (((harcs v w).mp hv).trans (σ.apply_symm_apply w).symm)⟩
  · rintro ⟨outgoing, incoming⟩
    let next (v : V) : V := Classical.choose (outgoing v)
    have hnext (v w : V) : (v, w) ∈ C ↔ next v = w := by
      have h := Classical.choose_spec (outgoing v)
      exact ⟨fun hw => (h.2 w hw).symm, fun hval => hval ▸ h.1⟩
    have hinj : Injective next := by
      intro v u heq
      obtain ⟨z, _, huniq⟩ := incoming (next v)
      exact (huniq v ((hnext v _).mpr rfl)).trans (huniq u ((hnext u _).mpr heq.symm)).symm
    have hsurj : Surjective next := by
      intro w
      obtain ⟨v, h, _⟩ := incoming w
      exact ⟨v, (hnext v w).mp h⟩
    exact ⟨Equiv.ofBijective next ⟨hinj, hsurj⟩, hnext⟩

theorem hamiltonian_iff_firstReturn (root : V) (C : Finset (Arc V)) :
    Hamiltonian root C ↔ ∃ σ : Equiv.Perm V, FirstReturn σ root ∧
      ∀ v w, (v, w) ∈ C ↔ σ v = w := by
  simp only [Hamiltonian, cyclicOrder_iff_firstReturn]

def incidence (C : Finset (Arc V)) (e : Arc V) : Bool := decide (e ∈ C)

def fromIncidence (bits : Arc V → Bool) : Finset (Arc V) :=
  Finset.univ.filter (fun e => bits e = true)

/-- An arc set has exactly one full Boolean incidence vector. -/
def incidenceEquiv : Finset (Arc V) ≃ (Arc V → Bool) where
  toFun := incidence
  invFun := fromIncidence
  left_inv C := by
    ext e
    simp [incidence, fromIncidence]
  right_inv bits := by
    funext e
    cases h : bits e <;> simp [incidence, fromIncidence, h]

def hamiltonianPolynomial (root : V) (R : Type*) [CommSemiring R] :
    MvPolynomial (Arc V) R := by
  classical
  exact ∑ C : {C : Finset (Arc V) // Hamiltonian root C},
    ∏ e ∈ C.val, MvPolynomial.X e

/-- Zero bits contribute one and one bits contribute their arc variable. -/
def arcWeight (R : Type*) [CommSemiring R] (e : Arc V) (b : Bool) :
    MvPolynomial (Arc V) R :=
  if b then MvPolynomial.X e else 1

private theorem product_arcWeight (R : Type*) [CommSemiring R] (bits : Arc V → Bool) :
    ∏ e, arcWeight R e (bits e) = ∏ e ∈ fromIncidence bits, MvPolynomial.X e := by
  rw [fromIncidence, Finset.prod_filter]
  rfl

/-- Equation (2), specialized to the directed-cycle acceptance predicate and
projected to one variable per arc. Coefficients may lie in any commutative
semiring independent of the indexing field. -/
theorem nisanWigderson_projection_hamiltonian {K R : Type*} [Field K] [Fintype K]
    [CommSemiring R] {k : ℕ} (root : V)
    (rep : Representation K K (BoundedPolynomial K k) (Arc V) Bool)
    (hasEval : ∀ p a, rep.value p a = p.val.eval a)
    (acceptance : ∀ bits, rep.accepts bits ↔ Hamiltonian root (fromIncidence bits)) :
    MvPolynomial.eval₂Hom MvPolynomial.C
      (fun cell => rep.cellWeight (arcWeight R) cell.1 cell.2)
      (nisanWigderson K R k) = hamiltonianPolynomial root R := by
  classical
  letI : Fintype (BoundedPolynomial K k) := boundedPolynomialFintype k
  calc
    _ = rep.toTable.graphSum (rep.cellWeight (arcWeight R)) := by
      simp only [nisanWigderson, map_sum, map_prod, MvPolynomial.coe_eval₂Hom,
        MvPolynomial.eval₂_X, Andreev.Projection.Table.graphSum,
        Andreev.Projection.Table.wordWeight, hasEval]
    _ = ∑ bits : {bits // rep.accepts bits}, ∏ e, arcWeight R e (bits.val e) :=
      rep.projection_identity (arcWeight R)
    _ = hamiltonianPolynomial root R := by
      let e : {bits // rep.accepts bits} ≃ {C : Finset (Arc V) // Hamiltonian root C} :=
        Equiv.subtypeEquiv incidenceEquiv.symm acceptance
      unfold hamiltonianPolynomial
      exact Fintype.sum_equiv e _ _ (fun bits => product_arcWeight R bits.val)

#print axioms cyclicOrder_iff_firstReturn
#print axioms permutation_iff_degree_one
#print axioms hamiltonian_iff_firstReturn
#print axioms incidenceEquiv
#print axioms nisanWigderson_projection_hamiltonian

end
end DG285.HCProjection
