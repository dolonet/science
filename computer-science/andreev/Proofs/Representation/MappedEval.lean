import AllValues
import BuildField
import ModulusTime

namespace Andreev.Bit

open Polynomial DG285.Membership.FieldInput

universe u

variable {I : Type u} {A : Type} [Fintype A] {x : I → List A}
  {p : I → ℕ} [∀ i, Fact (p i).Prime] {f : ∀ i, Polynomial (ZMod (p i))}
  {E : I → Type} [∀ i, Field (E i)] {l : ∀ i, Numbering (E i)}
  {d : I → ℕ}

theorem PolyCost.coeffArray (h : PolyCost x f) (base : WordTime x (fun i => marks (p i)))
    (count : WordTime x (fun i => marks (d i))) :
    MapTime x (fun i => Numbering.fin (d i)) (fun i => Numbering.ofEquiv (primeIndex (p i)))
      (fun i j => (f i).coeff j.val) := by
  refine MapTime.build _ count base ?_
  intro J B _ y s j env idx
  exact h J s (fun t => (j t).val) env idx

theorem PolyCost.mappedEval (h : PolyCost x f) (base : WordTime x (fun i => marks (p i)))
    (count : WordTime x (fun i => marks (d i))) (bound : ∀ i, (f i).natDegree < d i)
    (field : FieldTime x l) (φ : ∀ i, ZMod (p i) →+* E i)
    (embed : MapTime x (fun i => Numbering.ofEquiv (primeIndex (p i))) l (fun i a => φ i a))
    {a : ∀ i, E i} (arg : ValueTime x l a) :
    ValueTime x l (fun i => (f i).eval₂ (φ i) (a i)) := by
  refine (field.evalMappedFin count φ embed (h.coeffArray base count) arg).congr
    (fun _ => rfl) ?_
  intro i
  dsimp only
  rw [eval₂_eq_sum_range' _ (bound i),
    Fin.sum_univ_eq_sum_range (fun j => φ i ((f i).coeff j) * a i ^ j)]

theorem PolyCost.digitRep (j : ∀ i, Fin (p i ^ d i))
    (base : WordTime x (fun i => marks (p i))) (degree : WordTime x (fun i => marks (d i)))
    (order : WordTime x (fun i => marks (p i ^ d i))) (num : WordTime x (fun i => marks (j i).val)) :
    PolyCost x (fun i => representative (DG285.Membership.FieldInput.digits (p i) (d i) (j i))) := by
  intro J B _ y s n env idx
  exact WordTime.representativeCoeff (fun t => j (s t)) (env.trans (base.reindex s))
    (env.trans (degree.reindex s)) (env.trans (order.reindex s)) (env.trans (num.reindex s)) idx

theorem digitRep_bound {p d : ℕ} [Fact p.Prime] (j : Fin (p^d)) :
    (representative (DG285.Membership.FieldInput.digits p d j)).natDegree < d + 1 := by
  exact Nat.lt_succ_of_le (natDegree_sum_le_of_forall_le _ _
    (fun i _ => (natDegree_monomial_le _).trans i.isLt.le))

#print axioms PolyCost.coeffArray
#print axioms PolyCost.mappedEval
#print axioms PolyCost.digitRep
#print axioms digitRep_bound

end Andreev.Bit
