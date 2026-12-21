import PolyEqual
import PolyRing
import ResidueCertificate

namespace Andreev.Bit

open Polynomial DG285.Membership

universe u

variable {I : Type u} {A : Type} [Fintype A]
  {x : I → List A} {p d m : I → ℕ} [∀ t, Fact (p t).Prime]
  {f g : ∀ t, Polynomial (ZMod (p t))}

theorem PolyCost.rep (a : ∀ t, Fin (p t ^ d t))
    (base : WordTime x (fun t => marks (p t)))
    (degree : WordTime x (fun t => marks (d t)))
    (order : WordTime x (fun t => marks (p t ^ d t)))
    (num : WordTime x (fun t => marks (a t).val)) :
    PolyCost x (fun t => polyRep (d t) (a t)) := by
  intro J B _ y r j h idx
  exact WordTime.representativeCoeff (p := fun s => p (r s)) (d := fun s => d (r s)) (fun s => a (r s))
    (h.trans (base.reindex r)) (h.trans (degree.reindex r)) (h.trans (order.reindex r))
    (h.trans (num.reindex r)) idx

theorem PolyCost.divisionCheck
    (c : ∀ t, Fin (FieldInput.Q (f t))) (z : ∀ t, Fin (p t ^ m t))
    (hf : PolyCost x f) (hg : PolyCost x g) (limit : ∀ t, (g t).natDegree < m t)
    (base : WordTime x (fun t => marks (p t)))
    (degree : WordTime x (fun t => marks (f t).natDegree))
    (order : WordTime x (fun t => marks (FieldInput.Q (f t))))
    (bound : WordTime x (fun t => marks (m t)))
    (space : WordTime x (fun t => marks (p t ^ m t)))
    (rem : WordTime x (fun t => marks (c t).val))
    (quot : WordTime x (fun t => marks (z t).val)) :
    WordTime x (fun t => [decide
      (g t = f t * polyRep (m t) (z t) + polyRep (f t).natDegree (c t))]) := by
  letI : ∀ t, NeZero (p t) := fun t => ⟨(Fact.out : (p t).Prime).ne_zero⟩
  have r := PolyCost.rep c base degree order rem
  have s := PolyCost.rep z base bound space quot
  have rhs := (hf.mul s base).add r base
  refine hg.equal rhs ((degree.add bound).add (WordTime.fixed x (marks 1))) ?_ ?_
  · intro t
    have := limit t
    omega
  · intro t
    refine Nat.lt_succ_of_le (natDegree_add_le _ _ |>.trans (max_le ?_ ?_))
    · exact (natDegree_mul_le.trans (Nat.add_le_add (le_refl _) (polyRep_degree _ _)))
    · exact (polyRep_degree _ _).trans (Nat.le_add_right _ _)

#print axioms PolyCost.rep
#print axioms PolyCost.divisionCheck

end Andreev.Bit
