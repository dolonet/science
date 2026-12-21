import MembershipField
import FieldTower

/-! A bounded search for a field presentation, independent of the verifier. -/
namespace DG29.Presentation
open Polynomial DG285.Membership.FieldInput
noncomputable section

variable (p : ℕ) [hp : Fact p.Prime] (d : ℕ)

theorem exists_modulus (hd : d ≠ 0) :
    ∃ f : (ZMod p)[X], f.Monic ∧ Irreducible f ∧ f.natDegree = d := by
  let b := Field.powerBasisOfFiniteOfSeparable (ZMod p) (GaloisField p d)
  exact ⟨minpoly (ZMod p) b.gen, minpoly.monic b.isIntegral_gen,
    minpoly.irreducible b.isIntegral_gen,
    b.natDegree_minpoly.trans (b.finrank.symm.trans (GaloisField.finrank p hd))⟩

def candidate (i : Fin (p^d)) := monicFromDigits (digits p d i)

theorem some_candidate (hd : d ≠ 0) :
    ∃ i : Fin (p^d), trialIrreducible (candidate p d i) = true := by
  obtain ⟨f,hm,hi,hdeg⟩ := exists_modulus p d hd
  subst d
  obtain ⟨a,rfl'⟩ := monicFromDigits_surjective f hm
  refine ⟨(digits p f.natDegree).symm a,?_⟩
  rw [candidate,Equiv.apply_symm_apply,rfl']
  exact (trialIrreducible_correct _ hm).mpr hi

def firstIndex : Fin (p^d) :=
  ((List.finRange (p^d)).find? (fun i => trialIrreducible (candidate p d i))).getD
    ⟨0,pow_pos hp.out.pos d⟩

def modulus := candidate p d (firstIndex p d)

theorem monic : (modulus p d).Monic := monicFromDigits_monic _
theorem degree : (modulus p d).natDegree = d := monicFromDigits_degree _
theorem irreducible (hd : d ≠ 0) : Irreducible (modulus p d) := by
  apply (trialIrreducible_correct _ (monic p d)).mp
  unfold modulus firstIndex
  cases h : (List.finRange (p^d)).find? (fun i => trialIrreducible (candidate p d i)) with
  | none =>
    obtain ⟨i,hi⟩ := some_candidate p d hd
    exact (List.find?_eq_none.mp h i (List.mem_finRange i) hi).elim
  | some i => have hh := List.find?_some h; exact hh

#print axioms exists_modulus
#print axioms irreducible
end
end DG29.Presentation
