import PolyCost
import MembershipField

/-! Digit representations and certificates for residues modulo monic polynomials. -/

open Polynomial
open scoped BigOperators

namespace Andreev.Bit

open DG285.Membership

variable {p : ℕ} [Fact p.Prime]

noncomputable def polyRep (d : ℕ) (a : Fin (p ^ d)) : Polynomial (ZMod p) :=
  FieldInput.representative (FieldInput.digits p d a)

private theorem polyRep_degree_lt (d : ℕ) (a : Fin (p ^ d)) :
    (polyRep d a).degree < (d : WithBot ℕ) := by
  simpa only [polyRep, FieldInput.representative, C_mul_X_pow_eq_monomial] using
    degree_sum_fin_lt (FieldInput.digits p d a)

theorem polyRep_degree (d : ℕ) (a : Fin (p ^ d)) : (polyRep d a).natDegree ≤ d :=
  natDegree_le_of_degree_le (polyRep_degree_lt d a).le

theorem polyRep_coeff (d : ℕ) (a : Fin (p ^ d)) (i : Fin d) :
    (polyRep d a).coeff i.val = FieldInput.digits p d a i := by
  simp only [polyRep, FieldInput.representative, finset_sum_coeff, coeff_monomial,
    Fin.val_eq_val]
  simpa only [Finset.mem_univ, if_true] using
    Finset.sum_ite_eq' Finset.univ i (FieldInput.digits p d a)

private theorem polyRep_coefficients (d : ℕ) (g : Polynomial (ZMod p))
    (hg : g.degree < (d : WithBot ℕ)) :
    polyRep d ((FieldInput.digits p d).symm (fun i => g.coeff i.val)) = g := by
  rw [polyRep, Equiv.apply_symm_apply, FieldInput.representative]
  exact (sum_fin (fun i a => monomial i a) monomial_zero_right hg).trans g.sum_monomial_eq

/-- A residue can be verified by a bounded quotient and a polynomial identity. -/
theorem residue_iff (f : Polynomial (ZMod p)) (hm : f.Monic) (g : Polynomial (ZMod p))
    (u : ℕ) (hu : g.natDegree < u) (c : Fin (FieldInput.Q f)) :
    FieldInput.residueIndex f g = c ↔
      ∃ z : Fin (p ^ u), g = f * polyRep u z + polyRep f.natDegree c := by
  have hr : (g %ₘ f).degree < (f.natDegree : WithBot ℕ) := by
    rw [← degree_eq_natDegree hm.ne_zero]
    exact degree_modByMonic_lt g hm
  constructor
  · intro hc
    let q := g /ₘ f
    have hq : q.natDegree < u := by
      change (g /ₘ f).natDegree < u
      rw [natDegree_divByMonic g hm]
      exact lt_of_le_of_lt (Nat.sub_le _ _) hu
    have hqd : q.degree < (u : WithBot ℕ) :=
      (degree_le_natDegree : q.degree ≤ ↑q.natDegree).trans_lt (WithBot.coe_lt_coe.mpr hq)
    let z := (FieldInput.digits p u).symm (fun i => q.coeff i.val)
    refine ⟨z, ?_⟩
    rw [polyRep_coefficients u q hqd, ← hc, FieldInput.residueIndex,
      polyRep_coefficients f.natDegree (g %ₘ f) hr, add_comm]
    exact (modByMonic_add_div g hm).symm
  · rintro ⟨z, hz⟩
    have hrd : (polyRep f.natDegree c).degree < f.degree := by
      rw [degree_eq_natDegree hm.ne_zero]
      exact polyRep_degree_lt _ _
    have hmod : g %ₘ f = polyRep f.natDegree c :=
      (div_modByMonic_unique (polyRep u z) (polyRep f.natDegree c) hm
        ⟨by rw [add_comm, ← hz], hrd⟩).2
    apply (FieldInput.digits p f.natDegree).injective
    rw [FieldInput.residueIndex, Equiv.apply_symm_apply, hmod]
    funext i
    exact polyRep_coeff f.natDegree c i

#print axioms polyRep
#print axioms polyRep_degree
#print axioms polyRep_coeff
#print axioms residue_iff

end Andreev.Bit
