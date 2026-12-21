import Mathlib.RingTheory.AdjoinRoot
import MembershipVerifier

/-! The explicit matrix verifier over a prime-field polynomial presentation. -/

open Polynomial
open scoped BigOperators
open Andreev.Projection (BoundedPolynomial boundedPolynomialFintype)

namespace DG285.Membership.FieldInput

variable {p : ℕ} [Fact p.Prime]

private instance : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩

private def digit : ZMod p ≃ Fin p where
  toFun x := ⟨x.val, x.val_lt⟩
  invFun x := x.val
  left_inv := ZMod.natCast_zmod_val
  right_inv x := Fin.ext (by
    change (x.val : ZMod p).val = x.val
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt x.isLt])

/-- Index the elements by their base-`p` coefficient digits, using the
constant coefficient as the least significant digit. -/
def digits (p d : ℕ) [Fact p.Prime] : Fin (p ^ d) ≃ (Fin d → ZMod p) :=
  (finCongr (by simp : (∏ _ : Fin d, p) = p ^ d)).symm.trans <|
    finPiFinEquiv.symm.trans (Equiv.piCongrRight (fun _ => digit.symm))

noncomputable def representative {d : ℕ} (a : Fin d → ZMod p) : (ZMod p)[X] :=
  ∑ i : Fin d, monomial i.val (a i)

private theorem representative_degree {d : ℕ} (a : Fin d → ZMod p) :
    (representative a).degree < (d : WithBot ℕ) := by
  simpa only [representative, C_mul_X_pow_eq_monomial] using degree_sum_fin_lt a

private theorem representative_coeff {d : ℕ} (a : Fin d → ZMod p) (i : Fin d) :
    (representative a).coeff i.val = a i := by
  simp only [representative, finset_sum_coeff, coeff_monomial, Fin.val_eq_val]
  simpa only [Finset.mem_univ, if_true] using Finset.sum_ite_eq' Finset.univ i a

/-- The lower coefficients specify a monic polynomial, with the highest
coefficient implicit. -/
noncomputable def monicFromDigits {d : ℕ} (a : Fin d → ZMod p) : (ZMod p)[X] :=
  X ^ d + representative a

theorem monicFromDigits_monic {d : ℕ} (a : Fin d → ZMod p) : (monicFromDigits a).Monic :=
  (monic_X_pow d).add_of_left ((representative_degree a).trans_eq (degree_X_pow d).symm)

theorem monicFromDigits_degree {d : ℕ} (a : Fin d → ZMod p) :
    (monicFromDigits a).natDegree = d := by
  have hd : (monicFromDigits a).degree = (d : WithBot ℕ) := by
    have hlt : (representative a).degree < (X ^ d : (ZMod p)[X]).degree :=
      (representative_degree a).trans_eq (degree_X_pow d).symm
    rw [monicFromDigits, degree_add_eq_left_of_degree_lt hlt, degree_X_pow]
  exact WithBot.coe_injective ((degree_eq_natDegree (monicFromDigits_monic a).ne_zero).symm.trans hd)

theorem monicFromDigits_surjective (g : (ZMod p)[X]) (hg : g.Monic) :
    ∃ a : Fin g.natDegree → ZMod p, monicFromDigits a = g := by
  let h : (ZMod p)[X] := g - X ^ g.natDegree
  have hlt : h.degree < g.degree := by
    apply degree_sub_lt _ hg.ne_zero
    · rw [hg.leadingCoeff, (monic_X_pow g.natDegree).leadingCoeff]
    · rw [degree_X_pow, degree_eq_natDegree hg.ne_zero]
  let a (i : Fin g.natDegree) := h.coeff i.val
  have hrepr : representative a = h := by
    by_cases hz : h = 0
    · simp [representative, a, hz]
    · have hnat : h.natDegree < g.natDegree :=
        (natDegree_lt_iff_degree_lt hz).mpr (hlt.trans_eq (degree_eq_natDegree hg.ne_zero))
      simpa only [representative, a, ← Fin.sum_univ_eq_sum_range] using
        (h.as_sum_range' g.natDegree hnat).symm
  exact ⟨a, by rw [monicFromDigits, hrepr]; dsimp [h]; abel⟩

private theorem monicFromDigits_cast {d e : ℕ} (h : d = e)
    (a : Fin e → ZMod p) :
    monicFromDigits (fun i => a (Fin.cast h i)) = monicFromDigits a := by
  subst e
  rfl

/-- Finite trial division, by each monic polynomial in the indicated degree
range. The outer enumeration begins at degree one. -/
noncomputable def trialIrreducible (f : (ZMod p)[X]) : Bool :=
  if f.natDegree = 0 then false else
  (List.finRange (f.natDegree / 2)).all fun i =>
    (List.finRange (p ^ (i.val + 1))).all fun j =>
      decide (f %ₘ monicFromDigits (digits p (i.val + 1) j) ≠ 0)

theorem trialIrreducible_correct (f : (ZMod p)[X]) (hm : f.Monic) :
    trialIrreducible f = true ↔ Irreducible f := by
  by_cases h : f.natDegree = 0
  · have hf : f = 1 := hm.natDegree_eq_zero_iff_eq_one.mp h
    simp [trialIrreducible, h, hf]
  have hf : f ≠ 1 := fun he => h (by simp [he])
  rw [hm.irreducible_iff_lt_natDegree_lt hf]
  simp only [trialIrreducible, h, if_false, List.all_eq_true, List.mem_finRange,
    true_implies, decide_eq_true_eq]
  constructor
  · intro test g hg hdeg
    rw [Finset.mem_Ioc] at hdeg
    obtain ⟨a, ha⟩ := monicFromDigits_surjective g hg
    let i : Fin (f.natDegree / 2) := ⟨g.natDegree - 1, by omega⟩
    have hi : i.val + 1 = g.natDegree := by dsimp [i]; omega
    let a' : Fin (i.val + 1) → ZMod p := fun l => a (Fin.cast hi l)
    have ha' : monicFromDigits a' = g := (monicFromDigits_cast hi a).trans ha
    specialize test i ((digits p (i.val + 1)).symm a')
    rw [(digits p (i.val + 1)).apply_symm_apply, ha'] at test
    exact fun hdvd => test ((modByMonic_eq_zero_iff_dvd hg).mpr hdvd)
  · intro test i j
    let g := monicFromDigits (digits p (i.val + 1) j)
    have hg : g.Monic := monicFromDigits_monic _
    have hi : g.natDegree = i.val + 1 := monicFromDigits_degree _
    intro hz
    exact test g hg (Finset.mem_Ioc.mpr ⟨by omega, by have := i.isLt; omega⟩)
      ((modByMonic_eq_zero_iff_dvd hg).mp hz)

variable (f : (ZMod p)[X]) (hm : f.Monic)

abbrev Q : ℕ := p ^ f.natDegree

/-- All residues have unique representatives of degree below the modulus. -/
noncomputable def index : Fin (Q f) ≃ AdjoinRoot f :=
  (digits p f.natDegree).trans ((AdjoinRoot.powerBasisAux' hm).equivFun.toEquiv.symm)

theorem index_eq_mk (a : Fin (Q f)) :
    index f hm a = AdjoinRoot.mk f (representative (digits p f.natDegree a)) := by
  apply (AdjoinRoot.powerBasisAux' hm).equivFun.injective
  change (AdjoinRoot.powerBasisAux' hm).equivFun
      ((AdjoinRoot.powerBasisAux' hm).equivFun.symm (digits p f.natDegree a)) =
    (AdjoinRoot.powerBasisAux' hm).equivFun
      (AdjoinRoot.mk f (representative (digits p f.natDegree a)))
  rw [LinearEquiv.apply_symm_apply, Basis.equivFun_apply]
  funext i
  rw [AdjoinRoot.powerBasisAux'_repr_apply_to_fun, AdjoinRoot.modByMonicHom_mk,
    (modByMonic_eq_self_iff hm).mpr
      ((representative_degree _).trans_eq (degree_eq_natDegree hm.ne_zero).symm),
    representative_coeff]

noncomputable def residueIndex (g : (ZMod p)[X]) : Fin (Q f) :=
  (digits p f.natDegree).symm (fun i => (g %ₘ f).coeff i.val)

theorem residueIndex_eq (g : (ZMod p)[X]) :
    residueIndex f g = (index f hm).symm (AdjoinRoot.mk f g) := by
  apply (digits p f.natDegree).injective
  change digits p f.natDegree ((digits p f.natDegree).symm _) =
    digits p f.natDegree (((digits p f.natDegree).trans
      ((AdjoinRoot.powerBasisAux' hm).equivFun.toEquiv.symm)).symm (AdjoinRoot.mk f g))
  simp only [Equiv.apply_symm_apply, Equiv.trans_apply, Equiv.symm_trans_apply, Equiv.symm_symm]
  change (fun i : Fin f.natDegree => (g %ₘ f).coeff i.val) =
    (AdjoinRoot.powerBasisAux' hm).equivFun (AdjoinRoot.mk f g)
  rw [Basis.equivFun_apply]
  funext i
  rw [AdjoinRoot.powerBasisAux'_repr_apply_to_fun, AdjoinRoot.modByMonicHom_mk]

noncomputable instance residueFintype : Fintype (AdjoinRoot f) :=
  Fintype.ofEquiv (Fin (Q f)) (index f hm)

theorem card_residue :
    @Fintype.card (AdjoinRoot f) (residueFintype f hm) = p ^ f.natDegree := by
  letI : Fintype (AdjoinRoot f) := residueFintype f hm
  exact (Fintype.card_congr (index f hm)).symm.trans (Fintype.card_fin _)

/-- Arithmetic tables computed by adding or multiplying digit polynomials
and reducing the result by monic long division. Only the allowed-cell
matrix is supplied separately. -/
noncomputable def operationTables (allowed : Fin (Q f) → Fin (Q f) → Bool) : Tables (Q f) :=
  let rep a := representative (digits p f.natDegree a)
  ⟨allowed,
   fun a b c => decide (residueIndex f (rep a + rep b) = c),
   fun a b c => decide (residueIndex f (rep a * rep b) = c)⟩

noncomputable def zeroIndex : Fin (Q f) := residueIndex f 0

theorem zeroIndex_correct : zeroIndex f = (index f hm).symm 0 := by
  rw [zeroIndex, residueIndex_eq f hm, map_zero]

/-- The arithmetic validation and certificate checks use the same explicit
modulus and allowed-cell matrix. The prime is supplied with its primality
hypothesis. -/
noncomputable def validatedVerifier (allowed : Fin (Q f) → Fin (Q f) → Bool)
    (bits : Bits (Q f) k) : Bool :=
  trialIrreducible f && (verifier (zeroIndex f) k).eval ((operationTables f allowed).wire bits)

theorem validatedVerifier_rejects_reducible (allowed : Fin (Q f) → Fin (Q f) → Bool)
    (bits : Bits (Q f) k) (reducible : ¬ Irreducible f) :
    validatedVerifier f allowed bits = false := by
  have h : trialIrreducible f = false := by
    cases t : trialIrreducible f
    · rfl
    · exact (reducible ((trialIrreducible_correct f hm).mp t)).elim
  simp [validatedVerifier, h]

/-- At most one remainder test is made for each enumerated trial divisor. -/
theorem trial_test_bound (d : ℕ) :
    (∑ i : Fin (d / 2), p ^ (i.val + 1)) ≤ (d / 2) * p ^ d := by
  calc
    _ ≤ ∑ _i : Fin (d / 2), p ^ d :=
      Finset.sum_le_sum (fun i _ =>
        Nat.pow_le_pow_right (Fact.out : p.Prime).pos (by have := i.isLt; omega))
    _ = _ := by simp

variable [Fact (Irreducible f)]

theorem operationTables_correct (allowed : Fin (Q f) → Fin (Q f) → Bool) :
    (operationTables f allowed).valid (index f hm) := by
  constructor
  · intro a b c
    change decide (residueIndex f (representative (digits p f.natDegree a) +
      representative (digits p f.natDegree b)) = c) = true ↔ _
    rw [decide_eq_true_eq, residueIndex_eq f hm, Equiv.symm_apply_eq, map_add,
      ← index_eq_mk f hm, ← index_eq_mk f hm]
  · intro a b c
    change decide (residueIndex f (representative (digits p f.natDegree a) *
      representative (digits p f.natDegree b)) = c) = true ↔ _
    rw [decide_eq_true_eq, residueIndex_eq f hm, Equiv.symm_apply_eq, map_mul,
      ← index_eq_mk f hm, ← index_eq_mk f hm]

/-- Fitting polynomials for the input matrix on the digit-indexed field. -/
def MatrixSolutions (allowed : Fin (Q f) → Fin (Q f) → Bool) (k : ℕ) :=
  {g : BoundedPolynomial (AdjoinRoot f) k //
    ∀ x, allowed x ((index f hm).symm (g.val.eval (index f hm x))) = true}

/-- No arithmetic tables or additional choices need be provided as input.
Every satisfying polynomial gives exactly one accepting bit certificate. -/
noncomputable def matrixCertificates (allowed : Fin (Q f) → Fin (Q f) → Bool) (k : ℕ) :
    MatrixSolutions f hm allowed k ≃
      {bits : Bits (Q f) k //
        (verifier (zeroIndex f) k).eval ((operationTables f allowed).wire bits) = true} := by
  rw [zeroIndex_correct f hm]
  exact acceptingEquiv (operationTables f allowed) (index f hm) (operationTables_correct f hm allowed)

noncomputable instance matrixSolutionsFintype (allowed : Fin (Q f) → Fin (Q f) → Bool)
    (k : ℕ) : Fintype (MatrixSolutions f hm allowed k) :=
  fittingFintype (operationTables f allowed) (index f hm)

theorem matrixCertificate_count (allowed : Fin (Q f) → Fin (Q f) → Bool) (k : ℕ) :
    Fintype.card {bits : Bits (Q f) k //
      (verifier (zeroIndex f) k).eval ((operationTables f allowed).wire bits) = true} =
    Fintype.card (MatrixSolutions f hm allowed k) :=
  Fintype.card_congr (matrixCertificates f hm allowed k).symm

/-- Including the validation test preserves the exact count on valid
presentations. -/
theorem validatedCertificate_count (allowed : Fin (Q f) → Fin (Q f) → Bool) (k : ℕ) :
    Fintype.card {bits : Bits (Q f) k // validatedVerifier f allowed bits = true} =
      Fintype.card (MatrixSolutions f hm allowed k) := by
  have accepted (bits : Bits (Q f) k) :
      validatedVerifier f allowed bits = true ↔
        (verifier (zeroIndex f) k).eval ((operationTables f allowed).wire bits) = true := by
    simp [validatedVerifier, (trialIrreducible_correct f hm).mpr
      (Fact.out : Irreducible f)]
  exact (Fintype.card_congr (Equiv.subtypeEquivRight accepted)).trans
    (matrixCertificate_count f hm allowed k)

#print axioms trialIrreducible_correct
#print axioms index_eq_mk
#print axioms card_residue
#print axioms operationTables_correct
#print axioms matrixCertificate_count
#print axioms validatedVerifier_rejects_reducible
#print axioms trial_test_bound
#print axioms validatedCertificate_count

end DG285.Membership.FieldInput
