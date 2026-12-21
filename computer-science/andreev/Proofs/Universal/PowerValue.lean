import GreedyTrace

namespace Andreev.Two

open Polynomial DG29.TransferBasis

variable {F K : Type} [Field F] [Field K] [Algebra F K]

private theorem monomialBasis_val (n : ℕ) (j : Fin n) :
    ((monomialBasis (F := F) n j).val : F[X]) = X ^ j.val := by
  let z : ↥(degreeLT F n) :=
    ⟨X ^ j.val, mem_degreeLT.mpr ((degree_X_pow_le _).trans_lt (WithBot.coe_lt_coe.mpr j.isLt))⟩
  have he : monomialBasis (F := F) n j = z := by
    apply (degreeLTEquiv F n).injective
    simp only [monomialBasis, Basis.map_apply, LinearEquiv.apply_symm_apply]
    funext i
    change Pi.basisFun F (Fin n) j i = (X ^ j.val : F[X]).coeff i.val
    simp [Pi.basisFun_apply, Pi.single_apply, coeff_X_pow, Fin.ext_iff, eq_comm]
  exact congrArg Subtype.val he

theorem power_value {n : ℕ} (t : Fin n → K) (Q : Polynomial K) (i j : Fin n) :
    fractionEvaluation Q (t i) (monomialBasis (F := F) n j) =
      powerRows t (fun a => Q.eval (t a)) i j := by
  rw [fractionEvaluation_apply, monomialBasis_val, eval₂_pow, eval₂_X]
  rfl

#print axioms power_value

end Andreev.Two
