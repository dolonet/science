import GridComponents
import GridRows

namespace Andreev.Lines

open DG285.Plane DG285.Grid Polynomial

variable {F K : Type} [Field F] [Fintype F] [Field K] {s : ℕ} {t : Tower F K}
  {u : Scheme F s} {l : Layout s} {p : Polynomial K}

/-- The two components have degree below the number of addresses on their
selected lines and evaluate there to the entries of the represented layout. -/
theorem grid_parts (hs : 0 < s) (small : p.natDegree ≤ D F s) (rep : Represents t u p l) :
    ∃ U V : Polynomial K, p = U + C t.γ * V ∧
      U.natDegree < Fintype.card (Fin s × F) ∧ V.natDegree < Fintype.card (Fin s × F) ∧
      (∀ j : Fin s × F, U.eval (t.pt (u.A j.1) j.2) = t.emb (u.bit (l.row j.1))) ∧
      (∀ j : Fin s × F, V.eval (t.pt j.2 (u.B j.1)) = t.emb (u.enc (l.record j.1))) := by
  obtain ⟨f, h, fit, row, col⟩ := rep
  obtain ⟨U, V, degU, degV, split, evalParts⟩ := partial_components t p
  have cap : D F s < Fintype.card (Fin s × F) := by
    rw [D, Fintype.card_prod, Fintype.card_fin, Nat.mul_comm s]
    exact Nat.mul_lt_mul_of_pos_left (by omega) Fintype.card_pos
  refine ⟨U, V, split, (degU.trans small).trans_lt cap, (degV.trans small).trans_lt cap, ?_, ?_⟩
  · intro ⟨i, b⟩
    exact (evalParts _ _ _ _ (fit (u.A i) b)).1.trans (congrArg t.emb (row i b))
  · intro ⟨j, a⟩
    exact (evalParts _ _ _ _ (fit a (u.B j))).2.trans (congrArg t.emb (col j a))

end Andreev.Lines

#print axioms Andreev.Lines.grid_parts
