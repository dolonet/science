import PlainEquiv

namespace Andreev.Direct

open DG29.TraceControls Andreev.Two Andreev.Projection

variable {F K X Y D R : Type} [Field F] [Field K] [Algebra F K] [DecidableEq K]
  {T : Finset K} {l k : ℕ}

theorem plain_pass (S : RowSystem F K X Y D R T) (P : X → F → F → Prop)
    {M : (X → F) →ₗ[F] (X → F)} (h : S.TransferProperty l M)
    (Z : Finset K) (disjoint : Disjoint T Z) (hl : 0 < l) (card : Z.card+l = k+1) :
    ∃ e : {V : BoundedPolynomial K k //
      ∀ a, V.val.eval a ∈ Andreev.paddedRow T Z (plainRows S P) a} ≃
      {f : X → F // acceptedRows P M f},
      ∀ V i, S.readings i
        (V.val.val.eval (plainAddress S i) / (Andreev.rootProduct Z).eval (plainAddress S i)) =
          ((e V).val i,M (e V).val i) := by
  obtain ⟨g,read⟩ := plain_equiv S P h
  obtain ⟨b,_,inverse⟩ := pad_below T Z (plainRows S P) disjoint hl card
  refine ⟨b.symm.trans g,fun V i => ?_⟩
  obtain ⟨U,rfl⟩ := b.surjective V
  rw [inverse U _ (plain_mem S i),Equiv.trans_apply,Equiv.symm_apply_apply]
  exact Prod.ext (congrFun (read U).1 i) (congrFun (read U).2 i)

#print axioms plain_pass

end Andreev.Direct
