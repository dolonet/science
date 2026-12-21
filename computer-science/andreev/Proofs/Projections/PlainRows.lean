import PlainReading

namespace Andreev.Direct

open DG29.TraceControls

variable {F K X Y D R : Type} [Field F] [Field K] [Algebra F K] {T : Finset K}

theorem plain_rows (S : RowSystem F K X Y D R T) (P : X → F → F → Prop)
    (Z : Polynomial K) :
    (∀ a ∈ T, Z.eval a ∈ plainRows S P a) ↔
      S.polyAuxiliary Z = 0 ∧ ∀ i, P i (S.polyFirst Z i) (S.polySecond Z i) := by
  constructor
  · intro rows
    refine ⟨funext (fun i => ?_), fun i => ?_⟩
    · exact (rows (S.auxAddress i) (S.address (.inr i)).property).2 i rfl
    · exact (rows (S.siteAddress i) (S.address (.inl i)).property).1 i rfl
  · rintro ⟨aux, sites⟩ a _
    refine ⟨?_, ?_⟩
    · rintro i rfl
      exact sites i
    · rintro i rfl
      exact congrFun aux i

theorem plain_second {l : ℕ} (S : RowSystem F K X Y D R T)
    {M : (X → F) →ₗ[F] (X → F)} (h : S.TransferProperty l M) (Z : Poly K l)
    (aux : S.polyAuxiliary Z.val = 0) : S.polySecond Z.val = M (S.polyFirst Z.val) := by
  obtain ⟨W, _, _, second, unique⟩ := h (S.polyFirst Z.val)
  rw [← unique Z aux rfl] at second
  exact second

end Andreev.Direct

#print axioms Andreev.Direct.plain_rows
#print axioms Andreev.Direct.plain_second
