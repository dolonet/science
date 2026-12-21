import PlainRows

namespace Andreev.Direct

open DG29.TraceControls

variable {F K X Y D R : Type} [Field F] [Field K] [Algebra F K] {T : Finset K} {l : ℕ}

theorem plain_equiv (S : RowSystem F K X Y D R T) (P : X → F → F → Prop)
    {M : (X → F) →ₗ[F] (X → F)} (h : S.TransferProperty l M) :
    ∃ e : {U : Poly K l // ∀ a ∈ T, U.val.eval a ∈ plainRows S P a} ≃
        {f : X → F // acceptedRows P M f},
      ∀ U, S.polyFirst U.val.val = (e U).val ∧ S.polySecond U.val.val = M (e U).val := by
  let A := {U : Poly K l // ∀ a ∈ T, U.val.eval a ∈ plainRows S P a}
  have read (U : A) := (plain_rows S P _).mp U.property
  have second (U : A) := plain_second S h U.val (read U).1
  let g (U : A) : {f : X → F // acceptedRows P M f} :=
    ⟨S.polyFirst U.val.val,by
      unfold acceptedRows
      rw [← second U]
      exact (read U).2⟩
  refine ⟨Equiv.ofBijective g ⟨?_,?_⟩,fun U => ⟨rfl,second U⟩⟩
  · intro U V eq
    obtain ⟨Z,_,_,_,unique⟩ := h (S.polyFirst V.val.val)
    exact Subtype.ext ((unique U.val (read U).1 (congrArg Subtype.val eq)).trans
      (unique V.val (read V).1 rfl).symm)
  · rintro ⟨f,hf⟩
    obtain ⟨Z,aux,first,last,_⟩ := h f
    have ok : ∀ a ∈ T, Z.val.eval a ∈ plainRows S P a := by
      rw [plain_rows,first,last]
      exact ⟨aux,hf⟩
    exact ⟨⟨Z,ok⟩,Subtype.ext first⟩

#print axioms plain_equiv

end Andreev.Direct
