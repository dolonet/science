import Grid.BudgetRunTrial

/-! Agreement of the bit candidate checker and the three matching
incidence cases. -/
namespace Grid.BudgetRun
open MatchCost Pipeline.Binary Complexity.CookTableau Complexity.ThreeSAT ThreeMatching Finset
variable {m k : ℕ}

private theorem ringStep_raw (j : Fin (k+1)) (take : Bool) :
    (ringStep take j).val = ringStepRaw k take j.val := by
  cases take
  · rfl
  · by_cases h : j.val = k
    · have he : j = Fin.last k := Fin.ext h
      rw [he]
      simp [ringStep,ringStepRaw,finRotate_last,Fin.val_last]
    · have hj : j ≠ Fin.last k := fun he => h (congrArg Fin.val he)
      change (finRotate (k+1) j).val = _
      rw [coe_finRotate_of_ne_last hj]
      simp [ringStepRaw,h]

private theorem rawClause_has (c : Clause m) (x : RawLiteral) :
    clauseHas x (Pipeline.eraseClause c) ↔ ∃ r : Fin 3, x = Pipeline.eraseLit (literal c r) := by
  constructor
  · rintro (h|h|h)
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
    · exact ⟨2,h⟩
  · rintro ⟨r,h⟩
    fin_cases r
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)

theorem erasedAllowed (F : Formula m k) (cs : List RawClause)
    (hC : ∀ j : Fin k, cs.get? j.val = some (Pipeline.eraseClause (F j)))
    (a b : Side F) (c : ThreeMatching.Token F) :
    rawAllowed k cs (eraseSide F a) (eraseSide F b) (eraseToken F c) ↔ Allowed F a b c := by
  rcases a with ⟨av,ai⟩|j|j <;> rcases b with ⟨bv,bi⟩|j'|j' <;>
    rcases c with ⟨⟨cv,ci⟩,s⟩ <;>
    simp only [rawAllowed,eraseSide,eraseToken,erasePort,Allowed,Sum.inl.injEq,Sum.inr.injEq,
      Sum.inl_ne_inr,Sum.inr_ne_inl,Prod.mk.injEq,Subtype.ext_iff,Fin.ext_iff,ringStep_raw,
      false_and,exists_false,and_false,hC,Option.some.injEq,exists_eq_left]
  · cases s <;> simp [Bool.exists_bool] <;> tauto
  · constructor
    · rintro ⟨h₁,h₂,row,rfl,hr⟩
      obtain ⟨r,hr⟩ := (rawClause_has _ _).mp hr
      refine ⟨h₁.symm,r,?_⟩
      simp only [Pipeline.eraseLit,variableAt,clauseToken,Prod.mk.injEq,Subtype.ext_iff,
        Fin.ext_iff] at hr ⊢
      exact ⟨⟨hr.1,h₂.symm⟩,hr.2⟩
    · rintro ⟨h₁,r,hr⟩
      simp only [clauseToken,variableAt,Prod.mk.injEq,Subtype.ext_iff,Fin.ext_iff] at hr
      refine ⟨h₁.symm,hr.1.2.symm,_,rfl,(rawClause_has _ _).mpr ⟨r,?_⟩⟩
      exact Prod.ext hr.1.1 hr.2
  · exact eq_comm

theorem bitTrial_equiv (E : EdgeMetadata) (cs : List WordClause) (F : Formula m k)
    (U : List (Fin m)) (hU : U = (used F).sort (· ≤ ·))
    (hV : E.varWords.map value = U.map Fin.val)
    (hR : value E.ringSize = k+1) (hP : value E.ports = portCount F) (hK : value E.clauseCount = k)
    (hC : ∀ j : Fin k, (cs.map rawWordClause).get? j.val = some (Pipeline.eraseClause (F j)))
    (i j h : Fin (width F)) (a b c : List Bool)
    (ha : value a = i.val) (hb : value b = j.val) (hc : value c = h.val) :
    (bitTrial E cs a b c).value = trial F U hU (i,j,h) := by
  let x := (sideEquiv F).symm i
  let y := (sideEquiv F).symm j
  let z := (tokenEquiv F).symm h
  have hx : (sideEquiv F x).val = i.val := congrArg Fin.val ((sideEquiv F).apply_symm_apply i)
  have hy : (sideEquiv F y).val = j.val := congrArg Fin.val ((sideEquiv F).apply_symm_apply j)
  have hz : (tokenEquiv F z).val = h.val := congrArg Fin.val ((tokenEquiv F).apply_symm_apply h)
  apply Bool.eq_iff_iff.mpr
  rw [bitTrial_true,trial_true,mem_labelledEdges,
    bitSide_equiv E F U hU hV hR hP hK x a (ha.trans hx.symm),
    bitSide_equiv E F U hU hV hR hP hK y b (hb.trans hy.symm),
    bitToken_equiv E F U hU hV hR z c (hc.trans hz.symm)]
  simp only [Option.some.injEq,exists_eq_left]
  rw [hK]
  have H := erasedAllowed F _ hC x y z
  constructor
  · rintro ⟨_,_,_,rfl,rfl,rfl,hr⟩
    exact H.mp hr
  · intro hr
    exact ⟨_,_,_,rfl,rfl,rfl,H.mpr hr⟩

end Grid.BudgetRun
