import Grid.ThreeMatchingInstance

/-! A satisfying assignment chooses the variable-ring edges and one edge
per clause. A bijection with the unused tokens fills the padding edges. -/
namespace Grid.ThreeMatching
open Finset
open Complexity.ThreeSAT (Formula Sat)
variable {m k : ℕ} {F : Formula m k}

private def ringPerm (x : Fin m → Bool) : Equiv.Perm (Port F) where
  toFun p := (p.1,ringStep (x p.1) p.2)
  invFun p := (p.1,if x p.1 then (finRotate (k+1)).symm p.2 else p.2)
  left_inv p := by
    refine Prod.ext ?_ ?_
    · rfl
    change (if x p.1 then (finRotate (k+1)).symm (ringStep (x p.1) p.2)
      else ringStep (x p.1) p.2) = p.2
    cases h : x p.1 with
    | false => simp [h,ringStep]
    | true => simpa only [h,ringStep,if_pos rfl] using (finRotate (k+1)).symm_apply_apply p.2
  right_inv p := by
    refine Prod.ext ?_ ?_
    · rfl
    change ringStep (x p.1) (if x p.1 then (finRotate (k+1)).symm p.2 else p.2) = p.2
    cases h : x p.1 with
    | false => simp [h,ringStep]
    | true => simpa only [h,ringStep,if_pos rfl] using (finRotate (k+1)).apply_symm_apply p.2

private abbrev Active (F : Formula m k) := Port F ⊕ Fin k

private def activeTokens (F : Formula m k) (x : Fin m → Bool) (pick : Fin k → Fin 3) :
    Active F → Token F
  | .inl p => (p,!x p.1)
  | .inr j => clauseToken F j (pick j)

private theorem active_injective {x : Fin m → Bool} {pick : Fin k → Fin 3}
    (hPick : ∀ j, x (literal (F j) (pick j)).1 = (literal (F j) (pick j)).2) :
    Function.Injective (activeTokens F x pick) := by
  have separate (p : Port F) (j : Fin k) :
      activeTokens F x pick (.inl p) ≠ activeTokens F x pick (.inr j) := by
    intro he
    change (p,!x p.1) = ((variableAt F j (pick j),j.castSucc),(literal (F j) (pick j)).2) at he
    have e₁ : (p.1:Fin m) = (literal (F j) (pick j)).1 :=
      congrArg (fun z : Token F => (z.1.1:Fin m)) he
    have e₂ := congrArg Prod.snd he
    dsimp only at e₂
    rw [e₁,← hPick j] at e₂
    cases hval : x (literal (F j) (pick j)).1 <;> simp [hval] at e₂
  intro a b he
  cases a with
  | inl p =>
    cases b with
    | inl q => exact congrArg Sum.inl (congrArg Prod.fst he)
    | inr j => exact False.elim (separate p j he)
  | inr i =>
    cases b with
    | inl q => exact False.elim (separate q i he.symm)
    | inr j =>
      have h : i.castSucc = j.castSucc := congrArg (fun z : Token F => z.1.2) he
      exact congrArg Sum.inr (Fin.castSucc_injective _ h)

theorem perfect_of_sat (hSat : Sat F) : Perfect F := by
  classical
  obtain ⟨x,hx⟩ := hSat
  choose pick hPick using fun j => (satisfies_iff x (F j)).mp (hx j)
  let a := activeTokens F x pick
  have ha : Function.Injective a := active_injective hPick
  let usedTokens := (univ : Finset (Active F)).image a
  let unused := usedTokensᶜ
  have hused : usedTokens.card = portCount F+k := by
    dsimp only [usedTokens]
    rw [card_image_of_injective _ ha,card_univ,Fintype.card_sum,port_card,Fintype.card_fin]
  have hunused : unused.card = portCount F-k := by
    rw [show unused = usedTokensᶜ from rfl,card_compl,token_card,hused,width]
    omega
  let pads : Fin (portCount F-k) ≃ ↥unused :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin,Fintype.card_coe,hunused])
  let assoc : Side F ≃ Active F ⊕ Fin (portCount F-k) := (Equiv.sumAssoc _ _ _).symm
  let c' : Active F ⊕ Fin (portCount F-k) → Token F := fun s =>
    match s with
    | .inl i => a i
    | .inr j => (pads j).val
  have hsep (i : Active F) (j : Fin (portCount F-k)) : a i ≠ (pads j).val := by
    intro he
    have hj : (pads j).val ∉ usedTokens := mem_compl.mp (pads j).property
    exact hj (he ▸ mem_image_of_mem a (mem_univ i))
  have hc' : Function.Injective c' := by
    intro s t e
    cases s with
    | inl i =>
      cases t with
      | inl j => exact congrArg Sum.inl (ha e)
      | inr j => exact False.elim (hsep i j e)
    | inr i =>
      cases t with
      | inl j => exact False.elim (hsep j i e.symm)
      | inr j => exact congrArg Sum.inr (pads.injective (Subtype.ext e))
  let b : Equiv.Perm (Side F) := Equiv.sumCongr (ringPerm x) (Equiv.refl _)
  let c := c' ∘ assoc
  refine ⟨b,c,b.injective,hc'.comp assoc.injective,?_⟩
  intro s
  cases s with
  | inl p => exact ⟨x p.1,rfl,rfl⟩
  | inr s =>
    cases s with
    | inl j => exact ⟨rfl,pick j,rfl⟩
    | inr j => rfl

end Grid.ThreeMatching
