import Grid.ThreeMatchingInstance

/-! Any perfect matching of the constructed instance supplies a satisfying
assignment. The ring choice is constant for all ports of a variable. -/
namespace Grid.ThreeMatching
open Finset
open Complexity.ThreeSAT (Formula Sat)
variable {m k : ℕ} {F : Formula m k}

private theorem ring_constant
    {b : Side F → Side F} (hb : Function.Injective b)
    {c : Side F → Token F} (h : ∀ a, Allowed F a (b a) (c a))
    (v : Port F → Bool)
    (hv : ∀ p : Port F, b (.inl p) = .inl (p.1,ringStep (v p) p.2)) :
    ∀ u : ↥(used F), ∀ j, v (u,j) = v (u,0) := by
  have hs : Function.Surjective b := Finite.injective_iff_surjective.mp hb
  have step (u : ↥(used F)) (j : Fin (k+1)) :
      v (u,j) = v (u,finRotate (k+1) j) := by
    let j' := finRotate (k+1) j
    change v (u,j) = v (u,j')
    cases hc : v (u,j) <;> cases hn : v (u,j') <;> try rfl
    · exfalso
      obtain ⟨a,ha⟩ := hs (.inl (u,j'))
      cases a with
      | inl p =>
        have he := Sum.inl.inj ((hv p).symm.trans ha)
        cases hp : v p with
        | false =>
          have he' : p = (u,j') := by simpa [ringStep,hp] using he
          exact Bool.false_ne_true (hp.symm.trans (he' ▸ hn))
        | true =>
          have h₁ := congrArg Prod.fst he
          have h₂ := congrArg Prod.snd he
          have ej : p.2 = j := (finRotate (k+1)).injective
            (by simpa [ringStep,hp,j'] using h₂)
          have he' : p = (u,j) := Prod.ext h₁ ej
          exact (by decide : true ≠ false) (hp.symm.trans (he' ▸ hc))
      | inr s =>
        have ha' := h (.inr s)
        cases s with
        | inl i =>
          change b (.inr (.inl i)) = .inr (.inl i) ∧ _ at ha'
          rw [ha] at ha'
          exact Sum.noConfusion ha'.1
        | inr i =>
          change b (.inr (.inr i)) = .inr (.inr i) at ha'
          rw [ha] at ha'
          exact Sum.noConfusion ha'
    · exfalso
      have h₁ : b (.inl (u,j)) = .inl (u,j') := by simpa [hc,ringStep,j'] using hv (u,j)
      have h₂ : b (.inl (u,j')) = .inl (u,j') := by simpa [hn,ringStep] using hv (u,j')
      have he : (u,j) = (u,j') := Sum.inl.inj (hb (h₁.trans h₂.symm))
      exact (by decide : true ≠ false) (hc.symm.trans (he.symm ▸ hn))
  intro u j
  induction j using Fin.induction with
  | zero => rfl
  | succ i ih =>
    have h := step u i.castSucc
    have hr : finRotate (k+1) i.castSucc = i.succ := finRotate_of_lt i.isLt
    rw [hr] at h
    exact h.symm.trans ih

theorem sat_of_perfect (hf : Perfect F) : Sat F := by
  classical
  obtain ⟨b,c,hb,hc,h⟩ := hf
  have hg (p : Port F) : ∃ value : Bool,
      b (.inl p) = .inl (p.1,ringStep value p.2) ∧ c (.inl p) = (p,!value) := h (.inl p)
  choose v hv using hg
  have hconst := ring_constant hb h v (fun p => (hv p).1)
  let x := fun i : Fin m => if hi : i ∈ used F then v (⟨i,hi⟩,0) else false
  refine ⟨x,?_⟩
  intro j
  apply (satisfies_iff x (F j)).mpr
  have hclause : b (.inr (.inl j)) = .inr (.inl j) ∧
      ∃ r : Fin 3, c (.inr (.inl j)) = clauseToken F j r := h (.inr (.inl j))
  obtain ⟨r,hr⟩ := hclause.2
  refine ⟨r,?_⟩
  by_contra hn
  let u := variableAt F j r
  let s := (literal (F j) r).2
  have hx : x (literal (F j) r).1 = v (u,0) := by
    dsimp only [x,u]
    have hm : (literal (F j) r).1 ∈ used F := (variableAt F j r).property
    rw [dif_pos hm]
    rfl
  have hval : (!v (u,0)) = s := by
    rw [← hx]
    change ¬x (literal (F j) r).1 = s at hn
    cases hx' : x (literal (F j) r).1 <;> cases hs : s <;> simp_all
  have htake : c (.inl (u,j.castSucc)) = clauseToken F j r := by
    rw [(hv (u,j.castSucc)).2,hconst u j.castSucc,hval]
    rfl
  exact Sum.noConfusion (hc (htake.trans hr.symm))

end Grid.ThreeMatching
