import Grid.CookTableauEncoding

/-! Satisfying tableaux decode to actual computations, and computations
supply the corresponding one-hot labels. -/

namespace Grid.Complexity.CookTableau

private theorem eq_bounded {c d : BoundedConfig q a B} (hs : c.state = d.state)
    (hh : c.head = d.head) (ht : c.tape = d.tape) : c = d := by
  cases c
  cases d
  simp_all

private def labels {M : Machine q a r} {input : List (Fin a)} {T : ℕ}
    (H : BoundedHistory M input T) : Variables q a r T (band input.length T) → Bool
  | .inl (.inl (i,v)) => decide (v = (H.config i).state)
  | .inl (.inr (i,v)) => decide (v = (H.config i).head)
  | .inr (.inl (i,p,v)) => decide (v = (H.config i).tape p)
  | .inr (.inr (i,v)) => decide (v = H.choice i)

theorem tableau_iff (M : Machine q a r) (input : List (Fin a)) (T : ℕ) :
    (∃ x, wideSatisfies x (tableau M input T)) ↔ Nonempty (BoundedHistory M input T) := by
  constructor
  · rintro ⟨x,h⟩
    simp only [tableau,wide_append,wide_each,uniqueness_spec,endpoints_spec,
      actionClauses_spec,copyClauses_spec] at h
    obtain ⟨⟨⟨huniq,hchoice⟩,hends⟩,hsteps⟩ := h
    let cfg : Fin (T+1) → BoundedConfig q a (band input.length T) := fun i =>
      ⟨(huniq i).1.choose,(huniq i).2.1.choose,fun p => ((huniq i).2.2 p).choose⟩
    let choose := fun i => (hchoice i).choose
    have hs (i : Fin (T+1)) (v : Fin q) : x (stateVar i v) = true ↔ v = (cfg i).state :=
      (huniq i).1.choose_spec v
    have hh (i : Fin (T+1)) (p : Fin (band input.length T)) :
        x (headVar i p) = true ↔ p = (cfg i).head := (huniq i).2.1.choose_spec p
    have ht (i : Fin (T+1)) (p : Fin (band input.length T)) (v : Fin a) :
        x (tapeVar i p v) = true ↔ v = (cfg i).tape p := ((huniq i).2.2 p).choose_spec v
    have hc (i : Fin T) (k : Fin r) : x (choiceVar i k) = true ↔ k = choose i :=
      (hchoice i).choose_spec k
    refine ⟨⟨cfg,choose,?_,?_,((hs _ _).mp hends.2.2.1).symm⟩⟩
    · exact eq_bounded ((hs _ _).mp hends.1).symm ((hh _ _).mp hends.2.1).symm
        (funext fun p => ((ht _ _ _).mp (hends.2.2.2 p)).symm)
    · intro i
      let k := choose i
      let p := (cfg i.castSucc).head
      obtain ⟨hSrc,hDst,hact⟩ := (hsteps i).1 k ((hc i k).mpr rfl)
      obtain ⟨hRead,hWrite,hMove⟩ := hact p ((hh _ _).mpr rfl)
      refine ⟨((hs _ _).mp hSrc).symm,((ht _ _ _).mp hRead).symm,((hs _ _).mp hDst).symm,
        ?_,((ht _ _ _).mp hWrite).symm,?_⟩
      · change movedPosition input.length T p (M.commands k).motion = some (cfg i.succ).head
        cases hd : movedPosition input.length T p (M.commands k).motion with
        | none =>
          rw [hd] at hMove
          exact False.elim hMove
        | some z =>
          rw [hd] at hMove
          exact congrArg some ((hh _ _).mp hMove)
      · intro p' hp'
        have hno : x (headVar i.castSucc p') = false := (Bool.not_eq_true _).mp
          (fun he => hp' ((hh _ _).mp he))
        have hv : x (tapeVar i.castSucc p' ((cfg i.castSucc).tape p')) = true := (ht _ _ _).mpr rfl
        exact ((ht _ _ _).mp ((hsteps i).2 p' _ hno hv)).symm
  · rintro ⟨H⟩
    refine ⟨labels H,?_⟩
    simp only [tableau,wide_append,wide_each,uniqueness_spec,endpoints_spec,
      actionClauses_spec,copyClauses_spec]
    refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩
    · intro i
      exact ⟨⟨(H.config i).state,by simp [labels]⟩,⟨(H.config i).head,by simp [labels]⟩,
        fun p => ⟨(H.config i).tape p,by simp [labels]⟩⟩
    · intro i
      exact ⟨H.choice i,by simp [labels]⟩
    · simp [labels,H.start,H.accept]
    · intro i
      constructor
      · intro k hk
        have he : k = H.choice i := by simpa [labels] using hk
        subst k
        obtain ⟨hs,hr,ht,hm,hw,_⟩ := H.legal i
        refine ⟨by simp [labels,hs],by simp [labels,ht],?_⟩
        intro p hp
        have hp' : p = (H.config i.castSucc).head := by simpa [labels] using hp
        subst p
        refine ⟨by simp [labels,hr],by simp [labels,hw],?_⟩
        rw [hm]
        simp [destination,labels]
      · intro p v hp hv
        have hp' : p ≠ (H.config i.castSucc).head := by simpa [labels] using hp
        have hv' : v = (H.config i.castSucc).tape p := by simpa [labels] using hv
        have he := (H.legal i).2.2.2.2.2 p hp'
        simp [labels,hv',he]

end Grid.Complexity.CookTableau
