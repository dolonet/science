import Conflicts

namespace Andreev.Bit

/-- The union of two partial matchings admits a proper two-coloring. -/
theorem Conflicts.color {E : Type} [Fintype E] {R : Bool → E → E → Prop}
    (h : Conflicts R) : ∃ c : E → Bool, ∀ b e f, R b e f → c e ≠ c f := by
  classical
  suffices colorOn : ∀ s : Finset E, ∀ R : Bool → E → E → Prop, Conflicts R →
      ∃ c : E → Bool, ∀ b x y, x ∈ s → y ∈ s → R b x y → c x ≠ c y by
    obtain ⟨c, hc⟩ := colorOn Finset.univ R h
    exact ⟨c, fun b x y hxy => hc b x y (Finset.mem_univ _) (Finset.mem_univ _) hxy⟩
  intro s
  induction s using Finset.strongInductionOn
  case _ s ih =>
    intro R h
    by_cases hasEdge : ∃ p e f, e ∈ s ∧ f ∈ s ∧ R p e f
    · obtain ⟨p, e, f, hes, hfs, hedge⟩ := hasEdge
      have hef : e ≠ f := by
        rintro rfl
        exact h.irrefl p e hedge
      let t := (s.erase e).erase f
      have ht : t ⊂ s :=
        (Finset.erase_subset _ _).trans_ssubset (Finset.erase_ssubset hes)
      have outsideE : e ∉ t := by simp [t]
      have outsideF : f ∉ t := Finset.not_mem_erase _ _
      have inRest {x : E} (hx : x ∈ s) (hxe : x ≠ e) (hxf : x ≠ f) : x ∈ t := by
        simp [t, hx, hxe, hxf]
      have distinctNeighbors {x : E} (hex : R (!p) e x) (hfx : R (!p) f x) : False :=
        hef (h.unique (!p) x e f (h.symm (!p) e x hex) (h.symm (!p) f x hfx))
      have noOldEdge {u x y : E} (hu : u ∉ t) (hux : R (!p) u x)
          (hxy : R (!p) x y) (hy : y ∈ t) : False :=
        hu (h.unique (!p) x y u hxy (h.symm (!p) u x hux) ▸ hy)
      -- Delete the chosen edge and join its surviving neighbors in the other matching.
      let S : Bool → E → E → Prop := fun b x y =>
        x ∈ t ∧ y ∈ t ∧ (R b x y ∨ b = !p ∧
          ((R (!p) e x ∧ R (!p) f y) ∨ (R (!p) f x ∧ R (!p) e y)))
      have hs : Conflicts S := by
        constructor
        · intro b x hx
          rcases hx.2.2 with hxx | ⟨_, ⟨hex, hfx⟩ | ⟨hfx, hex⟩⟩
          · exact h.irrefl b x hxx
          · exact distinctNeighbors hex hfx
          · exact distinctNeighbors hex hfx
        · intro b x y hxy
          refine ⟨hxy.2.1, hxy.1, ?_⟩
          rcases hxy.2.2 with hxy | ⟨hb, ⟨hex, hfy⟩ | ⟨hfx, hey⟩⟩
          · exact Or.inl (h.symm b x y hxy)
          · exact Or.inr ⟨hb, Or.inr ⟨hfy, hex⟩⟩
          · exact Or.inr ⟨hb, Or.inl ⟨hey, hfx⟩⟩
        · intro b x y z hxy hxz
          have hy := hxy.2.1
          have hz := hxz.2.1
          rcases hxy.2.2 with hxy | ⟨hb, ⟨hex, hfy⟩ | ⟨hfx, hey⟩⟩
          · rcases hxz.2.2 with hxz | ⟨hb, ⟨hex, _⟩ | ⟨hfx, _⟩⟩
            · exact h.unique b x y z hxy hxz
            · subst b
              exact (noOldEdge outsideE hex hxy hy).elim
            · subst b
              exact (noOldEdge outsideF hfx hxy hy).elim
          · subst b
            rcases hxz.2.2 with hxz | ⟨_, ⟨_, hfz⟩ | ⟨hfx, _⟩⟩
            · exact (noOldEdge outsideE hex hxz hz).elim
            · exact h.unique (!p) f y z hfy hfz
            · exact (distinctNeighbors hex hfx).elim
          · subst b
            rcases hxz.2.2 with hxz | ⟨_, ⟨hex, _⟩ | ⟨_, hez⟩⟩
            · exact (noOldEdge outsideF hfx hxz hz).elim
            · exact (distinctNeighbors hex hfx).elim
            · exact h.unique (!p) e y z hey hez
      obtain ⟨c, hc⟩ := ih t ht S hs
      have negNe (b : Bool) : (!b) ≠ b := by cases b <;> decide
      have canExtend : ∃ d : Bool,
          (∀ x ∈ t, R (!p) e x → d ≠ c x) ∧
          (∀ y ∈ t, R (!p) f y → (!d) ≠ c y) := by
        by_cases hasE : ∃ x ∈ t, R (!p) e x
        · obtain ⟨x, hx, hex⟩ := hasE
          refine ⟨!c x, ?_, ?_⟩
          · intro z _ hez
            rw [← h.unique (!p) e x z hex hez]
            exact negNe (c x)
          · intro y hy hfy
            simpa using hc (!p) x y hx hy ⟨hx, hy, Or.inr ⟨rfl, Or.inl ⟨hex, hfy⟩⟩⟩
        · by_cases hasF : ∃ y ∈ t, R (!p) f y
          · obtain ⟨y, _, hfy⟩ := hasF
            refine ⟨c y, ?_, ?_⟩
            · exact fun x hx hex => (hasE ⟨x, hx, hex⟩).elim
            · intro z _ hfz
              rw [← h.unique (!p) f y z hfy hfz]
              exact negNe (c y)
          · exact ⟨false, fun x hx hex => (hasE ⟨x, hx, hex⟩).elim,
              fun y hy hfy => (hasF ⟨y, hy, hfy⟩).elim⟩
      obtain ⟨d, hde, hdf⟩ := canExtend
      let extended (x : E) := if x = e then d else if x = f then !d else c x
      have valueE : extended e = d := by simp [extended]
      have valueF : extended f = !d := by simp [extended, hef.symm]
      have valueRest {x : E} (hx : x ∈ t) : extended x = c x := by
        have hxe : x ≠ e := fun he => outsideE (he ▸ hx)
        have hxf : x ≠ f := fun hf => outsideF (hf ▸ hx)
        simp [extended, hxe, hxf]
      have otherMatching {u v y : E} {b : Bool} (huv : R p u v)
          (hyv : y ≠ v) (huy : R b u y) : R (!p) u y := by
        have hbp : b ≠ p := by
          intro hb
          rw [hb] at huy
          exact hyv (h.unique p u y v huy huv)
        have hb : b = !p := by
          cases b <;> cases p <;> first | rfl | exact (hbp rfl).elim
        rwa [← hb]
      have fromE (b : Bool) (y : E) (hys : y ∈ s) (hey : R b e y) :
          extended e ≠ extended y := by
        by_cases hyf : y = f
        · subst y
          rw [valueE, valueF]
          exact (negNe d).symm
        · have hye : y ≠ e := by
            intro hye
            rw [hye] at hey
            exact h.irrefl b e hey
          have hyt := inRest hys hye hyf
          rw [valueE, valueRest hyt]
          exact hde y hyt (otherMatching hedge hyf hey)
      have fromF (b : Bool) (y : E) (hys : y ∈ s) (hfy : R b f y) :
          extended f ≠ extended y := by
        by_cases hye : y = e
        · subst y
          rw [valueF, valueE]
          exact negNe d
        · have hyf : y ≠ f := by
            intro hyf
            rw [hyf] at hfy
            exact h.irrefl b f hfy
          have hyt := inRest hys hye hyf
          rw [valueF, valueRest hyt]
          exact hdf y hyt (otherMatching (h.symm p e f hedge) hye hfy)
      refine ⟨extended, ?_⟩
      intro b x y hx hy hxy
      by_cases hxe : x = e
      · subst x
        exact fromE b y hy hxy
      by_cases hxf : x = f
      · subst x
        exact fromF b y hy hxy
      by_cases hye : y = e
      · subst y
        exact (fromE b x hx (h.symm b x e hxy)).symm
      by_cases hyf : y = f
      · subst y
        exact (fromF b x hx (h.symm b x f hxy)).symm
      have hxt := inRest hx hxe hxf
      have hyt := inRest hy hye hyf
      rw [valueRest hxt, valueRest hyt]
      exact hc b x y hxt hyt ⟨hxt, hyt, Or.inl hxy⟩
    · exact ⟨fun _ => false, fun b x y hx hy hxy => (hasEdge ⟨b, x, y, hx, hy, hxy⟩).elim⟩

#print axioms Conflicts.color

end Andreev.Bit
