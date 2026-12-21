import JumpRank

namespace Andreev.Trace.Jump

/-- Extend surjective coordinates to a set that determines the whole image. -/
theorem extend_rows {F V I : Type} [Field F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] [Fintype I] (L : V →ₗ[F] (I → F)) (S : Finset I)
    (hs : ∀ a : I → F, ∃ v, ∀ i ∈ S, L v i = a i) :
    ∃ U : Finset I, S ⊆ U ∧ U.card = FiniteDimensional.finrank F (LinearMap.range L) ∧
      (∀ a : I → F, ∃ v, ∀ i ∈ U, L v i = a i) ∧
      ∀ v, (∀ i ∈ U, L v i = 0) → L v = 0 := by
  classical
  let eligible (U : Finset I) : Prop := S ⊆ U ∧ ∀ a : I → F, ∃ v, ∀ i ∈ U, L v i = a i
  obtain ⟨U, hU, hmax⟩ := Finset.exists_max_image (Finset.univ.filter eligible) Finset.card
    ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.Subset.rfl, hs⟩⟩
  obtain ⟨hSU, hsurj⟩ := (Finset.mem_filter.mp hU).2
  have determines (v : V) (hz : ∀ i ∈ U, L v i = 0) : L v = 0 := by
    by_contra hn
    obtain ⟨i, hi⟩ : ∃ i, L v i ≠ 0 := by
      by_contra! h
      exact hn (funext h)
    have hiU : i ∉ U := fun h => hi (hz i h)
    -- A multiple of v can fix the new coordinate while keeping all the old ones.
    have hinsert : eligible (insert i U) := by
      refine ⟨hSU.trans (Finset.subset_insert _ _), ?_⟩
      intro a
      obtain ⟨w, hw⟩ := hsurj a
      refine ⟨w + ((a i - L w i) / L v i) • v, ?_⟩
      intro j hj
      simp only [map_add, LinearMap.map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rcases Finset.mem_insert.mp hj with rfl | hj
      · rw [div_mul_cancel₀ _ hi, add_sub_cancel]
      · rw [hz j hj, mul_zero, add_zero, hw j hj]
    have hcard := hmax (insert i U) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hinsert⟩)
    rw [Finset.card_insert_of_not_mem hiU] at hcard
    exact Nat.not_succ_le_self U.card hcard
  let restrict : LinearMap.range L →ₗ[F] (U → F) :=
    { toFun := fun w i => w.val i
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have bijective : Function.Bijective restrict := by
    constructor
    · apply LinearMap.ker_eq_bot.mp
      rw [Submodule.eq_bot_iff]
      intro w hw
      rw [LinearMap.mem_ker] at hw
      obtain ⟨v, hv⟩ := w.property
      apply Subtype.ext
      change w.val = 0
      rw [← hv]
      exact determines v fun i hi => by
        have hzero : w.val i = 0 := congrFun hw ⟨i, hi⟩
        rw [hv]
        exact hzero
    · intro a
      let full (i : I) := if hi : i ∈ U then a ⟨i, hi⟩ else 0
      obtain ⟨v, hv⟩ := hsurj full
      refine ⟨L.rangeRestrict v, funext fun i => ?_⟩
      change L v i.val = a i
      simpa [full, i.property] using hv i i.property
  have dim := (LinearEquiv.ofBijective restrict bijective).finrank_eq
  rw [FiniteDimensional.finrank_pi, Fintype.card_coe] at dim
  exact ⟨U, hSU, dim.symm, hsurj, determines⟩

#print axioms Andreev.Trace.Jump.extend_rows

end Andreev.Trace.Jump
