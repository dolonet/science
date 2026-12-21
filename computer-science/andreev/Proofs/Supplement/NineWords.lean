import JumpFilter

namespace Andreev.Trace.Nine

abbrev Letter := Fin 1 → ZMod 3

def allow (t : Bool) (a : Letter) : Prop :=
  if t then a 0 ≠ 0 else a 0 = 1

private theorem nonzero_iff (a : ZMod 3) : a ≠ 0 ↔ a = 1 ∨ a = -1 := by
  fin_cases a
  · change (0 : ZMod 3) ≠ 0 ↔ 0 = 1 ∨ 0 = -1
    decide
  · change (1 : ZMod 3) ≠ 0 ↔ 1 = 1 ∨ 1 = -1
    decide
  · change (2 : ZMod 3) ≠ 0 ↔ 2 = 1 ∨ 2 = -1
    decide

theorem allow_iff_pairs (v : Bool → Letter) :
    (∀ t, allow t (v t)) ↔
      (v false 0, v true 0) = (1, 1) ∨ (v false 0, v true 0) = (1, -1) := by
  have h : (∀ t, allow t (v t)) ↔ v false 0 = 1 ∧ v true 0 ≠ 0 := by
    constructor
    · intro hv
      exact ⟨hv false, hv true⟩
    · rintro ⟨hx, hy⟩ t
      cases t
      · exact hx
      · exact hy
  rw [h, nonzero_iff, and_or_left]
  simp only [Prod.mk.injEq]

/-- The common vertex has color 1, and the first left vertex has color 0. -/
theorem allow_iff_terminal (v : Bool → Letter) :
    (∀ t, allow t (v t)) ↔
      ∃! b : ZMod 3, (b = 0 ∨ b = 2) ∧ (v false 0, v true 0) = (1 - 0, 1 - b) := by
  have htwo : (1 : ZMod 3) - 2 = -1 := by decide
  rw [allow_iff_pairs]
  constructor
  · intro h
    obtain ⟨b, hb, hv⟩ :
        ∃ b : ZMod 3, (b = 0 ∨ b = 2) ∧ (v false 0, v true 0) = (1 - 0, 1 - b) := by
      rcases h with h | h
      · exact ⟨0, Or.inl rfl, by simpa only [sub_zero] using h⟩
      · exact ⟨2, Or.inr rfl, by simpa only [sub_zero, htwo] using h⟩
    refine ⟨b, ⟨hb, hv⟩, ?_⟩
    intro b' hb'
    have hdiff : (1 : ZMod 3) - b' = 1 - b :=
      congrArg Prod.snd (hb'.2.symm.trans hv)
    exact sub_right_inj.mp hdiff
  · rintro ⟨b, ⟨hb, hv⟩, _⟩
    rcases hb with rfl | rfl
    · exact Or.inl (by simpa only [sub_zero] using hv)
    · exact Or.inr (by simpa only [sub_zero, htwo] using hv)

private def word (b : Bool) :
    {v : ↥(⊤ : Submodule (ZMod 3) (Bool → Letter)) // ∀ t, allow t (v.val t)} := by
  refine ⟨⟨fun t _ => if t && b then -1 else 1, Submodule.mem_top⟩, ?_⟩
  intro t
  cases t <;> cases b <;> unfold allow <;> decide

theorem count :
    Nat.card {v : ↥(⊤ : Submodule (ZMod 3) (Bool → Letter)) // ∀ t, allow t (v.val t)} = 2 := by
  have hinj : Function.Injective word := by
    have hinv : Function.LeftInverse (fun v => decide (v.val.val true 0 = -1)) word := by
      intro b
      cases b <;> rfl
    exact hinv.injective
  have hsurj : Function.Surjective word := by
    intro v
    have hp := (allow_iff_pairs v.val.val).mp v.property
    obtain ⟨b, hb⟩ :
        ∃ b, (word b).val.val false 0 = v.val.val false 0 ∧
          (word b).val.val true 0 = v.val.val true 0 := by
      rcases hp with hp | hp
      · exact ⟨false, congrArg Prod.fst hp.symm, congrArg Prod.snd hp.symm⟩
      · exact ⟨true, congrArg Prod.fst hp.symm, congrArg Prod.snd hp.symm⟩
    refine ⟨b, ?_⟩
    apply Subtype.ext
    apply Subtype.ext
    funext t i
    rw [Fin.eq_zero i]
    cases t
    · exact hb.1
    · exact hb.2
  rw [← Nat.card_congr (Equiv.ofBijective word ⟨hinj, hsurj⟩)]
  exact Nat.card_eq_fintype_card.trans Fintype.card_bool

end Andreev.Trace.Nine

#print axioms Andreev.Trace.Nine.allow_iff_pairs
#print axioms Andreev.Trace.Nine.allow_iff_terminal
#print axioms Andreev.Trace.Nine.count
