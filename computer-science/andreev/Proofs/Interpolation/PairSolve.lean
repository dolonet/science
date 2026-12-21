import PairEquations

namespace Andreev.Bit

open Matrix DG285.Membership.FieldInput

variable {E : Type} [Fintype E] {R : Bool → E → E → Prop}

theorem pairColor_sound (n : Numbering E)
    (h : ∃ c : E → Bool, ∀ b e f, R b e f → c e ≠ c f) :
    ∀ b e f, R b e f → pairColor R n e ≠ pairColor R n f := by
  obtain ⟨c,hc⟩ := h
  have sol : ∃ z, pairSystem R *ᵥ z = pairTarget R := by
    refine ⟨fun e => if c e then 1 else 0, (pairSystem_iff R _).mpr ?_⟩
    intro b e f r
    have := hc b e f r
    cases he : c e <;> cases hf : c f <;> simp_all
  have hs := (pairSystem_iff R _).mp ((pivot_iff (pairOrder n) n _ _).mp sol)
  intro b e f r
  have eq : pairVector R n e + pairVector R n f = 1 := hs b e f r
  have ne : ∀ a b : ZMod 2, a + b = 1 → decide (a = 1) ≠ decide (b = 1) := by decide
  have tag (a : ZMod 2) : truthBit (a = 1) = decide (a = 1) := by
    rw [Bool.eq_iff_iff, truthBit_iff, decide_eq_true_eq]
  simpa only [pairColor, tag] using ne _ _ eq

noncomputable def bitField : Numbering (ZMod 2) := Numbering.ofEquiv (primeIndex 2)

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}

theorem FieldTime.fixedField {K : Type} [Field K] (d : Numbering K) :
    FieldTime x (fun _ => d) :=
  ⟨WordTime.fixed x _, WordTime.fixed x _, WordTime.fixed x _⟩

#print axioms pairColor_sound
#print axioms FieldTime.fixedField

end Andreev.Bit
