import DicksonOrder

namespace Andreev.Dickson

variable {q m : ℕ} {tw : Bool}

theorem Mode.divides (mode : Mode q m tw) (hq : 2 ≤ q) :
    0 < order q tw ∧ 3 ∣ order q tw ∧ order q tw ∣ m-1 := by
  rcases mode with ⟨rfl,h,rfl⟩ | ⟨rfl,h,rfl⟩
  · simp only [order,Bool.false_eq_true,if_false]
    exact ⟨by omega,by omega,dvd_refl _⟩
  · simp only [order,if_true]
    refine ⟨by omega,by omega,q-1,?_⟩
    obtain ⟨i,hi⟩ : ∃ i, q = i+1 := ⟨q-1, by omega⟩
    rw [hi, Nat.add_sub_cancel]
    have e : (i+1)^2 = (i+1+1)*i + 1 := by ring
    rw [e,Nat.add_sub_cancel]

noncomputable def group (E : Type) [Field E] [Fintype E] (q : ℕ) (tw : Bool) :
    Finset Eˣ := by
  classical
  exact Finset.univ.filter (Act q tw)

variable {E : Type} [Field E] [Fintype E]

theorem mem_group {u : Eˣ} : u ∈ group E q tw ↔ Act q tw u := by
  classical
  simp [group]

theorem Mode.card_group (mode : Mode q (Fintype.card E) tw) (hq : 2 ≤ q) :
    (group E q tw).card = order q tw := by
  classical
  obtain ⟨pos,_,dvd⟩ := mode.divides hq
  have he : group E q tw = Finset.univ.filter (fun u : Eˣ => u ^ order q tw = 1) := by
    ext u
    simp [mem_group,act_iff (show 1 ≤ q by omega)]
  rw [he]
  exact roots_count pos (by rwa [Fintype.card_units])

theorem Mode.primitive (mode : Mode q (Fintype.card E) tw) (hq : 2 ≤ q) :
    ∃ w : Eˣ, w^3 = 1 ∧ w ≠ 1 ∧ w ≠ w⁻¹ ∧ Act q tw w := by
  classical
  obtain ⟨_,h,dvd⟩ := mode.divides hq
  obtain ⟨w,hw,hn⟩ := third_unit (E := E) (by rw [Fintype.card_units]; exact h.trans dvd)
  refine ⟨w,hw,hn,?_,(act_iff (by omega : 1 ≤ q)).mpr ?_⟩
  · intro eq
    have sqw : w*w = 1 := mul_eq_one_iff_eq_inv.mpr eq
    apply hn
    simpa only [pow_succ,sq,sqw,one_mul,pow_zero] using hw
  · obtain ⟨i,hi⟩ := h
    rw [hi,pow_mul,hw,one_pow]

#print axioms Mode.divides
#print axioms mem_group
#print axioms Mode.card_group
#print axioms Mode.primitive

end Andreev.Dickson
