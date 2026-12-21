import Switch
import Cutoff
import Mathlib.Data.ZMod.Basic

/-! The three-row example in the introduction, including the degree-two failure. -/

namespace Andreev.Pictures

open Andreev.Projection DG285 Polynomial

/-- All other rows are unrestricted. The Boolean chooses XOR when true. -/
def threeRowTable (E : Type*) [Field E] (xor : Bool) : Table E E (Polynomial E) where
  value p row := p.eval row
  marked row col :=
    (row = 0 → col ∈ ({0, 1} : Set E)) ∧
    (row = 1 → col ∈ ({0, 1} : Set E)) ∧
    (row = 2 → if xor then col = 2 else col ∈ ({0, 1} : Set E))

private theorem contains_iff {E : Type*} [Field E] (xor : Bool) (p : Polynomial E) :
    (threeRowTable E xor).Contains p ↔
      (p.eval 0 = 0 ∨ p.eval 0 = 1) ∧ (p.eval 1 = 0 ∨ p.eval 1 = 1) ∧
        (if xor then p.eval 2 = 2 else p.eval 2 = 0 ∨ p.eval 2 = 1) := by
  constructor
  · intro h
    have h0 := (h 0).1 rfl
    have h1 := (h 1).2.1 rfl
    have h2 := (h 2).2.2 rfl
    cases xor <;> simpa [threeRowTable] using And.intro h0 (And.intro h1 h2)
  · rintro ⟨h0, h1, h2⟩ row
    constructor
    · rintro rfl
      simpa [threeRowTable] using h0
    constructor
    · rintro rfl
      simpa [threeRowTable] using h1
    · rintro rfl
      cases xor <;> simpa [threeRowTable] using h2

private theorem degree_one_sub {E : Type*} [Field E] :
    (1 - X : Polynomial E).natDegree ≤ 1 :=
  (natDegree_sub_le _ _).trans (by simp)

private theorem eq_of_eval01 {E : Type*} [Field E] {p q : Polynomial E}
    (hp : p.natDegree ≤ 1) (hq : q.natDegree ≤ 1)
    (h0 : p.eval 0 = q.eval 0) (h1 : p.eval 1 = q.eval 1) : p = q := by
  have h : Switch.affineEquiv ⟨p, hp⟩ = Switch.affineEquiv ⟨q, hq⟩ :=
    Prod.ext h0 h1
  exact congrArg Subtype.val (Switch.affineEquiv.injective h)

private theorem affine_choices {E : Type*} [Field E] {p : Polynomial E}
    (hp : p.natDegree ≤ 1) (h0 : p.eval 0 = 0 ∨ p.eval 0 = 1)
    (h1 : p.eval 1 = 0 ∨ p.eval 1 = 1) :
    p = 0 ∨ p = X ∨ p = 1 - X ∨ p = 1 := by
  rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1
  · exact Or.inl (eq_of_eval01 hp (by simp) (by simpa) (by simpa))
  · exact Or.inr (Or.inl (eq_of_eval01 hp (by simp) (by simpa) (by simpa)))
  · exact Or.inr (Or.inr (Or.inl (eq_of_eval01 hp degree_one_sub (by simpa) (by simpa))))
  · exact Or.inr (Or.inr (Or.inr (eq_of_eval01 hp (by simp) (by simpa) (by simpa))))

private theorem two_ne_zero {E : Type*} [Field E] (h3 : (3 : E) = 0) :
    (2 : E) ≠ 0 := by
  intro h
  have hh : (3 : E) = 2 + 1 := by ring
  rw [h3, h, zero_add] at hh
  exact zero_ne_one hh

private theorem two_ne_one {E : Type*} [Field E] : (2 : E) ≠ 1 := by
  intro h
  apply one_ne_zero (α := E)
  apply add_left_cancel (a := 1)
  simpa only [one_add_one_eq_two, add_zero] using h

private theorem one_sub_two {E : Type*} [Field E] (h3 : (3 : E) = 0) :
    1 - (2 : E) = 2 := by
  calc
    1 - (2 : E) = (2 : E) - 3 := by ring
    (2 : E) - 3 = 2 := by rw [h3, sub_zero]

/-- At cap one the XOR rows fit precisely the two lines shown in the figure. -/
theorem threeRow_xor {E : Type*} [Field E] (h3 : (3 : E) = 0) (p : Polynomial E) :
    (p.natDegree ≤ 1 ∧ (threeRowTable E true).Contains p) ↔ p = X ∨ p = 1 - X := by
  rw [contains_iff]
  constructor
  · rintro ⟨hd, h0, h1, h2⟩
    rcases affine_choices hd h0 h1 with rfl | rfl | rfl | rfl
    · exact (two_ne_zero h3 (by simpa using h2.symm)).elim
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact (two_ne_one (by simpa using h2.symm)).elim
  · rintro (rfl | rfl)
    · simp
    · simpa [one_sub_two h3] using degree_one_sub (E := E)

/-- At cap one the equality rows fit precisely the two constant polynomials. -/
theorem threeRow_equality {E : Type*} [Field E] (h3 : (3 : E) = 0) (p : Polynomial E) :
    (p.natDegree ≤ 1 ∧ (threeRowTable E false).Contains p) ↔ p = 0 ∨ p = 1 := by
  rw [contains_iff]
  constructor
  · rintro ⟨hd, h0, h1, h2⟩
    rcases affine_choices hd h0 h1 with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · simp [two_ne_zero h3, two_ne_one] at h2
    · simp [one_sub_two h3, two_ne_zero h3, two_ne_one] at h2
    · exact Or.inr rfl
  · rintro (rfl | rfl) <;> simp

/-- Over F₃ the strict Johnson cutoff is zero. -/
theorem johnson_three : Plane.johnson (Fintype.card (ZMod 3)) = 0 := by
  rw [ZMod.card]
  decide

/-- Raising the cap to two lets input 00 pass the XOR table over F₃. -/
theorem threeRow_quadratic :
    let p : Polynomial (ZMod 3) := X * (X - 1)
    p.natDegree = 2 ∧ (threeRowTable (ZMod 3) true).Contains p ∧
      p.eval 0 = 0 ∧ p.eval 1 = 0 := by
  dsimp
  rw [contains_iff]
  have hdeg : (X - 1 : Polynomial (ZMod 3)).natDegree = 1 := by
    simpa using natDegree_X_sub_C (1 : ZMod 3)
  have hne : (X - 1 : Polynomial (ZMod 3)) ≠ 0 := by
    intro h
    simp [h] at hdeg
  have hd : (X * (X - 1) : Polynomial (ZMod 3)).natDegree = 2 := by
    rw [natDegree_mul X_ne_zero hne, natDegree_X, hdeg]
  have h2 : (2 : ZMod 3) * (2 - 1) = 2 := by decide
  simp [h2, hd]

/-- The same XOR classification is at the strict cutoff over F₂₇. -/
theorem threeRow_xor_at_cutoff27 (p : Polynomial K27) :
    (p.natDegree ≤ Plane.johnson (Fintype.card K27) ∧ (threeRowTable K27 true).Contains p)
      ↔ p = X ∨ p = 1 - X := by
  have hq : 2 ≤ Fintype.card K27 := by rw [K27.card]; decide
  obtain ⟨hvalid, hmax⟩ := Plane.maximal hq
  have hd := le_antisymm ((strict27 _).1 hvalid) (hmax _ ((strict27 1).2 le_rfl))
  rw [hd]
  exact threeRow_xor K27.three p

#print axioms Andreev.Pictures.threeRow_xor
#print axioms Andreev.Pictures.threeRow_equality
#print axioms Andreev.Pictures.johnson_three
#print axioms Andreev.Pictures.threeRow_quadratic
#print axioms Andreev.Pictures.threeRow_xor_at_cutoff27

end Andreev.Pictures
