import Grid.TripartiteCoding

namespace Grid.Tripartite
open Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def black (x : Word ι) : Finset ι := univ.filter (fun i => x i = true)

def parity (x : Word ι) : Bool := decide ((black x).card % 2 = 1)

def flip (x : Word ι) (i : ι) : Word ι := Function.update x i (!x i)

theorem flip_else (x : Word ι) {i j : ι} (h : j ≠ i) : flip x i j = x j :=
  Function.update_noteq h _ _

theorem flip_same (x : Word ι) (i : ι) : flip x i i = !x i := by
  simp [flip, Function.update]

theorem parity_flip (x : Word ι) (i : ι) : parity (flip x i) = !parity x := by
  have he : black (flip x i) =
      if x i = true then (black x).erase i else insert i (black x) := by
    ext j
    by_cases hj : j = i
    · subst j
      cases h : x i <;> simp [black, flip_same, h]
    · cases h : x i <;> simp [black, flip_else x hj, hj, h]
  have toggle (a b : ℕ) (h : a = b + 1 ∨ b = a + 1) :
      decide (a % 2 = 1) = !(decide (b % 2 = 1)) := by
    by_cases ha : a % 2 = 1
    · have hb : b % 2 ≠ 1 := by omega
      simp [ha, hb]
    · have hb : b % 2 = 1 := by omega
      simp [ha, hb]
  apply toggle
  rw [he]
  by_cases hx : x i = true
  · rw [if_pos hx, card_erase_of_mem (by simp [black, hx])]
    have hc : 0 < (black x).card := card_pos.mpr ⟨i, by simp [black, hx]⟩
    exact Or.inr (by omega)
  · rw [if_neg hx, card_insert_of_not_mem (by simpa [black] using hx)]
    exact Or.inl rfl

abbrev Guarded (ι : Type) := ι ⊕ Bool

def inside (y : Word (Guarded ι)) : Word ι := y ∘ Sum.inl

def frame (x : Word ι) (l r : Bool) : Word (Guarded ι) :=
  Sum.elim x (fun b => if b then r else l)

def solid (x : Word ι) := frame x true true

def special (x : Word ι) := frame x (parity x) (!parity x)

def Hole (P A : Word ι → Prop) (x : Word ι) : Prop := A x ∧ ¬ P x

/-- The two-guard total function of the Gimpel gadget. -/
def total (P A : Word ι → Prop) (y : Word (Guarded ι)) : Prop :=
  (A (inside y) ∧ y (.inr false) = true ∧ y (.inr true) = true) ∨
    (Hole P A (inside y) ∧ y (.inr false) = parity (inside y) ∧
        y (.inr true) = !parity (inside y))

theorem solid_total (P A : Word ι → Prop) (x : Word ι) :
    total P A (solid x) ↔ A x := by
  cases h : parity x <;> simp [total, solid, frame, inside, h]

theorem special_total (P A : Word ι → Prop) (x : Word ι) :
    total P A (special x) ↔ Hole P A x := by
  cases h : parity x <;> simp [total, special, frame, inside, h]

def guardTerm (t : Term ι) : Term (Guarded ι) :=
  Sum.elim t (fun _ => some true)

theorem holds_guardTerm {t : Term ι} {y : Word (Guarded ι)} :
    Holds (guardTerm t) y ↔ Holds t (inside y) ∧ y (.inr false) = true ∧ y (.inr true) = true := by
  constructor
  · intro h
    exact ⟨fun i c hi => h (.inl i) c hi, h (.inr false) true rfl, h (.inr true) true rfl⟩
  · rintro ⟨h, hl, hr⟩ j c hj
    cases j with
    | inl i => exact h i c hj
    | inr b =>
      have e : true = c := Option.some.inj hj
      cases b
      · exact hl.trans e
      · exact hr.trans e

def holeTerm (x : Word ι) : Term (Guarded ι) :=
  Sum.elim (fun i => some (x i)) (fun b => if b = !parity x then some true else none)

theorem holds_holeTerm {x : Word ι} {y : Word (Guarded ι)} :
    Holds (holeTerm x) y ↔ inside y = x ∧ y (.inr (!parity x)) = true := by
  constructor
  · intro h
    exact ⟨funext (fun i => h (.inl i) _ rfl), h (.inr (!parity x)) true (by simp [holeTerm])⟩
  · rintro ⟨h, hp⟩ j c hj
    cases j with
    | inl i =>
      have e : x i = c := Option.some.inj hj
      exact (congrFun h i).trans e
    | inr b =>
      by_cases hb : b = !parity x
      · have e : true = c := by simpa [holeTerm, hb] using hj
        exact (hb.symm ▸ hp).trans e
      · simp [holeTerm, hb] at hj

theorem holeTerm_sound {P A : Word ι → Prop} {x : Word ι} (hx : Hole P A x)
    {y : Word (Guarded ι)} (hy : Holds (holeTerm x) y) : total P A y := by
  obtain ⟨hin, hguard⟩ := holds_holeTerm.mp hy
  unfold total
  rw [hin]
  cases h : parity x with
  | false =>
    have hr : y (.inr true) = true := by simpa [h] using hguard
    cases y (.inr false)
    · exact Or.inr ⟨hx, rfl, by simpa [h] using hr⟩
    · exact Or.inl ⟨hx.1, rfl, hr⟩
  | true =>
    have hl : y (.inr false) = true := by simpa [h] using hguard
    cases hr : y (.inr true)
    · exact Or.inr ⟨hx, hl, by simp [h, hr]⟩
    · exact Or.inl ⟨hx.1, hl, rfl⟩

theorem hole_solid_holds (x : Word ι) : Holds (holeTerm x) (solid x) :=
  holds_holeTerm.mpr ⟨rfl, by simp [solid, frame]⟩

theorem hole_special_holds (x : Word ι) : Holds (holeTerm x) (special x) := by
  apply holds_holeTerm.mpr
  refine ⟨rfl, ?_⟩
  cases h : parity x <;> simp [special, frame, h]

/-- Every term covering a parity-tagged hole fixes the entire input word. -/
theorem special_forces_input {P A : Word ι → Prop} {t : Term (Guarded ι)} {x : Word ι}
    (sound : ∀ y, Holds t y → total P A y) (hs : Holds t (special x)) :
    ∀ i, t (.inl i) = some (x i) := by
  intro i
  cases h : t (.inl i) with
  | some c =>
    have he : x i = c := hs (.inl i) c h
    simp [he]
  | none =>
    have jump : Holds t (frame (flip x i) (parity x) (!parity x)) := by
      intro j c hj
      cases j with
      | inr b => exact hs (.inr b) c hj
      | inl j =>
        by_cases e : j = i
        · subst j
          rw [h] at hj
          contradiction
        · change flip x i j = c
          rw [flip_else x e]
          exact hs (.inl j) c hj
    have impossible := sound _ jump
    cases hp : parity x <;>
      simp [total, frame, inside, parity_flip, hp] at impossible

end Grid.Tripartite
