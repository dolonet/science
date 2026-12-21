import FormulaRename

namespace Andreev.VNP

open DG285.HCVerifier
open scoped Classical

variable {X Y I J V R : Type} [Field R] {u : X → I → Bool} {v : Y → J → Bool}
  {s t : ℕ} {p : X → Prop} {g : X → MvPolynomial V R}

theorem Checks.pull (h : Checks u s p) (e : Y → X) (r : I → J)
    (hr : ∀ y i, v y (r i) = u (e y) i) : Checks v s (fun y => p (e y)) := by
  obtain ⟨f, sz, ef⟩ := h
  refine ⟨renameBits r f, by simpa, fun y => ?_⟩
  rw [eval_rename, show v y ∘ r = u (e y) from funext (hr y)]
  exact ef _

theorem HasSum.pull (h : HasSum u s g) (e : Y → X) (r : I → J)
    (hr : ∀ y i, v y (r i) = u (e y) i) : HasSum v s (fun y => g (e y)) := by
  obtain ⟨Z, hz, f, a, sz, ha, ef⟩ := h
  refine ⟨Z, hz, renameBits (Sum.map r id) f, a, by simpa, ha, fun y => ?_⟩
  have he (z : Z → Bool) : Sum.elim (v y) z ∘ Sum.map r id = Sum.elim (u (e y)) z := by
    funext j
    cases j with
    | inl i => exact hr y i
    | inr _ => rfl
  simp only [eval_rename, he]
  exact ef _

theorem HasSum.congr {g' : X → MvPolynomial V R} (h : HasSum u s g) (he : ∀ x, g x = g' x) :
    HasSum u s g' := by rwa [← show g = g' from funext he]

theorem HasSum.guard (h : HasSum u s g) (hp : Checks u t p) :
    HasSum u (s+t+1) (fun x => if p x then g x else 0) := by
  obtain ⟨Z, hz, f, a, sz, ha, ef⟩ := h
  obtain ⟨b, sb, eb⟩ := hp
  refine ⟨Z, hz, .and f (renameBits Sum.inl b), a, ?_, ha, fun x => ?_⟩
  · simp only [Formula.gates, gates_rename]
    omega
  · have he (z : Z → Bool) : Sum.elim (u x) z ∘ Sum.inl = u x := rfl
    by_cases h : p x
    · simp only [Formula.eval, Bool.and_eq_true, eval_rename, he, eb, h, and_true, if_true]
      exact ef x
    · simp [Formula.eval, Bool.and_eq_true, he, eb, h]

#print axioms Checks.pull
#print axioms HasSum.pull
#print axioms HasSum.congr
#print axioms HasSum.guard

end Andreev.VNP
