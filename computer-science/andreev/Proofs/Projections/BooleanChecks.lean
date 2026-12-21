import FormulaRename

namespace Andreev.VNP

open DG285.HCVerifier

variable {X I : Type} {u : X → I → Bool} {s t : ℕ} {p q : X → Prop}

theorem Checks.mono (h : Checks u s p) (e : s ≤ t) : Checks u t p := by
  obtain ⟨f, bound, eval⟩ := h
  exact ⟨f, bound.trans e, eval⟩

theorem Checks.congr (h : Checks u s p) (e : ∀ x, p x ↔ q x) : Checks u s q := by
  obtain ⟨f, bound, eval⟩ := h
  exact ⟨f, bound, fun x => (eval x).trans (e x)⟩

theorem Checks.bit (i : I) : Checks u 0 (fun x => u x i = true) :=
  ⟨.ref i, Nat.le_refl _, fun _ => Iff.rfl⟩

theorem Checks.const (b : Prop) : Checks u 1 (fun _ => b) := by
  classical
  exact ⟨.const (decide b), Nat.le_refl _, fun _ => decide_eq_true_iff b⟩

theorem Checks.not (h : Checks u s p) : Checks u (s + 1) (fun x => ¬ p x) := by
  obtain ⟨f, bound, eval⟩ := h
  refine ⟨.neg f, Nat.add_le_add_right bound 1, fun x => ?_⟩
  simp [Formula.eval, ← eval x]

theorem Checks.and (h : Checks u s p) (k : Checks u t q) :
    Checks u (s + t + 1) (fun x => p x ∧ q x) := by
  obtain ⟨f, hf, ep⟩ := h
  obtain ⟨g, hg, eq⟩ := k
  refine ⟨.and f g, Nat.add_le_add_right (Nat.add_le_add hf hg) 1, fun x => ?_⟩
  simp only [Formula.eval, Bool.and_eq_true, ep x, eq x]

theorem Checks.or (h : Checks u s p) (k : Checks u t q) :
    Checks u (s + t + 1) (fun x => p x ∨ q x) := by
  obtain ⟨f, hf, ep⟩ := h
  obtain ⟨g, hg, eq⟩ := k
  refine ⟨.or f g, Nat.add_le_add_right (Nat.add_le_add hf hg) 1, fun x => ?_⟩
  simp only [Formula.eval, Bool.or_eq_true, ep x, eq x]

theorem Checks.all {A : Type} [Fintype A] {f : X → A → Prop}
    (h : ∀ a, Checks u s (fun x => f x a)) :
    Checks u (1 + Fintype.card A * (s + 1)) (fun x => ∀ a, f x a) := by
  classical
  choose form bound eval using h
  let e := Fintype.equivFin A
  refine ⟨Formula.all _ (form ∘ e.symm), Formula.gates_all_le _ _ _ (fun i => bound (e.symm i)), ?_⟩
  intro x
  simp only [Formula.eval_all, Function.comp_apply, eval]
  exact e.symm.forall_congr_left

theorem Checks.any {A : Type} [Fintype A] {f : X → A → Prop}
    (h : ∀ a, Checks u s (fun x => f x a)) :
    Checks u (1 + Fintype.card A * (s + 1)) (fun x => ∃ a, f x a) := by
  classical
  choose form bound eval using h
  let e := Fintype.equivFin A
  refine ⟨Formula.any _ (form ∘ e.symm), Formula.gates_any_le _ _ _ (fun i => bound (e.symm i)), ?_⟩
  intro x
  simp only [Formula.eval_any, Function.comp_apply, eval]
  exact e.exists_congr_left.symm

#print axioms Checks.mono
#print axioms Checks.congr
#print axioms Checks.bit
#print axioms Checks.const
#print axioms Checks.not
#print axioms Checks.and
#print axioms Checks.or
#print axioms Checks.all
#print axioms Checks.any

end Andreev.VNP
