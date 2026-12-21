import LiteralRows

namespace Andreev.Modular

open Andreev.Projection Andreev.Network
open scoped Classical

variable {K : Type} [Field K] {k n : ℕ} {A : (Fin n → Bool) → Prop}

def allow (a : Fin n → Bool → Bool) : Literal n → Bool
  | .inl b => b
  | .inr (i,b) => a i b

theorem literal_read (t : ReadableTable K k A) (a : Fin n → Bool → Bool)
    (f : BoundedPolynomial K k) :
    (∀ x, allow a (literal t (x,f.val.eval x)) = true) ↔
      ∃ h : ∀ x, t.matrix x (f.val.eval x) = true,
        ∀ i, a i ((t.equiv ⟨f,h⟩).val i) = true := by
  constructor
  · intro pass
    have h (x : K) : t.matrix x (f.val.eval x) = true := by
      by_contra he
      have hh := pass x
      simp [literal, he, allow] at hh
    refine ⟨h,fun i => ?_⟩
    have hi := pass (t.address i)
    rw [literal_at t i _ _ (t.reads ⟨f,h⟩ i)] at hi
    exact hi
  · rintro ⟨h,ha⟩ x
    by_cases hi : ∃ i, t.address i = x
    · obtain ⟨i,rfl⟩ := hi
      rw [literal_at t i _ _ (t.reads ⟨f,h⟩ i)]
      exact ha i
    · simp [literal, h, hi, allow]

theorem literal_exists (t : ReadableTable K k A) (z : Fin n → Bool) :
    ExistsGraph K k (fun xy => look z (literal t xy)) ↔ A z := by
  let a := fun i b => decide (z i = b)
  have he (l : Literal n) : look z l = allow a l := by
    rcases l with b|⟨i,b⟩ <;> rfl
  simp only [ExistsGraph, he, literal_read, a, decide_eq_true_eq]
  constructor
  · rintro ⟨f,h,hz⟩
    have hz' : z = (t.equiv ⟨f,h⟩).val := funext hz
    rw [hz']
    exact (t.equiv ⟨f,h⟩).property
  · intro h
    let f := t.equiv.symm ⟨z,h⟩
    refine ⟨f.val,f.property,fun i => ?_⟩
    change z i = (t.equiv f).val i
    rw [show t.equiv f = ⟨z,h⟩ from t.equiv.apply_symm_apply _]

#print axioms literal_read
#print axioms literal_exists

end Andreev.Modular
