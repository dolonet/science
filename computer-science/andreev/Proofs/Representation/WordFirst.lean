import FieldVerifier
import TrialTime
import GuardTime
import WordArray
import Mathlib.Data.List.FinRange

namespace Andreev.Bit

private theorem find_map {C E : Type} (g : C → E) (p : E → Bool) (l : List C) :
    (l.map g).find? p = (l.find? (p ∘ g)).map g := by
  induction l with
  | nil => rfl
  | cons c l ih => cases h : p (g c) <;> simp [List.find?_cons, h, ih]

/-- Search over a finite range returns exactly the least satisfying index. -/
theorem firstFin_iff {n : ℕ} {f : Fin n → Bool} {a : Fin n} :
    (List.finRange n).find? f = some a ↔ f a = true ∧ ∀ j, j < a → f j = false := by
  induction n with
  | zero => exact Fin.elim0 a
  | succ n ih =>
    rw [List.finRange_succ_eq_map, List.find?_cons, find_map]
    refine Fin.cases ?_ (fun a => ?_) a
    · cases h : f 0
      · cases hh : (List.finRange n).find? (f ∘ Fin.succ) <;> simp [h, hh, Fin.succ_ne_zero]
      · simp [h]
    · cases h : f 0
      · have tail :
            (List.finRange n).find? (f ∘ Fin.succ) = some a ↔
              f a.succ = true ∧ ∀ j, j < a → f j.succ = false := ih
        have lift :
            ((List.finRange n).find? (f ∘ Fin.succ)).map Fin.succ = some a.succ ↔
              (List.finRange n).find? (f ∘ Fin.succ) = some a := by
          cases (List.finRange n).find? (f ∘ Fin.succ) <;> simp
        rw [lift, tail]
        constructor
        · rintro ⟨hit, before⟩
          refine ⟨hit, fun j => Fin.cases (fun _ => h) (fun k hk => before k ?_) j⟩
          simpa using hk
        · rintro ⟨hit, before⟩
          exact ⟨hit, fun j hj => before j.succ (by simpa using hj)⟩
      · constructor
        · simp [h, Ne.symm (Fin.succ_ne_zero a)]
        · intro ok
          have := ok.2 0 (Fin.succ_pos a)
          simp [h] at this

private def firstStep (found b : Bool) : Bool × List Unit :=
  (found || b, if found || b then [] else [()])

private theorem firstEval_done (bs : List Bool) :
    streamEval true firstStep (fun _ => []) bs = [] := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simpa [streamEval, firstStep] using ih

private theorem firstEval_ofFn {n : ℕ} (f : Fin n → Bool) (a : Fin n)
    (hit : f a = true) (before : ∀ j, j < a → f j = false) :
    streamEval false firstStep (fun _ => []) (List.ofFn f) = marks a.val := by
  induction n with
  | zero => exact Fin.elim0 a
  | succ n ih =>
    rw [List.ofFn_succ]
    revert hit before
    refine Fin.cases ?_ (fun a hit before => ?_) a
    · intro hit _
      simp [streamEval, firstStep, hit, firstEval_done, marks]
    · have h := before 0 (Fin.succ_pos a)
      have rest := ih (fun j => f j.succ) a hit
        (fun j hj => before j.succ (by simpa using hj))
      simp [streamEval, firstStep, h, rest, Fin.val_succ, marks_succ]

variable {I : Type*} {A : Type} [Fintype A]
  {x : I → List A} {n : I → ℕ}

/-- Write the first satisfying index in unary. -/
theorem WordTime.firstFin (f : ∀ t, Fin (n t) → Bool)
    (count : WordTime x (fun t => marks (n t)))
    (elem : WordTime
      (fun k : (t : I) × Fin (n t) => wordPair (x k.1) (marks k.2.val))
      (fun k => [f k.1 k.2]))
    (a : ∀ t, Fin (n t)) (ok : ∀ t, (List.finRange (n t)).find? (f t) = some (a t)) :
    WordTime x (fun t => marks (a t).val) := by
  refine ((WordTime.tabulate f count elem).trans
    (WordTime.stream _ false firstStep (fun _ => []))).congr (fun _ => rfl) ?_
  intro t
  obtain ⟨hit, before⟩ := firstFin_iff.mp (ok t)
  exact firstEval_ofFn (f t) (a t) hit before

#print axioms firstFin_iff
#print axioms WordTime.firstFin

end Andreev.Bit
