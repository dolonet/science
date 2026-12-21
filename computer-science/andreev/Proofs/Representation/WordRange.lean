import WordMultiply
import WordCases

namespace Andreev.Bit

open Polynomial

private theorem length_bind_le {C B : Type} (f : C → List B) (m : ℕ)
    (bound : ∀ i, (f i).length ≤ m) (l : List C) :
    (l.bind f).length ≤ l.length * m := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simpa only [List.cons_bind, List.length_append, List.length_cons, Nat.succ_mul, Nat.add_comm]
      using Nat.add_le_add (bound i) ih

private theorem drop_finRange_cons {n : ℕ} (i : Fin n) :
    (List.finRange n).drop i.val = i :: (List.finRange n).drop (i.val + 1) := by
  have hi : i.val < (List.finRange n).length := by simp
  have head : (List.finRange n).get ⟨i.val, hi⟩ = i := by
    rw [List.get_finRange]
  simpa only [head] using (List.cons_get_drop_succ (n := ⟨i.val, hi⟩)).symm

variable {I : Type*} {A B : Type} [Fintype A] [Fintype B]
  {x : I → List A} {n : I → ℕ}

private theorem WordTime.rangeBindOrdered (descending : Bool) (f : ∀ t, Fin (n t) → List B)
    (count : WordTime x (fun t => marks (n t)))
    (elem : WordTime
      (fun k : (t : I) × Fin (n t) => wordPair (x k.1) (marks k.2.val))
      (fun k => f k.1 k.2)) :
    WordTime x (fun t =>
      (if descending then (List.finRange (n t)).reverse else List.finRange (n t)).bind (f t)) := by
  obtain ⟨p, hp⟩ := count.size
  obtain ⟨q, hq⟩ := elem.size
  simp only [marks_length] at hp
  let indices (t : I) (j : ℕ) := (List.finRange (n t)).drop j
  let ordered (t : I) (j : ℕ) := if descending then (indices t j).reverse else indices t j
  let v (t : I) (j : ℕ) := (ordered t j).bind (f t)
  have bound (t : I) (i : Fin (n t)) :
      (f t i).length ≤ (q.comp (X + p)).eval (x t).length := by
    have output := hq ⟨t, i⟩
    simp only [wordPair_length, marks_length] at output
    rw [eval_comp, eval_add, eval_X]
    exact output.trans (poly_eval_mono q
      (Nat.add_le_add_left (i.isLt.le.trans (hp t)) _))
  suffices run : WordTime x (fun t => v t 0) by
    simpa only [v, ordered, indices, List.drop_zero] using run
  refine WordTime.countdown v (p * q.comp (X + p)) count ?_ ?_ ?_
  · refine (WordTime.fixed x []).congr (fun _ => rfl) ?_
    intro t
    have h : indices t (n t) = [] :=
      List.drop_eq_nil_of_le (by rw [List.length_finRange])
    cases descending <;> simp [v, ordered, h]
  · intro t j _
    have hlen : (ordered t j).length = n t - j := by
      cases descending <;> simp [ordered, indices]
    rw [eval_mul]
    exact (length_bind_le (f t) _ (bound t) _).trans
      (Nat.mul_le_mul_right _ (hlen.le.trans ((Nat.sub_le _ _).trans (hp t))))
  · let tick := fun k : (t : I) × Fin (n t) => k.2.val + 1
    let env := fun k : (t : I) × Fin (n t) => x k.1
    let value := fun k : (t : I) × Fin (n t) => v k.1 (tick k)
    have tail := (WordTime.ticks tick env value).trans (WordTime.tail _)
    have index : WordTime (fun k => counted (tick k) (env k) (value k))
        (fun k => marks k.2.val) := by
      refine tail.congr (fun _ => rfl) ?_
      intro k
      simp only [tick, marks_succ, List.tail_cons]
    have block := ((WordTime.env tick env value).pair index).trans elem
    have acc := WordTime.acc tick env value
    have split (t : I) (i : Fin (n t)) : indices t i.val = i :: indices t (i.val + 1) :=
      drop_finRange_cons i
    cases descending
    · refine (block.append acc).congr (fun _ => rfl) ?_
      intro k
      simp only [value, tick, v, ordered, Bool.false_eq_true, if_false]
      rw [split k.1 k.2, List.cons_bind]
    · refine (acc.append block).congr (fun _ => rfl) ?_
      intro k
      simp only [value, tick, v, ordered, if_true]
      rw [split k.1 k.2, List.reverse_cons, List.append_bind]
      simp

/-- Concatenate the outputs in increasing order of their computed index range. -/
theorem WordTime.rangeBind (f : ∀ t, Fin (n t) → List B)
    (count : WordTime x (fun t => marks (n t)))
    (elem : WordTime
      (fun k : (t : I) × Fin (n t) => wordPair (x k.1) (marks k.2.val))
      (fun k => f k.1 k.2)) :
    WordTime x (fun t => (List.finRange (n t)).bind (f t)) :=
  WordTime.rangeBindOrdered false f count elem

/-- Concatenate the outputs in decreasing index order, preserving each block. -/
theorem WordTime.revRangeBind (f : ∀ t, Fin (n t) → List B)
    (count : WordTime x (fun t => marks (n t)))
    (elem : WordTime
      (fun k : (t : I) × Fin (n t) => wordPair (x k.1) (marks k.2.val))
      (fun k => f k.1 k.2)) :
    WordTime x (fun t => (List.finRange (n t)).reverse.bind (f t)) :=
  WordTime.rangeBindOrdered true f count elem

#print axioms WordTime.rangeBind
#print axioms WordTime.revRangeBind

end Andreev.Bit
