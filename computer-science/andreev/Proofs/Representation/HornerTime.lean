import PresentedReadout

namespace Andreev.Bit

open Andreev.Projection (BoundedPolynomial)
open DG285.Membership (transcript transcript_horner transcript_eval)

/-- Evaluate a degree-bounded polynomial from its unary coefficient tape and
explicit field-operation tables, using one countdown step per coefficient. -/
theorem WordTime.hornerEval {I : Type*} {A : Type} [Fintype A]
    {x : I → List A} {q k : I → ℕ} {K : I → Type} [∀ t, Field (K t)]
    (e : ∀ t, Fin (q t) ≃ K t) (f : ∀ t, BoundedPolynomial (K t) (k t))
    (u : ∀ t, K t)
    (width : WordTime x (fun t => marks (q t)))
    (degree : WordTime x (fun t => marks (k t)))
    (zero : WordTime x (fun t => marks ((e t).symm 0).val))
    (addTable : WordTime x (fun t => numericTable (opValues (e t) (· + ·))))
    (mulTable : WordTime x (fun t => numericTable (opValues (e t) (· * ·))))
    (coefficients : WordTime x (fun t => bitTape (e t) (f t)))
    (point : WordTime x (fun t => marks ((e t).symm (u t)).val)) :
    WordTime x (fun t => marks ((e t).symm ((f t).val.eval (u t))).val) := by
  let acc (t : I) (j : Fin (k t + 2)) := transcript (f t) (.inr (u t, j))
  let stateIndex (t : I) (j : ℕ) :=
    (e t).symm (acc t ⟨min j (k t + 1), Nat.lt_succ_of_le (min_le_right ..)⟩)
  let state (t : I) (j : ℕ) := marks (stateIndex t j).val
  have atSlot (t : I) (j : Fin (k t + 2)) :
      state t j.val = marks ((e t).symm (acc t j)).val :=
    congrArg (fun i => marks ((e t).symm (acc t i)).val)
      (Fin.ext (min_eq_left (Nat.le_of_lt_succ j.isLt)))
  have init : WordTime x (fun t => state t (k t + 1)) := by
    refine zero.congr (fun _ => rfl) ?_
    intro t
    have atLast := atSlot t (Fin.last (k t + 1))
    rw [Fin.val_last] at atLast
    rw [atLast]
    rw [show acc t (Fin.last (k t + 1)) = 0 from (transcript_horner (f t)).1 (u t)]
  obtain ⟨bound, hbound⟩ := width.size
  have size (t : I) (j : ℕ) (_ : j ≤ k t + 1) :
      (state t j).length ≤ bound.eval (x t).length := by
    rw [show (state t j).length = (stateIndex t j).val from marks_length _]
    exact (stateIndex t j).isLt.le.trans (by simpa only [marks_length] using hbound t)
  refine (WordTime.countdown state bound (degree.add (WordTime.fixed x (marks 1)))
    init size ?_).congr (fun _ => rfl) ?_
  · let J := (t : I) × Fin (k t + 1)
    let remaining (j : J) := j.2.val + 1
    let env (j : J) := x j.1
    let payload (j : J) := state j.1 (remaining j)
    let input (j : J) := counted (remaining j) (env j) (payload j)
    have readEnv := WordTime.env remaining env payload
    have readWidth := readEnv.trans (width.reindex Sigma.fst)
    have readIndex : WordTime input (fun j => marks j.2.val) := by
      refine ((WordTime.ticks remaining env payload).trans (WordTime.tail _)).congr
        (fun _ => rfl) ?_
      intro j
      rw [show remaining j = j.2.val + 1 from rfl, marks_succ]
      rfl
    let coeff (j : J) (i : Fin (k j.1 + 1)) := (e j.1).symm ((f j.1).val.coeff i.val)
    have readTape : WordTime input (fun j => numericTable (coeff j)) := by
      refine (readEnv.trans (coefficients.reindex Sigma.fst)).congr (fun _ => rfl) ?_
      intro j
      rfl
    have readCoeff := WordTime.arrayEntry coeff (fun j => j.2) readTape readWidth readIndex
    let accIndex (j : J) := (e j.1).symm (acc j.1 j.2.succ)
    let pointIndex (j : J) := (e j.1).symm (u j.1)
    have readAcc : WordTime input (fun j => marks (accIndex j).val) :=
      (WordTime.acc remaining env payload).congr (fun _ => rfl) (fun j => atSlot j.1 j.2.succ)
    let product (j : J) := (e j.1).symm (u j.1 * acc j.1 j.2.succ)
    have readProduct : WordTime input (fun j => marks (product j).val) := by
      simpa only [product, pointIndex, accIndex, Equiv.apply_symm_apply] using
        (WordTime.opEntry (fun j : J => e j.1) (fun _ => (· * ·)) pointIndex accIndex
          readWidth (readEnv.trans (mulTable.reindex Sigma.fst))
          (readEnv.trans (point.reindex Sigma.fst)) readAcc)
    refine (WordTime.opEntry (fun j : J => e j.1) (fun _ => (· + ·))
      (fun j => coeff j j.2) product readWidth (readEnv.trans (addTable.reindex Sigma.fst))
      readCoeff readProduct).congr (fun _ => rfl) ?_
    intro j
    have atCurrent := atSlot j.1 j.2.castSucc
    rw [Fin.coe_castSucc] at atCurrent
    rw [atCurrent]
    have step : acc j.1 j.2.castSucc = (f j.1).val.coeff j.2.val + u j.1 * acc j.1 j.2.succ :=
      (transcript_horner (f j.1)).2 (u j.1) j.2
    simp only [step, coeff, product, Equiv.apply_symm_apply]
  · intro t
    have atZero := atSlot t 0
    rw [Fin.val_zero] at atZero
    rw [atZero]
    exact congrArg (fun a => marks ((e t).symm a).val) (transcript_eval (f t) (u t))

#print axioms WordTime.hornerEval

end Andreev.Bit
