import CorrectionTime
import TableFold

namespace Andreev.Bit

open Matrix

universe u

variable {I : Type u} {A : Type} [Fintype A] {x : I → List A}
  {R C K : I → Type} {e : ∀ i, Numbering (R i)} {f : ∀ i, Numbering (C i)}
  {k : ∀ i, Numbering (K i)}
  {M : ∀ i, Matrix (R i) (C i) (K i)} {L : ∀ i, Matrix (C i) (R i) (K i)}
  [∀ i, Field (K i)] [∀ i, Fintype (R i)] [∀ i, Fintype (C i)]

theorem MatrixTime.step (h : MatrixTime x e f k M) (l : MatrixTime x f e k L)
    (rows : SizeTime x e) (cols : SizeTime x f) (field : FieldTime x k)
    {c : ∀ i, C i} (hc : ValueTime x f c) :
    MatrixTime x f e k (fun i => pivotStep (e i) (M i) (L i) (c i)) := by
  let p := fun i r => residual (M i) (L i) (fun j => M i j (c i)) r ≠ 0
  have res := h.residualTime l rows cols field (h.col rows cols field.size hc)
  have test : TestTime x e p := by
    refine TestTime.build _ rows ?_
    intro J B _ y s v env arg
    have t := field.pull s env
    exact (((res.pull s env).apply t.size arg).eq t.zero).truthNot
  refine (test.any rows).truthCases ?_ ?_
  · let J := {i // ∃ r, p i r}
    let s : J → I := Subtype.val
    have env := WordTime.self (fun j => x (s j))
    have hj := h.pull s env
    have r := (test.pull s env).first (rows.pull s env) (fun j => j.property)
    have time := hj.correctionTime (l.pull s env) (rows.pull s env) (cols.pull s env)
      (field.pull s env) (hc.pull s env) r
    have eq (j : J) : pivotStep (e (s j)) (M (s j)) (L (s j)) (c (s j)) =
        correction (M (s j)) (L (s j)) (c (s j)) ((e (s j)).first (p (s j)) j.property) := by
      unfold pivotStep
      exact dif_pos j.property
    unfold MatrixTime MapTime at time
    exact time.congr (fun _ => rfl) (fun j => by simp only [s,
      show pivotStep (e j.val) (M j.val) (L j.val) (c j.val) = _ from eq j])
  · let J := {i // ¬∃ r, p i r}
    have eq (j : J) : pivotStep (e j.val) (M j.val) (L j.val) (c j.val) = L j.val := by
      unfold pivotStep
      exact dif_neg j.property
    unfold MatrixTime MapTime at l
    exact (l.reindex Subtype.val).congr (fun _ => rfl) (fun j => by simp only [eq j])

theorem MatrixTime.pivot (h : MatrixTime x e f k M)
    (rows : SizeTime x e) (cols : SizeTime x f) (field : FieldTime x k) :
    MatrixTime x f e k (fun i => pivotMatrix (e i) (f i) (M i)) := by
  let v := fun i n => pivotRun (e i) (f i) (M i) n
  have init : MatrixTime x f e k (fun i => v i 0) := by
    simp only [v,pivotRun]
    refine MatrixTime.build _ cols rows field.size ?_
    intro J B _ y s a b env _ _
    exact (field.pull s env).zero
  refine MapTime.fold (cols.prod rows) field.size cols
    (fun i n z => v i n z.1 z.2) init ?_
  intro J B _ y s j env idx acc
  have prev : MatrixTime y (fun a => f (s a)) (fun a => e (s a)) (fun a => k (s a))
      (fun a => v (s a) (j a).val) := acc
  have hc : ValueTime y (fun a => f (s a)) (fun a => (f (s a)).elem (j a)) :=
    idx.congr (fun _ => rfl) (fun a => by simp [Numbering.rank])
  have step := (h.pull s env).step prev (rows.pull s env) (cols.pull s env)
    (field.pull s env) hc
  unfold MatrixTime MapTime at step
  refine step.congr (fun _ => rfl) ?_
  intro a
  have heq : v (s a) ((j a).val + 1) = pivotStep (e (s a)) (M (s a))
      (v (s a) (j a).val) ((f (s a)).elem (j a)) := by
    dsimp only [v]
    rw [pivotRun, dif_pos (j a).isLt]
  simp only [heq]

#print axioms MatrixTime.step
#print axioms MatrixTime.pivot

end Andreev.Bit
