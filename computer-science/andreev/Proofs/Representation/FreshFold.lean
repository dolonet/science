import RoutePredicate
import FreshTime
import RankTime

namespace Andreev.Bit

open FiniteDimensional

universe u

variable {I : Type u} {A : Type} [Fintype A] {x : I → List A}
  {R C K B : I → Type} {e : ∀ i, Numbering (R i)} {f : ∀ i, Numbering (C i)}
  {k : ∀ i, Numbering (K i)} {M : ∀ i, Matrix (R i) (C i) (K i)}
  [∀ i, Field (K i)] [∀ i, Fintype (R i)] [∀ i, Fintype (C i)]
  {den : ∀ i, C i → B i} {n : I → ℕ}

theorem MatrixTime.freshFold (h : MatrixTime x e f k M)
    (rows : SizeTime x e) (cols : SizeTime x f) (field : FieldTime x k)
    (same : TestTime x (fun i => (f i).prod (f i)) (fun i a => den i a.1 = den i a.2))
    (count : WordTime x (fun i => marks (n i))) (s : ∀ i, ℕ → C i → Prop)
    (start : ∀ i a, ¬s i 0 a)
    (step : ∀ i j, j < n i →
      let P := freshColumn (K i) (den i) (fun c r => M i r c) (s i j)
      ∃ ex : ∃ a, P a, ∀ a, s i (j+1) a ↔ s i j a ∨ a = (f i).first P ex) :
    TestTime x f (fun i => s i (n i)) := by
  refine TestTime.fold cols count s ?_ ?_
  · refine TestTime.build _ cols ?_
    intro J G _ w r a _ _
    refine (WordTime.fixed w [false]).congr (fun _ => rfl) ?_
    intro j
    simp [start, truthBit]
  · intro J G _ w r t env _ old
    have size := cols.pull r env
    have ok := (h.pull r env).fresh (den := fun j => den (r j))
      (rows.pull r env) size (field.pull r env) (same.pull r env) old
    choose ex update using fun j => step (r j) (t j).val (t j).isLt
    have next := ok.first size ex
    refine TestTime.build _ size ?_
    intro L D _ y g a input ha
    refine (((old.pull g input).apply ha).truthOr (ha.eq (next.pull g input))).congr
      (fun _ => rfl) ?_
    intro l
    exact congrArg (fun p => [truthBit p]) (propext (update (g l) (a l)).symm)

#print axioms MatrixTime.freshFold

end Andreev.Bit
