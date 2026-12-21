import AvailableTime
import PairCorrect

namespace Andreev.Bit

open Andreev.Two

universe u

variable {I : Type u} {A : Type} [Fintype A] {x : I → List A}
  {F K V : I → Type} [∀ i, Field (F i)] [∀ i, Field (K i)]
  [∀ i, Algebra (F i) (K i)] [∀ i, Fintype (F i)] [∀ i, Fintype (K i)]
  [∀ i, DecidableEq (K i)] [∀ i, Fintype (V i)]
  {f : ∀ i, Numbering (F i)} {k : ∀ i, Numbering (K i)} {e : ∀ i, Numbering (V i)}
  {q : ∀ i, SquareField (F i) (K i)} {r : ∀ i, V i → Reflection (F i)}

theorem QuadraticTime.pairs (h : QuadraticTime x f k q) (size : SizeTime x e)
    (hr : ReflectionList x e f r)
    (room : ∀ i, 2 * Fintype.card (V i) + 2 ≤ Fintype.card (F i)) :
    ∃ t : ∀ i, V i → K i, MapTime x e k t ∧
      (∀ i a, t i a ∈ (q i).pool (r i a)) ∧ ∀ i, Function.Injective (fun p : V i × Bool =>
        if p.2 then (q i).σ (t i p.1) else t i p.1) := by
  let g i := (q i).pairState (r i) (e i) (k i) (room i)
  have spec i := (q i).pair_correct (r i) (e i) (k i) (room i)
  refine ⟨fun i => g i (e i).size, ?_, fun i => (spec i).1, fun i => (spec i).2⟩
  refine MapTime.fold size h.ext.size (n := fun i => (e i).size) size g ?_ ?_
  · refine MapTime.build _ size h.ext.size ?_
    intro J B _ y s a env _
    exact (h.ext.pull s env).zero
  intro J B _ y s j env index old
  have sz := size.pull s env
  have kt := h.ext.size.pull s env
  have point := (h.pull s env).nextPoint sz (hr.pull s env) (fun u => room (s u))
    (j := j) index old
  refine MapTime.build _ sz kt ?_
  intro W C _ z w a top ha
  have rank : WordTime z (fun l => marks (((e (s (w l))).rank (a l)).val)) := ha
  have matchIndex := rank.equal (top.trans (index.reindex w))
  have prior := (old.pull w top).apply (kt.pull w top) ha
  refine WordTime.congr (ValueTime.cond matchIndex (point.pull w top) prior) (fun _ => rfl) ?_
  intro l
  simp only [g, SquareField.pairState, dif_pos (j (w l)).isLt, decide_eq_true_eq]

#print axioms QuadraticTime.pairs

end Andreev.Bit
