import PointCases
import StampTime

namespace Andreev.Bit

open DG29.TraceControls

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {F : I → Type} [∀ i, Field (F i)] [∀ i, Algebra Bit (F i)]
  {f : ∀ i, Numbering (F i)} {m s d : I → ℕ} {e : ∀ i, BitFrame (F i) (m i)}
  {num : Numbering Bit}

theorem FrameTime.address (t : FrameTime x f num e) (l : LayoutTime x s d)
    (big : ∀ i, 2 * s i < 2 ^ d i) :
    MapTime x (fun i => pointNumber (s i) (d i)) f
      (fun i => (e i).address (s := s i) (d := d i)) := by
  refine MapTime.build _ l.pointSize t.ops.size ?_
  intro J B _ y r a env arg
  have layout := l.pull r env
  have frame := t.pull r env
  refine layout.pointCases arg
    (fun j p => marks ((f (r j)).rank ((e (r j)).address p)).val) ?_ ?_ ?_
  · intro K g j idx
    have widen : ValueTime (y ∘ g) (fun k => Numbering.fin (2 ^ d (r (g k))))
        (fun k => ⟨(j k).val, by have := big (r (g k)); omega⟩) := idx
    have localLayout := layout.reindex g
    exact (frame.pull g (WordTime.self _)).stamp localLayout (localLayout.rootSite widen)
      true false
  · intro K g a site
    exact (frame.pull g (WordTime.self _)).stamp (layout.reindex g) site false false
  · intro K g j idx
    have widen : ValueTime (y ∘ g) (fun k => Numbering.fin (2 ^ d (r (g k))))
        (fun k => ⟨(j k).val, by have := big (r (g k)); omega⟩) := idx
    have localLayout := layout.reindex g
    exact (frame.pull g (WordTime.self _)).stamp localLayout (localLayout.rootSite widen)
      true true

theorem FrameTime.embed (t : FrameTime x f num e) (l : LayoutTime x s d)
    (big : ∀ i, 2 * s i < 2 ^ d i) (space : ∀ i, d i + 12 ≤ m i) :
    MapTime x (fun i => pointNumber (s i) (d i)) f
      (fun i j => (e i).embed (big i) (space i) j) :=
  t.address l big

#print axioms FrameTime.address
#print axioms FrameTime.embed

end Andreev.Bit
