import FrameTime
import ReflectionList

namespace Andreev.Bit

open DG29.TraceControls

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {F : I → Type} [∀ i, Field (F i)] [∀ i, Algebra Bit (F i)]
  {f : ∀ i, Numbering (F i)} {m s d : I → ℕ} {e : ∀ i, BitFrame (F i) (m i)}
  {num : Numbering Bit}

open Andreev.Two Andreev.Two.Affine

theorem FrameTime.translate (t : FrameTime x f num e) (l : LayoutTime x s d)
    (wide : ∀ i, 2 ≤ m i) :
    ReflectionList x (fun _ => Numbering.bool) f (fun i => (e i).translate (d i)) := by
  refine ReflectionList.build _ (WordTime.fixed x (marks 2)) t.ops.size ?_
  intro J B _ y r b env hb
  have ops := t.ops.pull r env
  have depth := env.trans (l.depth.reindex r)
  have last := ops.pow (t.alpha.pull r env) (depth.add (WordTime.fixed y (marks 7)))
  have first := ops.pow (t.alpha.pull r env) (depth.add (WordTime.fixed y (marks 6)))
  refine ⟨(ops.neg ops.one).congr (fun _ => rfl) ?_,
    (ValueTime.cond hb.toSymbol last first).congr (fun _ => rfl) ?_,
    ops.zero.congr (fun _ => rfl) ?_⟩
  all_goals
    intro j
    have nz := (e (r j)).alpha_ne_zero (wide (r j))
    cases h : b j <;> simp [BitFrame.translate, slide, pow_ne_zero _ nz, h]

#print axioms FrameTime.translate

end Andreev.Bit
