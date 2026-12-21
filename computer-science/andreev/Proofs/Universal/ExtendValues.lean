import TraceControlsLinear
import FilterTime
import FieldInverse

namespace Andreev.Bit

open DG29.TraceControls

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {K V : I → Type} [∀ i, Field (K i)] {f : ∀ i, Numbering (K i)}
  {e : ∀ i, Numbering (V i)} {L : ∀ i, Set (V i)}

/-- Evaluate the supplied map on members of the subset and return zero elsewhere. -/
theorem TestTime.zeroExtend (h : TestTime x e (fun i r => r ∈ L i)) (xs : SizeTime x e)
    (field : FieldTime x f) {v : ∀ i, L i → K i}
    (hv : MapTime x (fun i => (e i).subtype (fun r => r ∈ L i)) f v) :
    MapTime x e f (fun i => DG29.TraceControls.zeroExtend (L i) (v i)) := by
  refine MapTime.build _ xs field.size ?_
  intro J B _ y s r env arg
  refine ((h.pull s env).apply arg).truthCases ?_ ?_
  · let T := {j : J // r j ∈ L (s j)}
    let base (j : T) := s j.val
    let member (j : T) : L (base j) := ⟨r j.val, j.property⟩
    have data := env.reindex (fun j : T => j.val)
    have subArg := (h.pull base data).subtype (v := member) (xs.pull base data)
      (arg.reindex (fun j : T => j.val))
    refine ((hv.pull base data).apply (field.size.pull base data) subArg).congr
      (fun _ => rfl) ?_
    intro j
    dsimp only
    rw [zeroExtend_on (v (base j)) (member j)]
  · let s' := fun j : {j : J // r j ∉ L (s j)} => s j.val
    refine (field.pull s' (env.reindex Subtype.val)).zero.congr (fun _ => rfl) ?_
    intro j
    dsimp only
    rw [zeroExtend_off (v (s j.val)) j.property]

#print axioms Andreev.Bit.TestTime.zeroExtend

end Andreev.Bit
