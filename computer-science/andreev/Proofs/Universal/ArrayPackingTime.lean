import ArrayRuleTime
import ArrayPass

namespace Andreev.Bit

open DG29.TraceControls

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {F : I → Type} [∀ i, Field (F i)] [∀ i, Algebra Bit (F i)]
  {f : ∀ i, Numbering (F i)} {m s d : I → ℕ} {e : ∀ i, BitFrame (F i) (m i)}
  {num : Numbering Bit} {z : ∀ i, Records (d i)} {v : ∀ i, Fin (s i) → Bool}

/-- Tabulate the input bits, packed block records, and zero check entries. -/
theorem FrameTime.packArray (t : FrameTime x f num e) (l : LayoutTime x s d)
    (input : TestTime x (fun i => Numbering.fin (s i)) (fun i j => v i j = true))
    (zt : RecordsTime x d z) :
    MapTime x (fun i => pointNumber (s i) (d i)) f
      (fun i => (e i).packArray (v i) (z i)) := by
  refine MapTime.build _ l.pointSize t.ops.size ?_
  intro J B _ y r p env arg
  have layout := l.pull r env
  have frame := t.pull r env
  have inputs := input.pull r env
  have records := zt.pull r env
  refine layout.pointCases arg
    (fun j q => marks ((f (r j)).rank ((e (r j)).packArray (v (r j)) (z (r j)) q)).val)
    ?_ ?_ ?_
  · intro K g j idx
    have self := WordTime.self (y ∘ g)
    have ops := frame.ops.pull g self
    have bits := (inputs.pull g self).toMap (layout.reindex g).bound
    exact ValueTime.cond ((bits.apply (WordTime.fixed _ _) idx).toSymbol) ops.one ops.zero
  · intro K g a site
    have self := WordTime.self (y ∘ g)
    have localLayout := layout.reindex g
    have localFrame := frame.pull g self
    have localRecords := records.pull g self
    have table : MapTime (y ∘ g) (fun k => signalNumber (d (r (g k))))
        (fun _ => Numbering.bool) (fun k q => z (r (g k)) (a k) q.1 q.2) := by
      refine TestTime.toMap ?_ localLayout.signalSize
      refine TestTime.build _ localLayout.signalSize ?_
      intro L C _ w h q env' entry
      exact (TestTime.pull localRecords h env').apply
        ((site.pull h env').pair entry (localLayout.signalSize.pull h env'))
    exact localFrame.ops.recordField localFrame.alpha localLayout table
  · intro K g _ _
    exact frame.ops.zero.reindex g

end Andreev.Bit

#print axioms Andreev.Bit.FrameTime.packArray
