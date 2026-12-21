import FrameTime

namespace Andreev.Bit

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A} {m s d : I → ℕ}

theorem LayoutTime.inputLocations (l : LayoutTime x s d) :
    MapTime x (fun i => Numbering.fin (s i)) (fun i => pointNumber (s i) (d i))
      (fun _ j => .inl j) := by
  refine MapTime.build _ (SizeTime.fin l.bound) l.pointSize ?_
  intro J B _ y r j _env arg
  exact arg.inl

theorem LayoutTime.blockLocations (l : LayoutTime x s d) :
    MapTime x (fun i => siteNumber (d i)) (fun i => pointNumber (s i) (d i))
      (fun i => blockPoint (s i) (d i)) := by
  refine MapTime.build _ l.siteSize l.pointSize ?_
  intro J B _ y r j env arg
  exact ValueTime.inr ((SizeTime.fin l.bound).pull r env) arg.inl

theorem LayoutTime.panelLocations (l : LayoutTime x s d)
    (ms : WordTime x (fun i => marks (m i))) (room : ∀ i, 32 * packSlots (d i) + 5 ≤ m i) :
    MapTime x (fun i => panelCoordNumber (d i))
      (fun i => (pointNumber (s i) (d i)).prod (Numbering.fin (m i)))
      (fun i j => (.inr (panelEmbedding (s i) (room i) j).1,
        (panelEmbedding (s i) (room i) j).2)) := by
  have width := SizeTime.fin ms
  refine MapTime.build _ l.panelCoordSize (l.pointSize.prod width) ?_
  intro J B _ y r j env arg
  have panel := l.panelSize.pull r env
  have site := arg.fst panel
  have bit : ValueTime y (fun k => Numbering.fin (m (r k)))
      (fun k => viewIndex (room (r k)) (j k).2) := arg.snd panel
  exact (ValueTime.inr ((SizeTime.fin l.bound).pull r env) site.inl).pair bit
    (width.pull r env)

#print axioms Andreev.Bit.LayoutTime.inputLocations
#print axioms Andreev.Bit.LayoutTime.blockLocations
#print axioms Andreev.Bit.LayoutTime.panelLocations

end Andreev.Bit
