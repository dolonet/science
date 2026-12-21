import SiteTime

namespace Andreev.Bit

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {s d : I → ℕ} {a : ∀ i, PackSite (d i)} {r : ∀ i, SiteRecord (d i)}
  {y : ∀ i, SiteView (d i)}

private theorem boolSize : SizeTime x (fun _ => Numbering.bool) :=
  WordTime.fixed x _

private theorem fixedBool (b : Bool) : ValueTime x (fun _ => Numbering.bool) (fun _ => b) :=
  WordTime.fixed x _

private theorem panelPairSize (l : LayoutTime x s d) :
    SizeTime x (fun i => Numbering.bool.prod (signalNumber (d i))) :=
  boolSize.prod l.signalSize

private theorem panelPair (l : LayoutTime x s d) {b : ∀ i, Lane (d i)}
    (arg : ValueTime x (fun i => laneNumber (d i)) b) (bit flag : Bool) :
    ValueTime x (fun i => Numbering.bool.prod (signalNumber (d i)))
      (fun i => (bit, (b i).place, flag)) :=
  (fixedBool bit).pair ((arg.place l.depth l.width).pair (fixedBool flag) boolSize) l.signalSize

theorem SiteTime.input (t : SiteTime x s d a r y) :
    WordTime x (fun i => [localInput (y i)]) := by
  have zero : ValueTime x (fun _ => Numbering.fin 1) (fun _ => 0) := WordTime.fixed x _
  exact (t.view.apply boolSize (ValueTime.inr (panelPairSize t.layout) zero.inl)).toSymbol

theorem SiteTime.op (t : SiteTime x s d a r y) (u v : Bool) :
    WordTime x (fun i => [localOp (y i) u v]) := by
  have one : SizeTime x (fun _ => Numbering.fin 1) := WordTime.fixed x _
  have pair := panelPairSize t.layout
  have bits := (fixedBool (x := x) u).pair (fixedBool v) boolSize
  exact (t.view.apply boolSize
    (ValueTime.inr pair (ValueTime.inr one (ValueTime.inr pair bits)))).toSymbol

private theorem SiteTime.codeDigit (t : SiteTime x s d a r y) {b : ∀ i, Lane (d i)}
    (arg : ValueTime x (fun i => laneNumber (d i)) b) (high flag : Bool) :
    ValueTime x (fun _ => Numbering.bool)
      (fun i => y i (.inr (.inr (.inl (high, (b i).place, flag))))) := by
  have one : SizeTime x (fun _ => Numbering.fin 1) := WordTime.fixed x _
  exact t.view.apply boolSize
    (ValueTime.inr (panelPairSize t.layout) (ValueTime.inr one
      (panelPair t.layout arg high flag).inl))

theorem SiteTime.code (t : SiteTime x s d a r y) {b : ∀ i, Lane (d i)}
    (arg : ValueTime x (fun i => laneNumber (d i)) b) (flag : Bool) :
    ValueTime x (fun _ => Numbering.fin 4) (fun i => localCode (y i) (b i) flag) := by
  refine ((t.codeDigit arg true flag).pair (t.codeDigit arg false flag) boolSize).congr
    (fun _ => rfl) ?_
  intro i
  let lo := y i (.inr (.inr (.inl (false, (b i).place, flag))))
  let hi := y i (.inr (.inr (.inl (true, (b i).place, flag))))
  change marks (((Numbering.bool.prod Numbering.bool).rank (hi, lo)).val) =
    marks (readCode lo hi).val
  generalize lo = low
  generalize hi = high
  cases low <;> cases high <;> rfl

theorem SiteTime.childBit (t : SiteTime x s d a r y) {b : ∀ i, Lane (d i)}
    (arg : ValueTime x (fun i => laneNumber (d i)) b) (color flag : Bool) :
    WordTime x (fun i => [y i (.inl (color, (b i).place, flag))]) :=
  (t.view.apply boolSize (panelPair t.layout arg color flag).inl).toSymbol

#print axioms Andreev.Bit.SiteTime.input
#print axioms Andreev.Bit.SiteTime.op
#print axioms Andreev.Bit.SiteTime.code
#print axioms Andreev.Bit.SiteTime.childBit

end Andreev.Bit
