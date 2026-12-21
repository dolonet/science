import ExpandCodes
import TapTime
import SumDomain

namespace Andreev.Bit.Compact

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {s d : I → ℕ} {a : ∀ i, PackSite (d i)} {y : ∀ i, Wire (d i) → Bool}
  {bits : ∀ i, Bits (d i)}

private theorem boolTruth (b : Bool) : truthBit (b = true) = b :=
  Bool.eq_iff_iff.mpr (truthBit_iff _)

/-- Decode the view at one site from an arbitrary compact observation word. -/
theorem expand_time (l : LayoutTime x s d)
    (site : ValueTime x (fun i => siteNumber (d i)) a)
    (wire : TestTime x (fun i => wireNumber (d i)) (fun i j => y i j = true)) :
    TestTime x (fun i => panelNumber (d i)) (fun i j => expand (a i) (y i) j = true) := by
  have two : SizeTime x (fun _ => Numbering.bool) := WordTime.fixed x (marks 2)
  have one : SizeTime x (fun _ => Numbering.fin 1) := WordTime.fixed x (marks 1)
  have tail := l.placeSize.prod two
  have pair := two.prod tail
  have top := two.prod two
  refine TestTime.sumDom pair (one.sum (pair.sum top)) ?_ ?_
  · refine TestTime.build _ pair ?_
    intro J B _ w r v env arg
    have key : ValueTime w (fun i => wireNumber (d (r i))) (fun i => .inl (v i)) :=
      arg.inl
    exact (wire.pull r env).apply key
  refine TestTime.sumDom one (pair.sum top) ?_ ?_
  · refine TestTime.build _ one ?_
    intro J B _ w r v env arg
    have key : ValueTime w (fun i => wireNumber (d (r i))) (fun i => .inr (.inl (v i))) :=
      ValueTime.inr (pair.pull r env) arg.inl
    exact (wire.pull r env).apply key
  refine TestTime.sumDom pair top ?_ ?_
  · refine TestTime.build _ pair ?_
    intro J B _ w r v env arg
    have tail' := tail.pull r env
    have two' := two.pull r env
    have rest := arg.snd tail'
    have observed := controlDigit_time (l.pull r env) (site.pull r env) (wire.pull r env)
      (rest.fst two') (arg.fst tail') (rest.snd two')
    exact observed.congr (fun _ => rfl) (fun _ => (congrArg (fun b => [b]) (boolTruth _)).symm)
  · refine TestTime.build _ top ?_
    intro J B _ w r v env arg
    have selector : SizeTime x
        (fun i => (Numbering.fin (packSlots (d i))).prod (Numbering.fin 6)) :=
      (l.depth.div (WordTime.fixed x (marks 64))).add (WordTime.fixed x (marks 1))
        |>.mul (WordTime.fixed x (marks 6))
    have key : ValueTime w (fun i => wireNumber (d (r i)))
        (fun i => .inr (.inr (.inr (v i)))) :=
      ValueTime.inr (pair.pull r env)
        (ValueTime.inr (one.pull r env) (ValueTime.inr (selector.pull r env) arg))
    exact (wire.pull r env).apply key

/-- Apply the local decoding independently at every site. -/
theorem expand_panel_time (l : LayoutTime x s d)
    (wire : TestTime x (fun i => (siteNumber (d i)).prod (wireNumber (d i)))
      (fun i p => bits i p.1 p.2 = true)) :
    TestTime x (fun i => (siteNumber (d i)).prod (panelNumber (d i)))
      (fun i p => expand p.1 (bits i p.1) p.2 = true) := by
  refine TestTime.build _ (l.siteSize.prod l.panelSize) ?_
  intro J B _ w r v env arg
  have l' := l.pull r env
  have site := arg.fst l'.panelSize
  have query := arg.snd l'.panelSize
  have slice : TestTime w (fun j => wireNumber (d (r j)))
      (fun j b => bits (r j) (v j).1 b = true) := by
    refine TestTime.build _ l'.wireSize ?_
    intro U C _ z u b env' hb
    exact ((wire.pull r env).pull u env').apply
      ((site.pull u env').pair hb (l'.wireSize.pull u env'))
  exact (expand_time l' site slice).apply query

end Andreev.Bit.Compact

#print axioms Andreev.Bit.Compact.expand_time
#print axioms Andreev.Bit.Compact.expand_panel_time
