import SiteRule
import PanelTime

namespace Andreev.Bit

variable {I J : Type*} {A B : Type} {x : I → List A} {w : J → List B}
  {s d : I → ℕ} {a : ∀ i, PackSite (d i)} {r : ∀ i, SiteRecord (d i)}
  {y : ∀ i, SiteView (d i)}

def signalNumber (d : ℕ) := (placeNumber d).prod Numbering.bool

structure SiteTime (x : I → List A) (s d : I → ℕ)
    (a : ∀ i, PackSite (d i)) (r : ∀ i, SiteRecord (d i)) (y : ∀ i, SiteView (d i)) : Prop where
  layout : LayoutTime x s d
  site : ValueTime x (fun i => siteNumber (d i)) a
  own : MapTime x (fun i => signalNumber (d i)) (fun _ => Numbering.bool)
    (fun i q => r i q.1 q.2)
  view : MapTime x (fun i => panelNumber (d i)) (fun _ => Numbering.bool) y

theorem SiteTime.pull [Fintype A] (t : SiteTime x s d a r y) (f : J → I)
    (env : WordTime w (fun j => x (f j))) :
    SiteTime w (s ∘ f) (d ∘ f) (fun j => a (f j)) (fun j => r (f j)) (fun j => y (f j)) :=
  ⟨t.layout.pull f env,t.site.pull f env,t.own.pull f env,t.view.pull f env⟩

variable [Fintype A]

theorem LayoutTime.signalSize (l : LayoutTime x s d) :
    SizeTime x (fun i => signalNumber (d i)) :=
  l.placeSize.prod (WordTime.fixed x _)

theorem SiteTime.signal (t : SiteTime x s d a r y) {b : ∀ i, Lane (d i)}
    (arg : ValueTime x (fun i => laneNumber (d i)) b) (flag : Bool) :
    WordTime x (fun i => [localSignal (r i) (b i) flag]) := by
  have two : SizeTime x (fun _ => Numbering.bool) := WordTime.fixed x _
  have f : ValueTime x (fun _ => Numbering.bool) (fun _ => flag) := WordTime.fixed x _
  exact (t.own.apply two ((arg.place t.layout.depth t.layout.width).pair f two)).toSymbol

theorem SiteTime.here (t : SiteTime x s d a r y) {b : ∀ i, Lane (d i)}
    (arg : ValueTime x (fun i => laneNumber (d i)) b) :
    WordTime x (fun i => [truthBit ((b i).cell = a i)]) :=
  (arg.cell t.layout.depth t.layout.width).eq t.site

#print axioms SiteTime.pull
#print axioms LayoutTime.signalSize
#print axioms SiteTime.signal
#print axioms SiteTime.here

end Andreev.Bit
