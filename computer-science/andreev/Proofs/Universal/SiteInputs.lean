import PriorSignals
import SiteTime
import NetKeyTime

namespace Andreev.Bit

variable {I J : Type*} {A B : Type} {x : I → List A} {w : J → List B}
  {s d : I → ℕ} {p : ∀ i, Panel (d i)} {u : ∀ i, Fin (s i) → Bool}
  {z : ∀ i, Records (d i)}

structure PanelInputTime (x : I → List A) (s d : I → ℕ) (p : ∀ i, Panel (d i))
    (u : ∀ i, Fin (s i) → Bool) : Prop where
  layout : LayoutTime x s d
  big : ∀ i, 2 * s i < 2 ^ d i
  input : TestTime x (fun i => Numbering.fin (s i)) (fun i j => u i j = true)
  panel : TestTime x (fun i => (siteNumber (d i)).prod (panelNumber (d i)))
    (fun i v => p i v.1 v.2 = true)

def RecordsTime (x : I → List A) (d : I → ℕ) (z : ∀ i, Records (d i)) : Prop :=
  TestTime x (fun i => recordNumber (d i)) (fun i v => z i v.1 v.2.1 v.2.2 = true)

theorem PanelInputTime.pull [Fintype A] (t : PanelInputTime x s d p u) (f : J → I)
    (env : WordTime w (fun j => x (f j))) :
    PanelInputTime w (s ∘ f) (d ∘ f) (fun j => p (f j)) (fun j => u (f j)) :=
  ⟨t.layout.pull f env, fun j => t.big (f j), t.input.pull f env, t.panel.pull f env⟩

theorem RecordsTime.pull [Fintype A] (t : RecordsTime x d z) (f : J → I)
    (env : WordTime w (fun j => x (f j))) :
    RecordsTime w (d ∘ f) (fun j => z (f j)) := TestTime.pull t f env

#print axioms PanelInputTime.pull
#print axioms RecordsTime.pull

end Andreev.Bit
