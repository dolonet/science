import ArrayRuleTime
import ArrayPass

namespace Andreev.Bit

open DG29.TraceControls

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {F : I → Type} [∀ i, Field (F i)] {f : ∀ i, Numbering (F i)}
  {s d : I → ℕ} {a : ∀ i, PackPoint (s i) (d i) → F i}
  {u : ∀ i, PanelCoord (d i) → Bit} {num : Numbering Bit}

theorem FieldTime.dataBits (field : FieldTime x f) (l : LayoutTime x s d)
    (array : MapTime x (fun i => pointNumber (s i) (d i)) f a) :
    TestTime x (fun i => Numbering.fin (s i))
      (fun i j => Andreev.Bit.dataBits (a i) j = true) := by
  simp only [Andreev.Bit.dataBits, truthBit_iff]
  refine TestTime.build _ l.bound ?_
  intro J B _ y g j env arg
  have fld := field.pull g env
  exact ((array.pull g env).apply fld.size arg.inl).eq fld.one

theorem LayoutTime.toPanel (l : LayoutTime x s d)
    (bits : MapTime x (fun i => panelCoordNumber (d i)) (fun _ => num) u) :
    TestTime x (fun i => panelCoordNumber (d i))
      (fun i j => Andreev.Bit.toPanel (u i) j.1 j.2 = true) :=
  bits.digits l.panelCoordSize

theorem LayoutTime.fromPanel (l : LayoutTime x s d) (num : Numbering Bit)
    {p : ∀ i, Panel (d i)} (c : TestTime x (fun i => panelCoordNumber (d i))
      (fun i j => p i j.1 j.2 = true)) :
    MapTime x (fun i => panelCoordNumber (d i)) (fun _ => num)
      (fun i => Andreev.Bit.fromPanel (p i)) :=
  c.scalar l.panelCoordSize num

#print axioms FieldTime.dataBits
#print axioms LayoutTime.toPanel
#print axioms LayoutTime.fromPanel

end Andreev.Bit
