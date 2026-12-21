import FieldPanel

namespace Andreev.Bit

open DG29.TraceControls

abbrev PanelCoord (d : ℕ) := PackSite d × PanelBit d

def panelEmbedding (s : ℕ) {m d : ℕ} (room : 32 * packSlots d + 5 ≤ m) :
    PanelCoord d ↪ (PackSite d ⊕ Fin s) × Fin m where
  toFun j := (.inl j.1, viewIndex room j.2)
  inj' := by
    intro i j h
    obtain ⟨hs, hb⟩ := Prod.mk.inj h
    exact Prod.ext (Sum.inl.inj hs) ((viewIndex room).injective hb)

def toPanel {d : ℕ} (u : PanelCoord d → Bit) : Panel d :=
  fun a t => scalarBit.symm (u (a, t))

def fromPanel {d : ℕ} (p : Panel d) : PanelCoord d → Bit :=
  fun j => scalarBit (p j.1 j.2)

theorem toPanel_fromPanel {d : ℕ} (p : Panel d) : toPanel (fromPanel p) = p := by
  funext a t
  exact scalarBit.symm_apply_apply (p a t)

theorem fromPanel_toPanel {d : ℕ} (u : PanelCoord d → Bit) : fromPanel (toPanel u) = u := by
  funext j
  exact scalarBit.apply_symm_apply (u j)

theorem toPanel_add {d : ℕ} (u v : PanelCoord d → Bit) (a : PackSite d) (t : PanelBit d) :
    toPanel (u + v) a t = xor (toPanel u a t) (toPanel v a t) :=
  bit_xor (u (a, t)) (v (a, t))

namespace BitFrame

variable {F : Type} [Field F] [Algebra Bit F] {m s d : ℕ} (e : BitFrame F m)

noncomputable def panelBits (room : 32 * packSlots d + 5 ≤ m) (w : PackPoint s d → F) :
    PanelCoord d → Bit :=
  fun j => e.coord (w (blockPoint s d j.1)) (viewIndex room j.2)

theorem panel_shift [DecidableEq F] [CharP F 2] (big : 2 * s < 2 ^ d)
    (space : d + 12 ≤ m) (room : 32 * packSlots d + 5 ≤ m)
    (x : Fin s → Bool) (z : Records d) (u : PanelCoord d → Bit) :
    toPanel (e.panelBits room (e.reads (e.embed big space) (e.packArray x z)) + u) =
      observed z x (toPanel u) := by
  funext a t
  rw [toPanel_add]
  change xor (e.panelRead room (e.reads (e.embed big space) (e.packArray x z)
    (blockPoint s d a)) t) (toPanel u a t) = xor (signalPanel z x a t) (toPanel u a t)
  rw [e.reads_view big space room z x a]

end BitFrame

#print axioms Andreev.Bit.toPanel_fromPanel
#print axioms Andreev.Bit.fromPanel_toPanel
#print axioms Andreev.Bit.toPanel_add
#print axioms Andreev.Bit.BitFrame.panel_shift

end Andreev.Bit
