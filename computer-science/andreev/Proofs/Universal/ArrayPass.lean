import ArrayRule

namespace Andreev.Bit

open DG29.TraceControls

namespace BitFrame

variable {F : Type} [Field F] [Algebra Bit F] [CharP F 2] [DecidableEq F] {m s d : ℕ}
  (e : BitFrame F m) (big : 2*s < 2^d) (space : d+12 ≤ m) (room : 32 * packSlots d + 5 ≤ m)

def ShiftPass (u : PanelCoord d → Bit) (f : PackPoint s d → F) : Prop :=
  e.ArrayOK big room f (e.panelBits room (e.reads (e.embed big space) f) + u)

theorem shift_pack (u : PanelCoord d → Bit) (x : Fin s → Bool) (z : Records d) :
    e.ShiftPass big space room u (e.packArray x z) ↔
      z = runRecords (toPanel u) x ∧ ((toPanel u).program s).accepts big x := by
  rw [← pass_iff_run, ShiftPass, ArrayOK, e.panel_shift big space room,
    e.blockRecords_pack room, and_iff_right (e.canonical_pack room x z)]
  rfl

theorem shift_pass (u : PanelCoord d → Bit) (f : PackPoint s d → F) :
    e.ShiftPass big space room u f ↔
      e.packArray (dataBits f) (runRecords (toPanel u) (dataBits f)) = f ∧
        ((toPanel u).program s).accepts big (dataBits f) := by
  constructor
  · intro h
    have eq := (e.canonical_iff room f).mp h.1
    have p := (e.shift_pack big space room u (dataBits f) (e.blockRecords room f)).mp
      (by rw [eq]; exact h)
    exact ⟨by rw [← p.1]; exact eq,p.2⟩
  · rintro ⟨eq,h⟩
    exact eq ▸ (e.shift_pack big space room u (dataBits f)
      (runRecords (toPanel u) (dataBits f))).mpr ⟨rfl,h⟩

/-- Both maps are specified pointwise, including all unused coordinates. -/
theorem array_equiv (u : PanelCoord d → Bit) :
    ∃ g : {f // e.ShiftPass big space room u f} ≃
        {x // ((toPanel u).program s).accepts big x},
      (∀ f, (g f).val = dataBits f.val) ∧
      (∀ x, (g.symm x).val = e.packArray x.val (runRecords (toPanel u) x.val)) := by
  let g : {f // e.ShiftPass big space room u f} ≃
      {x // ((toPanel u).program s).accepts big x} :=
    { toFun := fun f => ⟨_, ((e.shift_pass big space room u f.val).mp f.property).2⟩
      invFun := fun x => ⟨_, (e.shift_pack big space room u x.val
        (runRecords (toPanel u) x.val)).mpr ⟨rfl,x.property⟩⟩
      left_inv := fun f => Subtype.ext ((e.shift_pass big space room u f.val).mp f.property).1
      right_inv := fun x => Subtype.ext (e.dataBits_pack x.val (runRecords (toPanel u) x.val)) }
  exact ⟨g,fun _ => rfl,fun _ => rfl⟩

end BitFrame

#print axioms BitFrame.shift_pack
#print axioms BitFrame.shift_pass
#print axioms BitFrame.array_equiv

end Andreev.Bit
