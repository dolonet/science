import NandNetwork

namespace Andreev.Network

open DG285.Gates

variable {W G I : Type}

private def fieldColor : Color → ZMod 3
  | .zero => 0
  | .one => 1
  | .two => 2

private def readColor (z : ZMod 3) : Color :=
  match z.val with
  | 0 => .zero
  | 1 => .one
  | _ => .two

private def colorField : Color ≃ ZMod 3 where
  toFun := fieldColor
  invFun := readColor
  left_inv := by
    intro c
    cases c <;> decide
  right_inv := by
    intro z
    change Fin 3 at z
    fin_cases z <;> decide

private theorem field_bitColor (b : Bool) : colorField (bitColor b) = bit b := by
  cases b <;> rfl

private theorem localPass_iff (x y : Bool) (g : Gate) :
    localPass (bit x) (bit y) (bit g.z) (colorField g.a) (colorField g.b)
      (colorField g.c) (colorField g.d) ↔ g.Passes x y := by
  have zero : colorField .zero = 0 := rfl
  have one : colorField .one = 1 := rfl
  have two : colorField .two = 2 := rfl
  simp only [localPass, Gate.Passes, ← field_bitColor, ← zero, ← one, ← two,
    ne_eq, Equiv.apply_eq_iff_eq]

private def readBit (z : ZMod 3) : Bool := decide (z = 1)

private theorem readBit_bit (b : Bool) : readBit (bit b) = b := by
  cases b <;> decide

private def wireBits (f : Vert W G → ZMod 3) (w : W) : Bool :=
  readBit (f (.inr (.inl w)))

private theorem wire_color {N : Net W G I} {f : Vert W G → ZMod 3}
    (hf : Proper N f) (w : W) :
    f (.inr (.inl w)) = bit (wireBits f w) ∧ N.allowed w (wireBits f w) := by
  obtain ⟨b, hb, ha⟩ := hf.2.1 w
  simpa only [wireBits, hb, readBit_bit, true_and] using ha

private def readGate (f : Vert W G → ZMod 3) (g : G) (z : Bool) : Gate :=
  ⟨colorField.symm (f (.inr (.inr (g, 0)))),
    colorField.symm (f (.inr (.inr (g, 1)))),
    colorField.symm (f (.inr (.inr (g, 2)))),
    colorField.symm (f (.inr (.inr (g, 3)))), z⟩

private theorem readGate_eq {N : Net W G I} {f : Vert W G → ZMod 3}
    (hf : Proper N f) (g : G) :
    readGate f g (wireBits f (N.dest g)) =
      Gate.extension (wireBits f (N.left g)) (wireBits f (N.right g)) := by
  apply (Gate.passes_iff _ _ _).1
  apply (localPass_iff _ _ _).1
  simpa only [readGate, Equiv.apply_symm_apply, ← (wire_color hf _).1] using hf.2.2 g

private def restrict (N : Net W G I) (f : {f // Proper N f}) : {x // N.Valid x} :=
  ⟨wireBits f.val, fun w => (wire_color f.property w).2, fun g => by
    have hz := congrArg Gate.z (readGate_eq f.property g)
    exact hz.trans (Gate.extension_output _ _)⟩

private def privateColor (g : Gate) (i : Fin 4) : Color :=
  match i.val with
  | 0 => g.a
  | 1 => g.b
  | 2 => g.c
  | _ => g.d

private def coloring (N : Net W G I) (x : W → Bool) : Vert W G → ZMod 3
  | .inl i => (i.val : ZMod 3)
  | .inr (.inl w) => bit (x w)
  | .inr (.inr (g, i)) =>
    colorField (privateColor (Gate.extension (x (N.left g)) (x (N.right g))) i)

private def extend (N : Net W G I) (x : {x // N.Valid x}) : {f // Proper N f} :=
  ⟨coloring N x.val, fun _ => rfl, fun w => ⟨x.val w, rfl, x.property.1 w⟩, fun g => by
    have hp := (localPass_iff (x.val (N.left g)) (x.val (N.right g))
      (Gate.extension (x.val (N.left g)) (x.val (N.right g)))).2
      ((Gate.passes_iff _ _ _).2 rfl)
    rw [Gate.extension_output, ← x.property.2 g] at hp
    exact hp⟩

theorem proper_equiv (N : Net W G I) :
    ∃ e : {f // Proper N f} ≃ {x // N.Valid x},
      ∀ f w, f.val (.inr (.inl w)) = bit ((e f).val w) := by
  refine ⟨⟨restrict N, extend N, ?_, ?_⟩, fun f w => (wire_color f.property w).1⟩
  · intro f
    apply Subtype.ext
    funext v
    rcases v with i | (w | ⟨g, i⟩)
    · exact (f.property.1 i).symm
    · exact (wire_color f.property w).1.symm
    · have h := congrArg (fun t => colorField (privateColor t i)) (readGate_eq f.property g)
      change colorField (privateColor (Gate.extension (wireBits f.val (N.left g))
        (wireBits f.val (N.right g))) i) = f.val (.inr (.inr (g, i)))
      dsimp only at h
      rw [← h]
      fin_cases i <;> exact colorField.apply_symm_apply _
  · intro x
    apply Subtype.ext
    funext w
    exact readBit_bit (x.val w)

#print axioms proper_equiv
/-- The extension used by the equivalence, exposed for the time analysis. -/
def Net.paint (N : Net W G I) (x : W → Bool) : Vert W G → ZMod 3 := coloring N x

def gadgetColor (x y : Bool) (i : Fin 4) : ZMod 3 :=
  colorField (privateColor (Gate.extension x y) i)

theorem Net.paint_ref (N : Net W G I) (x : W → Bool) (i : Fin 3) :
    N.paint x (.inl i) = (i.val : ZMod 3) := rfl

theorem Net.paint_wire (N : Net W G I) (x : W → Bool) (w : W) :
    N.paint x (.inr (.inl w)) = bit (x w) := rfl

theorem Net.paint_gate (N : Net W G I) (x : W → Bool) (g : G) (i : Fin 4) :
    N.paint x (.inr (.inr (g,i))) = gadgetColor (x (N.left g)) (x (N.right g)) i := rfl

theorem proper_equiv_full (N : Net W G I) :
    ∃ e : {f // Proper N f} ≃ {x // N.Valid x},
      (∀ f w, f.val (.inr (.inl w)) = bit ((e f).val w)) ∧
      ∀ x, (e.symm x).val = N.paint x.val := by
  obtain ⟨e,he⟩ := proper_equiv N
  refine ⟨e,he,?_⟩
  intro x
  have inv : e (extend N x) = x := by
    apply Subtype.ext
    funext w
    have hh := congrArg readBit (he (extend N x) w)
    change readBit (bit (x.val w)) = readBit (bit ((e (extend N x)).val w)) at hh
    simpa only [readBit_bit] using hh.symm
  exact congrArg Subtype.val (e.symm_apply_eq.mpr inv.symm)

#print axioms Net.paint
#print axioms Net.paint_ref
#print axioms Net.paint_wire
#print axioms Net.paint_gate
#print axioms proper_equiv_full

end Andreev.Network
