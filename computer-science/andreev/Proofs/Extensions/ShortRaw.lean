import ReducedGrid
import Data

namespace Andreev.Lines

open DG285 DG285.Plane DG285.Grid Polynomial

variable {F K : Type} [Field F] [Fintype F] [Field K] {s n : ℕ}
  {t : Tower F K} {z : Scheme F s} {U : Finset K}

noncomputable def shortRaw (h : GridRows t z U) (c : Circuit n s)
    (hs : 0 < s) (big : 8*(s-1) < Fintype.card F) :
    Bridge.Raw K (Fin n) (Valid c) (D F s) (read c) := by
  let full := raw t z c hs big
  let liftRows : {p : K[X] // Old U (lists t z c) (D F s) p} ≃ Polys t z c :=
    { toFun := fun p => ⟨p.val, (h.full c p.val).mp p.property⟩
      invFun := fun p => ⟨p.val, (h.full c p.val).mpr p.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact {
    rows := U
    lists := lists t z c
    address := address t z c
    retained := fun i =>
      h.lines ((mem_selectedLines t z _).mpr ⟨_, _, rfl, Or.inl ⟨c.input i, rfl⟩⟩)
    read := fun _ => readBit t z
    decode := liftRows.trans full.decode
    label := fun p i => full.label (liftRows p) i
  }

theorem short_symbols [DecidableEq K] (h : GridRows t z U) (c : Circuit n s)
    (hs : 0 < s) (big : 8*(s-1) < Fintype.card F) (Z : Finset K) (disj : Disjoint U Z) :
    Symbols (Bridge.assemble (shortRaw h c hs big) Z disj (solutions c) (solutions_read c)) := by
  intro i
  let A := shortRaw h c hs big
  let r := Bridge.scale A Z i
  have hr := Bridge.scale_ne_zero A Z disj i
  let sym := fun x => r * symbol t z x
  have rd (x) : Bridge.unscale A Z i (sym x) = x := by
    change readBit t z (r * symbol t z x / r) = x
    rw [mul_div_cancel_left₀ _ hr]
    exact readBit_correct t z _ _
  have inj : Function.Injective sym := fun x y hxy =>
    (rd x).symm.trans ((congrArg (Bridge.unscale A Z i) hxy).trans (rd y))
  refine ⟨⟨sym, inj⟩, ?_, rd⟩
  intro y
  change y ∈ paddedRow U Z (lists t z c) (address t z c i) ↔ ∃ x, y = sym x
  have hi : address t z c i ∈ U := A.retained i
  rw [paddedRow, if_pos hi, Set.mem_image]
  constructor
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨x, rfl⟩ := (data_exact t z c i w).mp hw
    exact ⟨x, rfl⟩
  · rintro ⟨x, rfl⟩
    exact ⟨_, symbol_allowed t z c i x, rfl⟩

#print axioms Andreev.Lines.shortRaw
#print axioms Andreev.Lines.short_symbols

end Andreev.Lines
