import OddBlockAddress

namespace Andreev.OddPack

open Andreev.Bit

private theorem scale_coord {F : Type} [Field F] {θ : F} (a : ℕ) (b : ℤ)
    (i : ℕ) :
    (-2 : F)^i * ((a : F) + θ*b) =
      (((-2 : ℤ)^i * (a : ℤ) : ℤ) : F) + θ*(((-2 : ℤ)^i * b : ℤ) : F) := by
  push_cast
  ring

theorem separate_coords {F X : Type} [Field F] {θ : F} {T p B : ℕ} [CharP F p]
    (axis : Axis T θ) (room : 32*B < p) (x : X ↪ F)
    (coord : ∀ i, ∃ a : ℕ, B ≤ a ∧ a < 2*B ∧ ∃ b : ℤ, x i = (a : F) + θ*b) :
    Andreev.Two.Affine.Separate x (-2) := by
  intro i j hij hj u v eq
  obtain ⟨a, ha, ha', b, hu⟩ := coord u
  obtain ⟨c, hc, hc', d, hv⟩ := coord v
  rw [hu, hv, scale_coord, scale_coord] at eq
  have constants := (axis.compare _ _ _ _ eq).1
  push_cast at constants
  exact scale_ne room ha ha' hc hc' hij hj constants

theorem neg_two_ne {F : Type} [Field F] {p : ℕ} [CharP F p] (hp : 2 < p) :
    (-2 : F) ≠ 0 := by
  intro eq
  have cast_eq : ((2 : ℕ) : F) = ((0 : ℕ) : F) := by
    simpa using congrArg (fun t : F => -t) eq
  have impossible := below_cast hp (by omega) cast_eq
  omega

#print axioms Andreev.OddPack.separate_coords
#print axioms Andreev.OddPack.neg_two_ne

end Andreev.OddPack
