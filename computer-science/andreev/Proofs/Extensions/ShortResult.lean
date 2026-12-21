import GridRetain
import ShortRaw

namespace Andreev.Lines

open DG285 DG285.Plane DG285.Grid Polynomial

variable {F K : Type} [Field F] [Fintype F] [Field K] [DecidableEq K]
  {s n k : ℕ} {t : Tower F K} {z : Scheme F s}

/-- One selected set for every circuit with s positions. -/
theorem KeptGrid.result (h : KeptGrid t z k) (c : Circuit n s)
    (big : 8*(s-1) < Fintype.card F) :
    ∃ r : Result K c k, r.rep.address = address t z c ∧
      (∀ x y, r.rep.marked x y ↔ y ∈ paddedRow h.U h.Z (lists t z c) x) ∧
      ∀ i y, r.rep.read i y =
        readBit t z (y / (rootProduct h.Z).eval (address t z c i)) := by
  have hs : 0 < s := lt_of_lt_of_le Nat.zero_lt_two (size_ge_two c)
  let A := shortRaw h.valid c hs big
  let R : Result K c (h.Z.card + D F s) :=
    ⟨Bridge.assemble A h.Z h.disjoint (solutions c) (solutions_read c),
     fun _ _ => rfl, rfl, short_symbols h.valid c hs big h.Z h.disjoint⟩
  have lift (l : ℕ) (e : h.Z.card + D F s = l) : ∃ r : Result K c l,
      r.rep.address = address t z c ∧
      (∀ x y, r.rep.marked x y ↔ y ∈ paddedRow h.U h.Z (lists t z c) x) ∧
      ∀ i y, r.rep.read i y =
        readBit t z (y / (rootProduct h.Z).eval (address t z c i)) := by
    subst l
    exact ⟨R,rfl,fun _ _ => Iff.rfl,fun _ _ => rfl⟩
  exact lift k h.card

theorem short_grid [Fintype K] (t : Tower F K) (c : Circuit n s)
    (big : 8*(s-1) < Fintype.card F) (low : Fintype.card F * (s-1) ≤ k)
    (gap : 2*s*Fintype.card F-s^2+1 ≤ Fintype.card K-k) : Nonempty (Result K c k) := by
  classical
  let z := chooseScheme big (size_ge_two c)
  obtain ⟨h⟩ := grid_retain t z (size_ge_two c) big low gap
  obtain ⟨r,_⟩ := h.result c big
  exact ⟨r⟩

#print axioms KeptGrid.result
#print axioms short_grid

end Andreev.Lines
