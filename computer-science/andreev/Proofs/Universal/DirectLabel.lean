import PrivateTest
import DataLabel

namespace Andreev.Bit

open DG29.TraceControls Andreev.Two

/-- At a free private site, each bit has one padded symbol, decoded by its first reading. -/
theorem direct_label {F K Y : Type} [Field F] [Field K] [Algebra F K] [Algebra Bit F]
    [DecidableEq K] {m s d : ℕ} {T : Finset K}
    (S : RowSystem F K (PackPoint s d) Y (Fin s) (PackSite d ⊕ Fin s) T)
    (e : BitFrame F m) (big : 2*s < 2^d) (room : 22 * packSlots d + 5 ≤ m)
    (u : Compact.Tap s d → Bit) (pin : Fin s → Prop) (b : Fin s → Bit)
    (Z : Finset K) (hd : Disjoint T Z) (j : Fin s) (free : ¬pin j) :
    let label := dataSymbol S (Equiv.refl K) (.inl j) (fun b : Bool => if b then 1 else 0) Z
    let row := Andreev.paddedRow T Z (localLists S id (e.DirectRule big room u pin b))
      (S.siteAddress (.inl j))
    Function.Injective label ∧ (∀ y, y ∈ row ↔ ∃ b, y = label b) ∧
    ∀ y, y ∈ row → y = label (truthBit ((S.readings (.inl j)
      (y / (Andreev.rootProduct Z).eval (S.siteAddress (.inl j)))).1 = 1)) := by
  dsimp only
  let v : Bool → F := fun t => if t then 1 else 0
  let rule := e.DirectRule big room u pin b
  have vinj : Function.Injective v := by
    intro a t
    cases a <;> cases t <;> simp [v]
  have localRule : ∀ t w, rule (.inl j) t w ↔ (∃ a, t = v a) ∧ w = 0 := by
    intro t w
    exact e.private_data (by omega) (pin j) (b j) t w free
  have ha : S.siteAddress (.inl j) ∈ T := (S.address (.inl (.inl j))).property
  obtain ⟨inj, mem, dec⟩ := data_symbols S (Equiv.refl K) rule (.inl j) v vinj localRule
    T Z hd ha (localLists S id rule) (fun _ => Iff.rfl)
  refine ⟨inj, mem, ?_⟩
  intro y hy
  obtain ⟨a, hya⟩ := (mem y).mp hy
  have read := (dec y a).mp hya
  change S.readings (.inl j) (y / (Andreev.rootProduct Z).eval (S.siteAddress (.inl j))) =
    (v a, 0) at read
  rw [read]
  have digit : truthBit (v a = 1) = a := by
    apply Bool.eq_iff_iff.mpr
    rw [truthBit_iff]
    cases a <;> simp [v]
  change y = dataSymbol S (Equiv.refl K) (.inl j) v Z (truthBit (v a = 1))
  rw [digit]
  exact hya

#print axioms Andreev.Bit.direct_label

end Andreev.Bit
