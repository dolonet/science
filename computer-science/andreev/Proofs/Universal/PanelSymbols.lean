import ArrayPass
import DataLabel
import SwitchLists

namespace Andreev.Bit

open DG29.TraceControls Andreev.Two Andreev.Network

variable {F K Y : Type} [Field F] [Field K] [Fintype F] [Fintype K] [Fintype Y]
  [DecidableEq K] [DecidableEq F] [CharP F 2] [CharP K 2] [Algebra F K]
  [Algebra Bit F] [Algebra Bit K] [IsScalarTower Bit F K]
  {m s d l : ℕ} {T : Finset K}
  {S : RowSystem F K (PackPoint s d) Y (Fin s) (PackSite d ⊕ Fin s) T}
  {hK : Fintype.card K = 2 ^ (2 * m)} {e : BitFrame F m} {big : 2*s < 2^d}
  {space : d+12 ≤ m} {room : 32 * packSlots d + 5 ≤ m}
  (c : ControlData S l hK (e.reads (e.embed big space)) e.coord (panelEmbedding s room))

/-- The two padded symbols at a private data site and how to read their labels. -/
theorem panel_symbols (u : c.switches → Bit) (Z : Finset K)
    (hd : Disjoint c.kept Z) (i : Fin s) :
    let v : Bool → F := fun b => if b then 1 else 0
    let a : PackPoint s d := .inl i
    Function.Injective (dataSymbol S squareRoot.toEquiv a v Z) ∧
    (∀ y, y ∈ Andreev.paddedRow c.kept Z (c.lists (e.ArrayRule big room) u) (S.siteAddress a) ↔
      ∃ b, y = dataSymbol S squareRoot.toEquiv a v Z b) ∧
    ∀ y b, y = dataSymbol S squareRoot.toEquiv a v Z b ↔
      S.readings a (squareRoot (y / (Andreev.rootProduct Z).eval (S.siteAddress a))) = (v b, 0) := by
  dsimp only
  have ha : S.siteAddress (.inl i) ∈ T := (S.address (.inl (.inl i))).property
  refine data_symbols S squareRoot.toEquiv (requireData S (e.ArrayRule big room)) (.inl i)
    _ ?_ ?_ c.kept Z hd ((c.mem_kept _).mpr (.inl ha)) _ (c.mem_lists_inner _ u ha)
  · intro b b'
    cases b <;> cases b' <;> simp
  · intro t w
    rw [requireData, e.data_rule]
    constructor
    · rintro ⟨⟨ht | ht, hw⟩, _⟩
      · exact ⟨⟨false, ht⟩, hw⟩
      · exact ⟨⟨true, ht⟩, hw⟩
    · rintro ⟨⟨b, hb⟩, hw⟩
      refine ⟨⟨?_, hw⟩, fun _ => hw⟩
      cases b
      · exact Or.inl hb
      · exact Or.inr hb

#print axioms Andreev.Bit.panel_symbols

end Andreev.Bit
