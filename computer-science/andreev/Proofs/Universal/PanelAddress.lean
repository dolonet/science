import ProgramReadout
import KeptChecks
import PanelBudget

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

/-- The private address of each data coordinate. -/
def panelAddress (S : RowSystem F K (PackPoint s d) Y (Fin s) (PackSite d ⊕ Fin s) T) :
    Fin s ↪ K where
  toFun i := S.siteAddress (.inl i)
  inj' _ _ h := Sum.inl.inj (Sum.inl.inj (S.address.injective (Subtype.ext h)))

theorem panelAddress_apply (i : Fin s) : panelAddress S i = S.siteAddress (.inl i) := rfl

theorem panel_separate (i : Fin s) (j : c.switches) :
    panelAddress S i ≠ c.switchAddress j := by
  intro h
  have hi : panelAddress S i ∈ T := (S.address (.inl (.inl i))).property
  exact c.switch_outside j (h ▸ hi)

theorem panel_kept_size : c.kept.card = 2 * l + (4 * l - s) * m := by
  simpa only [Fintype.card_fin] using c.kept_size

theorem panel_switch_count : Nat.card c.switches = switchCount d :=
  c.count.trans (card_packSite_panelBit d)

end Andreev.Bit

#print axioms Andreev.Bit.panelAddress
#print axioms Andreev.Bit.panelAddress_apply
#print axioms Andreev.Bit.panel_separate
#print axioms Andreev.Bit.panel_kept_size
#print axioms Andreev.Bit.panel_switch_count
