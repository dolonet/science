import TraceTable
import PanelAddress
import PaddedPlanes
import StaticRows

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

/-- The witness includes the formulas needed to build the table and compute
both maps, without any evaluation of the existential choices. -/
theorem panel_table (site : S.site = Equiv.refl _)
    (Z : Finset K) (hd : Disjoint c.kept Z)
    {k : ℕ} (hl : 0 < l) (hk : Z.card + 3*l = k + 1) :
    ∃ t : TraceTable K c.switches s k (panelAccepts big c.shift),
      t.address = panelAddress S ∧ t.switch = c.switchAddress ∧
      (∀ i, t.label i = dataSymbol S squareRoot.toEquiv (.inl i)
        (fun b : Bool => if b then 1 else 0) Z) ∧
      (∀ j v, t.plane j v = symbolCheck hK T (c.switchAddress j)
        (v / (Andreev.rootProduct Z).eval (c.switchAddress j))) ∧
      (∀ u, t.rows u = Andreev.paddedRow c.kept Z (c.lists (e.ArrayRule big room) u)) ∧
      (∀ u x, ((t.equiv u).symm x).val.val = Andreev.rootProduct Z *
        (c.answer (e.packArray x.val (runRecords (toPanel (c.shift u)) x.val)) u).val) ∧
      (∀ u V, (t.equiv u V).val = dataBits (fun a =>
        (S.readings a (squareRoot (V.val.val.eval (S.siteAddress a) /
          (Andreev.rootProduct Z).eval (S.siteAddress a)))).1)) := by
  choose plane surj cost ctrl _ using c.padded_planes Z hd
  choose g inv read labels using fun u => panel_readout c site u Z hd hl hk
  let t : TraceTable K c.switches s k (panelAccepts big c.shift) :=
    { address := panelAddress S
      switch := c.switchAddress
      separate := panel_separate c
      label := fun i => dataSymbol S squareRoot.toEquiv (.inl i)
        (fun b : Bool => if b then 1 else 0) Z
      distinct := fun i => (panel_symbols c 0 Z hd i).1
      plane := plane
      onto := surj
      rows := fun u => Andreev.paddedRow c.kept Z (c.lists (e.ArrayRule big room) u)
      data := fun u i => (panel_symbols c u Z hd i).2.1
      control := fun u j => ctrl j _ u
      fixed := c.padded_static Z _
      equiv := g
      reads := labels }
  exact ⟨t,rfl,rfl,fun _ => rfl,cost,fun _ => rfl,inv,read⟩

#print axioms panel_table

end Andreev.Bit
