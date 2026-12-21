import PolynomialPanel
import PanelSymbols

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

theorem panel_readout (site : S.site = Equiv.refl _)
    (u : c.switches → Bit) (Z : Finset K) (hd : Disjoint c.kept Z)
    {k : ℕ} (hl : 0 < l) (hk : Z.card + 3*l = k + 1) :
    ∃ g : {V : Andreev.Projection.BoundedPolynomial K k //
        ∀ r, V.val.eval r ∈ Andreev.paddedRow c.kept Z (c.lists (e.ArrayRule big room) u) r} ≃
        {x // ((toPanel (c.shift u)).program s).accepts big x},
      (∀ x, (g.symm x).val.val = Andreev.rootProduct Z *
        (c.answer (e.packArray x.val (runRecords (toPanel (c.shift u)) x.val)) u).val) ∧
      (∀ V, (g V).val = dataBits (fun a =>
        (S.readings a (squareRoot (V.val.val.eval (S.siteAddress a) /
          (Andreev.rootProduct Z).eval (S.siteAddress a)))).1)) ∧
      ∀ V i, V.val.val.eval (S.siteAddress (.inl i)) =
        dataSymbol S squareRoot.toEquiv (.inl i)
          (fun b : Bool => if b then 1 else 0) Z ((g V).val i) := by
  obtain ⟨g,inv,read⟩ := polynomial_panel c site u Z hd hl hk
  refine ⟨g,inv,read,?_⟩
  intro V i
  obtain ⟨_,part,de⟩ := panel_symbols c u Z hd i
  obtain ⟨b,hb⟩ := (part _).mp (V.property (S.siteAddress (.inl i)))
  have dec := (de _ b).mp hb
  have digit : (g V).val i = b := by
    rw [read, dataBits]
    apply Bool.eq_iff_iff.mpr
    rw [truthBit_iff, dec]
    cases b <;> simp
  rw [digit]
  exact hb

#print axioms panel_readout

end Andreev.Bit
