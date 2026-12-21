import ArrayPass
import ObservedPass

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

/-- The bijection after scaling. This also fixes the first array associated
with a fitting polynomial, for use by either decoding procedure. -/
theorem polynomial_panel (site : S.site = Equiv.refl _)
    (u : c.switches → Bit) (Z : Finset K) (hd : Disjoint c.kept Z)
    {k : ℕ} (hl : 0 < l) (hk : Z.card + 3*l = k + 1) :
    ∃ g : {V : Andreev.Projection.BoundedPolynomial K k //
        ∀ r, V.val.eval r ∈ Andreev.paddedRow c.kept Z (c.lists (e.ArrayRule big room) u) r} ≃
        {x // ((toPanel (c.shift u)).program s).accepts big x},
      (∀ x, (g.symm x).val.val = Andreev.rootProduct Z *
        (c.answer (e.packArray x.val (runRecords (toPanel (c.shift u)) x.val)) u).val) ∧
      (∀ V, (g V).val = dataBits (fun a =>
        (S.readings a (squareRoot (V.val.val.eval (S.siteAddress a) /
          (Andreev.rootProduct Z).eval (S.siteAddress a)))).1)) := by
  have localRule (f w : PackPoint s d → F) (zero : ∀ i, w (S.site (.inl i)) = 0) :
      (∀ i, e.ArrayRule big room i (f i) (w i)) ↔ e.ArrayOK big room f
        (fun j => e.coord (w (S.site (.inr (panelEmbedding s room j).1)))
          (panelEmbedding s room j).2) := by
    rw [site] at zero ⊢
    exact e.array_local big room f w zero
  have H := c.observed_pass (e.ArrayRule big room) (e.ArrayOK big room)
    localRule u Z hd hl hk
  rw [site] at H
  obtain ⟨p,hp,read⟩ := H
  obtain ⟨g,first,inverse⟩ := e.array_equiv big space room (c.shift u)
  refine ⟨p.trans g, ?_, ?_⟩
  · intro x
    exact (hp (g.symm x)).trans (by rw [inverse])
  · intro V
    exact (first (p V)).trans (congrArg dataBits (funext (read V)))

#print axioms polynomial_panel

end Andreev.Bit
