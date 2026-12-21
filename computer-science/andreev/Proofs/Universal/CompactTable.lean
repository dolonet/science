import CompactArray
import PanelTable

namespace Andreev.Bit

open DG29.TraceControls Andreev.Two Andreev.Network

def Compact.project {s d m : ℕ} (big : 2*s < 2^d) (h : 22 * packSlots d + 5 ≤ m) :
    Compact.Tap s d ↪ (PackSite d ⊕ Fin s) × Fin m :=
  Compact.embedding big h

variable {F K Y : Type} [Field F] [Field K] [Fintype F] [Fintype K] [Fintype Y]
  [DecidableEq K] [DecidableEq F] [CharP F 2] [CharP K 2] [Algebra F K]
  [Algebra Bit F] [Algebra Bit K] [IsScalarTower Bit F K]
  {m s d l : ℕ} {T : Finset K}
  {S : RowSystem F K (PackPoint s d) Y (Fin s) (PackSite d ⊕ Fin s) T}
  {hK : Fintype.card K = 2 ^ (2 * m)} {e : BitFrame F m} {big : 2*s < 2^d}
  {space : d+12 ≤ m} {room : 22 * packSlots d + 5 ≤ m}
  (c : ControlData S l hK (e.reads (e.embed big space)) e.coord (Compact.project big room))

def Compact.selected {s d : ℕ} (big : 2*s < 2^d) {B : Type}
    (shift : (B → Bit) ≃ₗ[Bit] (Compact.Tap s d → Bit)) (u : B → Bit) :=
  Compact.accepts big (Compact.bools (shift u))

theorem Compact.separate (i : Fin s) (j : c.switches) :
    panelAddress S i ≠ c.switchAddress j := by
  intro h
  have hi : panelAddress S i ∈ T := (S.address (.inl (.inl i))).property
  exact c.switch_outside j (h ▸ hi)

theorem Compact.kept_size : c.kept.card = 2 * l + (4 * l - s) * m := by
  simpa only [Fintype.card_fin] using c.kept_size

/-- The two padded symbols at a private data site and how to read their labels. -/
theorem Compact.symbols (u : c.switches → Bit) (Z : Finset K)
    (hd : Disjoint c.kept Z) (i : Fin s) :
    let v : Bool → F := fun b => if b then 1 else 0
    let a : PackPoint s d := .inl i
    Function.Injective (dataSymbol S squareRoot.toEquiv a v Z) ∧
    (∀ y, y ∈ Andreev.paddedRow c.kept Z (c.lists (Compact.test e big room) u) (S.siteAddress a) ↔
      ∃ b, y = dataSymbol S squareRoot.toEquiv a v Z b) ∧
    ∀ y b, y = dataSymbol S squareRoot.toEquiv a v Z b ↔
      S.readings a (squareRoot (y / (Andreev.rootProduct Z).eval (S.siteAddress a))) = (v b, 0) := by
  dsimp only
  have ha : S.siteAddress (.inl i) ∈ T := (S.address (.inl (.inl i))).property
  refine data_symbols S squareRoot.toEquiv (requireData S (Compact.test e big room)) (.inl i)
    _ ?_ ?_ c.kept Z hd ((c.mem_kept _).mpr (.inl ha)) _ (c.mem_lists_inner _ u ha)
  · intro b b'
    cases b <;> cases b' <;> simp
  · intro t w
    rw [requireData, Compact.test]
    constructor
    · rintro ⟨⟨ht | ht, hw⟩, _⟩
      · exact ⟨⟨false, ht⟩, hw⟩
      · exact ⟨⟨true, ht⟩, hw⟩
    · rintro ⟨⟨b, hb⟩, hw⟩
      refine ⟨⟨?_, hw⟩, fun _ => hw⟩
      cases b
      · exact Or.inl hb
      · exact Or.inr hb

/-- The bijection after scaling. This also fixes the first array associated
with a fitting polynomial, for use by either decoding procedure. -/
theorem Compact.polynomials (site : S.site = Equiv.refl _)
    (u : c.switches → Bit) (Z : Finset K) (hd : Disjoint c.kept Z)
    {k : ℕ} (hl : 0 < l) (hk : Z.card + 3*l = k + 1) :
    ∃ g : {V : Andreev.Projection.BoundedPolynomial K k //
        ∀ r, V.val.eval r ∈ Andreev.paddedRow c.kept Z (c.lists (Compact.test e big room) u) r} ≃
        {x // ((Compact.controls (c.shift u)).program s).accepts big x},
      (∀ x, (g.symm x).val.val = Andreev.rootProduct Z *
        (c.answer (e.packArray x.val (runRecords (Compact.controls (c.shift u)) x.val)) u).val) ∧
      (∀ V, (g V).val = dataBits (fun a =>
        (S.readings a (squareRoot (V.val.val.eval (S.siteAddress a) /
          (Andreev.rootProduct Z).eval (S.siteAddress a)))).1)) := by
  have localRule (f w : PackPoint s d → F) (zero : ∀ i, w (S.site (.inl i)) = 0) :
      (∀ i, Compact.test e big room i (f i) (w i)) ↔ Compact.ok e big room f
        (fun j => e.coord (w (S.site (.inr (Compact.project big room j).1)))
          (Compact.project big room j).2) := by
    rw [site] at zero ⊢
    exact Compact.local_iff e big room f w zero
  have H := c.observed_pass (Compact.test e big room) (Compact.ok e big room)
    localRule u Z hd hl hk
  rw [site] at H
  obtain ⟨p,hp,read⟩ := H
  obtain ⟨g,first,inverse⟩ := Compact.bijection e big space room (c.shift u)
  refine ⟨p.trans g, ?_, ?_⟩
  · intro x
    exact (hp (g.symm x)).trans (by rw [inverse])
  · intro V
    exact (first (p V)).trans (congrArg dataBits (funext (read V)))

theorem Compact.readout (site : S.site = Equiv.refl _)
    (u : c.switches → Bit) (Z : Finset K) (hd : Disjoint c.kept Z)
    {k : ℕ} (hl : 0 < l) (hk : Z.card + 3*l = k + 1) :
    ∃ g : {V : Andreev.Projection.BoundedPolynomial K k //
        ∀ r, V.val.eval r ∈ Andreev.paddedRow c.kept Z (c.lists (Compact.test e big room) u) r} ≃
        {x // ((Compact.controls (c.shift u)).program s).accepts big x},
      (∀ x, (g.symm x).val.val = Andreev.rootProduct Z *
        (c.answer (e.packArray x.val (runRecords (Compact.controls (c.shift u)) x.val)) u).val) ∧
      (∀ V, (g V).val = dataBits (fun a =>
        (S.readings a (squareRoot (V.val.val.eval (S.siteAddress a) /
          (Andreev.rootProduct Z).eval (S.siteAddress a)))).1)) ∧
      ∀ V i, V.val.val.eval (S.siteAddress (.inl i)) =
        dataSymbol S squareRoot.toEquiv (.inl i)
          (fun b : Bool => if b then 1 else 0) Z ((g V).val i) := by
  obtain ⟨g,inv,read⟩ := Compact.polynomials c site u Z hd hl hk
  refine ⟨g,inv,read,?_⟩
  intro V i
  obtain ⟨_,part,de⟩ := Compact.symbols c u Z hd i
  obtain ⟨b,hb⟩ := (part _).mp (V.property (S.siteAddress (.inl i)))
  have dec := (de _ b).mp hb
  have digit : (g V).val i = b := by
    rw [read, dataBits]
    apply Bool.eq_iff_iff.mpr
    rw [truthBit_iff, dec]
    cases b <;> simp
  rw [digit]
  exact hb

/-- The witness includes the formulas needed to build the table and compute
both maps, without any evaluation of the existential choices. -/
theorem Compact.table (site : S.site = Equiv.refl _)
    (Z : Finset K) (hd : Disjoint c.kept Z)
    {k : ℕ} (hl : 0 < l) (hk : Z.card + 3*l = k + 1) :
    ∃ t : TraceTable K c.switches s k (Compact.selected big c.shift),
      t.address = panelAddress S ∧ t.switch = c.switchAddress ∧
      (∀ i, t.label i = dataSymbol S squareRoot.toEquiv (.inl i)
        (fun b : Bool => if b then 1 else 0) Z) ∧
      (∀ j v, t.plane j v = symbolCheck hK T (c.switchAddress j)
        (v / (Andreev.rootProduct Z).eval (c.switchAddress j))) ∧
      (∀ u, t.rows u = Andreev.paddedRow c.kept Z (c.lists (Compact.test e big room) u)) ∧
      (∀ u x, ((t.equiv u).symm x).val.val = Andreev.rootProduct Z *
        (c.answer (e.packArray x.val (runRecords (Compact.controls (c.shift u)) x.val)) u).val) ∧
      (∀ u V, (t.equiv u V).val = dataBits (fun a =>
        (S.readings a (squareRoot (V.val.val.eval (S.siteAddress a) /
          (Andreev.rootProduct Z).eval (S.siteAddress a)))).1)) := by
  choose plane surj cost ctrl _ using c.padded_planes Z hd
  choose g inv read labels using fun u => Compact.readout c site u Z hd hl hk
  let t : TraceTable K c.switches s k (Compact.selected big c.shift) :=
    { address := panelAddress S
      switch := c.switchAddress
      separate := Compact.separate c
      label := fun i => dataSymbol S squareRoot.toEquiv (.inl i)
        (fun b : Bool => if b then 1 else 0) Z
      distinct := fun i => (Compact.symbols c 0 Z hd i).1
      plane := plane
      onto := surj
      rows := fun u => Andreev.paddedRow c.kept Z (c.lists (Compact.test e big room) u)
      data := fun u i => (Compact.symbols c u Z hd i).2.1
      control := fun u j => ctrl j _ u
      fixed := c.padded_static Z _
      equiv := g
      reads := labels }
  exact ⟨t,rfl,rfl,fun _ => rfl,cost,fun _ => rfl,inv,read⟩

#print axioms Compact.symbols
#print axioms Compact.separate
#print axioms Compact.kept_size
#print axioms Compact.polynomials
#print axioms Compact.readout
#print axioms Compact.table

end Andreev.Bit
