import PaperSitesInput
import AddressSetTime

namespace Andreev.Bit.PaperSites

open Andreev.Two DG29.TraceControls

section Rows

variable {F K X Y D R : Type} [Field F] [Field K] [Algebra F K] {T : Finset K}

/-- Site and auxiliary counts followed by address, reading, and auxiliary tables.
The address ranks refer to the displayed numbering of the extension field. -/
def rowWord (e : Numbering X) (z : Numbering Y) (f : Numbering F) (k : Numbering K)
    (S : RowSystem F K X Y D R T) :=
  wordPair (wordPair (marks e.size) (marks z.size)) <|
  wordPair (packetArray (e.sum z) k (fun p => (S.address p).val)) <|
  wordPair (packetArray (e.prod k) (f.prod f) (fun p => S.readings p.1 p.2))
    (packetArray (z.prod k) f (fun p => S.auxiliary p.1 p.2))

end Rows

section RowsTime

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {F K X Y D R : I → Type} [∀ i, Field (F i)] [∀ i, Field (K i)] [∀ i, Algebra (F i) (K i)]
  {f : ∀ i, Numbering (F i)} {k : ∀ i, Numbering (K i)}
  {e : ∀ i, Numbering (X i)} {z : ∀ i, Numbering (Y i)} {T : ∀ i, Finset (K i)}
  {S : ∀ i, RowSystem (F i) (K i) (X i) (Y i) (D i) (R i) (T i)}

theorem rowsEncode (h : RowTime x e z f k S) :
    WordTime x (fun i => rowWord (e i) (z i) (f i) (k i) (S i)) :=
  (h.xs.pair h.ys).pair (h.address.pair (h.readings.pair h.auxiliary))

theorem rowsDecode (h : WordTime x (fun i => rowWord (e i) (z i) (f i) (k i) (S i))) :
    RowTime x e z f k S :=
  ⟨h.left.left, h.left.right, h.right.left, h.right.right.left, h.right.right.right⟩

end RowsTime

namespace Request

theorem geometry :
    ∃ (q : ∀ i : Request, SquareField i.fld.F i.fld.K)
      (g : ∀ i, Geometry (q i) i.u i.activeReflection),
      GeometryTime geometryWord e activeNumber (fun i => i.fld.f) (fun i => i.fld.k) g := by
  classical
  let q (i : Request) := Classical.choice (squareField (F := i.fld.F) (K := i.fld.K) i.square)
  obtain ⟨⟨base, ext, emb⟩, sites, maps, points, reflections⟩ := input
  have h : QuadraticTime geometryWord (fun i => i.fld.f) (fun i => i.fld.k) q :=
    ⟨base, ext, emb⟩
  obtain ⟨g, hg⟩ := h.geometry sites maps points reflections (fun i => by
    rw [i.activeLength]
    exact i.room)
  exact ⟨q, g, hg⟩

/-- Produce the full row tables in deterministic time polynomial in the extension order.
The geometry is computed from its separate word, before the weight table is used. -/
theorem twoReadings :
    ∃ (q : ∀ i : Request, SquareField i.fld.F i.fld.K)
      (g : ∀ i, Geometry (q i) i.u i.activeReflection)
      (S : ∀ i, RowSystem i.fld.F i.fld.K i.X (g i).Aux i.D i.R (g i).T),
      GeometryTime geometryWord e activeNumber (fun i => i.fld.f) (fun i => i.fld.k) g ∧
      OrderTime (fun i => i.fld.k.size) word (fun i =>
        rowWord i.e (auxNumber i.activeNumber i.fld.f (g i)) i.fld.f i.fld.k (S i)) ∧
      ∀ i, (g i).T.card = 2 * i.ell ∧ (S i).site = i.part ∧ (S i).address = (g i).address ∧
        (S i).TransferProperty i.ell (neighbors i.u i.rho i.weight) := by
  obtain ⟨q, g, geom⟩ := geometry
  have pull := geom.pull id (WordTime.self word).left
  obtain ⟨S, h, spec⟩ := pull.realizes weightInput part
  refine ⟨q, g, S, geom, (rowsEncode h).orderPower 15 3 length, ?_⟩
  intro i
  obtain ⟨hs, ha, ht⟩ := spec i
  change (S i).TransferProperty (lengthBound (Fintype.card (Fin i.activeCount))
    (Fintype.card i.X)) (neighbors i.u i.activeReflection i.activeWeight) at ht
  rw [i.activeLength, i.activeNeighbors] at ht
  exact ⟨by rw [Geometry.T_size, Geometry.size, i.activeLength], hs, ha, ht⟩

end Request

#print axioms rowsDecode
#print axioms Request.twoReadings

end Andreev.Bit.PaperSites
