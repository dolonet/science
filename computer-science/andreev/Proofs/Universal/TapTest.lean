import TapAccess
import CompactArray

namespace Andreev.Bit

open DG29.TraceControls

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {F : I → Type} [∀ i, Field (F i)] [∀ i, Algebra Bit (F i)]
  {f : ∀ i, Numbering (F i)} {m s d : I → ℕ} {e : ∀ i, BitFrame (F i) (m i)}
  {num : Numbering Bit} {v w : ∀ i, F i} {a : ∀ i, PackSite (d i)}
  {j : ∀ i, PackPoint (s i) (d i)}

/-- Read all candidate tap coordinates in one second reading. -/
theorem FrameTime.probeTime (t : FrameTime x f num e) (l : LayoutTime x s d)
    (room : ∀ i, 22 * packSlots (d i) + 5 ≤ m i) (hw : ValueTime x f w) :
    MapTime x (fun i => Compact.tapNumber (s i) (d i)) (fun _ => num)
      (fun i => Compact.probes (e i) (room i) (s i) (w i)) := by
  refine MapTime.build _ l.tapSize (WordTime.fixed x _) ?_
  intro J B _ y r tap env arg
  have lu := l.pull r env
  have mapped := (l.destTime.pull r env).apply (lu.siteSize.prod lu.wireSize) arg
  have col : ValueTime y (fun j => Numbering.fin (m (r j)))
      (fun j => Compact.index (room (r j))
        (Compact.dest (s (r j)) (d (r j)) (tap j)).2) := mapped.snd lu.wireSize
  have t' := t.pull r env
  exact t'.bits.apply t'.width (WordTime.fixed y _) (hw.pull r env) col

private theorem LayoutTime.compactLocalView (l : LayoutTime x s d)
    {u : ∀ i, Compact.Tap (s i) (d i) → Bit} (site : ValueTime x (fun i => siteNumber (d i)) a)
    (bits : MapTime x (fun i => Compact.tapNumber (s i) (d i)) (fun _ => num) u) :
    MapTime x (fun i => panelNumber (d i)) (fun _ => Numbering.bool)
      (fun i => Compact.controls (u i) (a i)) := by
  have filled := l.fillTime (bits.digits l.tapSize)
  have localFill : TestTime x (fun i => Compact.wireNumber (d i))
      (fun i wire => Compact.fill (Compact.bools (u i)) (a i) wire = true) := by
    refine TestTime.build _ l.wireSize ?_
    intro J B _ y r wire env arg
    exact (filled.pull r env).apply ((site.pull r env).pair arg (l.wireSize.pull r env))
  exact (Compact.expand_time l site localFill).toMap l.panelSize

theorem FrameTime.compactViewTest (t : FrameTime x f num e) (l : LayoutTime x s d)
    (big : ∀ i, 2 * s i < 2 ^ d i) (room : ∀ i, 22 * packSlots (d i) + 5 ≤ m i)
    (site : ValueTime x (fun i => siteNumber (d i)) a) (hv : ValueTime x f v)
    {u : ∀ i, Compact.Tap (s i) (d i) → Bit}
    (tabs : MapTime x (fun i => Compact.tapNumber (s i) (d i)) (fun _ => num) u) :
    WordTime x (fun i => [truthBit ((e i).recordField
      (Compact.unpackRecord (e i) (room i) (v i)) = v i ∧
      SiteRule (big i) (a i) (Compact.unpackRecord (e i) (room i) (v i))
        (Compact.controls (u i) (a i)))]) := by
  have own : MapTime x (fun i => signalNumber (d i)) (fun _ => Numbering.bool)
      (fun i q => Compact.unpackRecord (e i) (room i) (v i) q.1 q.2) := by
    refine MapTime.build _ l.signalSize (WordTime.fixed x _) ?_
    intro J B _ y r q env arg
    have fit : ∀ i, (signalNumber (d i)).size ≤ m i := by
      intro i
      rw [signal_width]
      have := room i
      omega
    have col : ValueTime y (fun j => Numbering.fin (m (r j)))
        (fun j => Fin.castLE (fit (r j)) ((signalNumber (d (r j))).rank (q j))) := arg
    have b := (t.bits.pull r env).apply (env.trans (t.width.reindex r)) (WordTime.fixed y _)
      (hv.pull r env) col
    exact (b.toSymbol.trans (WordTime.symbol _ (fun t => [scalarBit.symm t]))).toValue
      Numbering.bool
  have back := t.ops.recordField (r := fun i => Compact.unpackRecord (e i) (room i) (v i))
    t.alpha l own
  have localTime : SiteTime x s d a (fun i => Compact.unpackRecord (e i) (room i) (v i))
      (fun i => Compact.controls (u i) (a i)) :=
    ⟨l, site, own, l.compactLocalView site tabs⟩
  exact (back.eq hv).truthAnd (localTime.check big)

private theorem FrameTime.compactBlockTest (t : FrameTime x f num e) (l : LayoutTime x s d)
    (big : ∀ i, 2 * s i < 2 ^ d i) (room : ∀ i, 22 * packSlots (d i) + 5 ≤ m i)
    (site : ValueTime x (fun i => siteNumber (d i)) a)
    (hv : ValueTime x f v) (hw : ValueTime x f w) :
    WordTime x (fun i => [truthBit (Compact.test (e i) (big i) (room i)
      (.inr (.inl (a i))) (v i) (w i))]) := by
  exact t.compactViewTest l big room site hv (t.probeTime l room hw)

theorem FrameTime.compactTest (t : FrameTime x f num e) (l : LayoutTime x s d)
    (big : ∀ i, 2 * s i < 2 ^ d i) (room : ∀ i, 22 * packSlots (d i) + 5 ≤ m i)
    (arg : ValueTime x (fun i => pointNumber (s i) (d i)) j) (hv : ValueTime x f v)
    (hw : ValueTime x f w) :
    WordTime x (fun i => [truthBit (Compact.test (e i) (big i) (room i) (j i) (v i) (w i))]) := by
  refine l.pointCases arg
    (fun i p => [truthBit (Compact.test (e i) (big i) (room i) p (v i) (w i))]) ?_ ?_ ?_
  · intro J r _ _
    exact (((hv.eq t.ops.zero).truthOr (hv.eq t.ops.one)).truthAnd
      (hw.eq t.ops.zero)).reindex r
  · intro J r _ site
    exact (t.pull r (WordTime.self _)).compactBlockTest (l.reindex r)
      (fun z => big (r z)) (fun z => room (r z)) site
      (hv.pull r (WordTime.self _)) (hw.pull r (WordTime.self _))
  · intro J r _ _
    exact (hv.eq t.ops.zero).reindex r

end Andreev.Bit

#print axioms Andreev.Bit.FrameTime.compactViewTest
#print axioms Andreev.Bit.FrameTime.probeTime
#print axioms Andreev.Bit.FrameTime.compactTest
