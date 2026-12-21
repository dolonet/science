import LocalLists
import RowTime
import FieldInverse
import RoutePredicate
import SearchNumber

namespace Andreev.Bit

open DG29.TraceControls

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {F K X Y D R : I → Type} [∀ i, Field (F i)] [∀ i, Field (K i)]
  [∀ i, Algebra (F i) (K i)]
  {f : ∀ i, Numbering (F i)} {k : ∀ i, Numbering (K i)}
  {e : ∀ i, Numbering (X i)} {z : ∀ i, Numbering (Y i)}
  {T : ∀ i, Finset (K i)} {S : ∀ i, RowSystem (F i) (K i) (X i) (Y i) (D i) (R i) (T i)}

private theorem timeImplication {p q : I → Prop}
    (hp : WordTime x (fun i => [truthBit (p i)]))
    (hq : WordTime x (fun i => [truthBit (q i)])) :
    WordTime x (fun i => [truthBit (p i → q i)]) := by
  classical
  simpa only [imp_iff_not_or] using hp.truthNot.truthOr hq

/-- Decide membership of an arbitrary symbol at an arbitrary row. -/
theorem RowTime.localLists
    {op : ∀ i, K i → K i} {P : ∀ i, X i → F i → F i → Prop}
    (h : RowTime x e z f k S) (base : FieldTime x f) (ks : SizeTime x k)
    (ho : MapTime x k k op)
    (hp : TestTime x (fun i => (e i).prod ((f i).prod (f i)))
      (fun i a => P i a.1 a.2.1 a.2.2)) :
    TestTime x (fun i => (k i).prod (k i))
      (fun i a => a.2 ∈ Andreev.Two.localLists (S i) (op i) (P i) a.1) := by
  refine TestTime.build _ (ks.prod ks) ?_
  intro J B _ y s p env arg
  have width := ks.pull s env
  have row := arg.fst width
  have symbol := (ho.pull s env).apply width (arg.snd width)
  have system := h.pull s env
  have field := base.pull s env
  have siteTest : TestTime y (fun j => e (s j)) (fun j a =>
      (S (s j)).siteAddress a = (p j).1 →
        P (s j) a ((S (s j)).readings a (op (s j) (p j).2)).1
          ((S (s j)).readings a (op (s j) (p j).2)).2) := by
    refine TestTime.build _ system.xs ?_
    intro L C _ w r a input ha
    have rows := system.pull r input
    have kw := width.pull r input
    have fw := field.size.pull r input
    have atRow := (rows.address.apply kw (ha.inl (f := fun l => z (s (r l))))).eq
      (row.pull r input)
    have readings := rows.sampleSite kw fw ha (symbol.pull r input)
    have passes := ((hp.pull s env).pull r input).apply (ha.pair readings (fw.prod fw))
    exact timeImplication atRow passes
  have auxTest : TestTime y (fun j => z (s j)) (fun j a =>
      (S (s j)).auxAddress a = (p j).1 →
        (S (s j)).auxiliary a (op (s j) (p j).2) = 0) := by
    refine TestTime.build _ system.ys ?_
    intro L C _ w r a input ha
    have rows := system.pull r input
    have kw := width.pull r input
    have fld := field.pull r input
    have atRow := (rows.address.apply kw (ValueTime.inr rows.xs ha)).eq (row.pull r input)
    have value := rows.sampleAux kw fld.size ha (symbol.pull r input)
    exact timeImplication atRow (value.eq fld.zero)
  exact (siteTest.all system.xs).truthAnd (auxTest.all system.ys)

#print axioms Andreev.Bit.RowTime.localLists

end Andreev.Bit
