import PaletteTime
import PinGraphTime
import RoutePredicate
import SearchNumber

namespace Andreev.Bit

open Andreev.Network

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {V E D : I → Type} {v : ∀ i, Numbering (V i)} {e : ∀ i, Numbering (E i)}
  {d : ∀ i, Numbering (D i)} {H : ∀ i, Graph (V i) (E i) (D i)}
  {F : I → Type} [∀ i, Field (F i)] [∀ i, DecidableEq (F i)]
  {f : ∀ i, Numbering (F i)} {enc : ∀ i, ZMod 3 ↪ (Fin 2 → F i)}

/-- Evaluate the tests on original and added edges in uniform polynomial time. -/
theorem GraphTime.pinTests (g : GraphTime x v e d H) (field : FieldTime x f)
    (palette : MapTime x (fun _ => colorNum) (fun i => (f i).two) (fun i a => enc i a)) :
    TestTime x (fun i => (pinNum (v i) (e i) (H i)).prod (f i).two)
      (fun i a => Andreev.Trace.pinTest (H i) (enc i) a.1 a.2) := by
  have colors : SizeTime x (fun _ => colorNum) := WordTime.fixed x (marks 3)
  have zero : ValueTime x (fun _ => colorNum) (fun _ => (0 : ZMod 3)) := WordTime.fixed x _
  have one : ValueTime x (fun _ => colorNum) (fun _ => (1 : ZMod 3)) := WordTime.fixed x _
  have base := palette.apply field.size.two zero
  have anchorDiff := ValueTime.subTwo field (palette.apply field.size.two one) base
  refine TestTime.build _ (g.pins.edges.prod field.size.two) ?_
  intro J B _ y s a env ha
  have size := field.size.two.pull s env
  have edge := ha.fst size
  have diff := ha.snd size
  change ValueTime y (fun j => (e (s j)).sum
    ((v (s j)).subtype (fun w => (H (s j)).src (H (s j)).anchor ≠ w))) _ at edge
  refine edge.sumCases (g.edges.pull s env) ?_ ?_
  · intro oldEdge
    let L := (j : J) × {l : E (s j) // (a j).1 = Sum.inl l}
    let t (j : L) := s j.1
    have old := env.reindex (fun j : L => j.1)
    have value : ValueTime (fun j : L => y j.1) (fun j => (f (t j)).two)
        (fun j => (a j.1).2) := diff.reindex (fun j : L => j.1)
    have isZero := value.eq (field.zeroTwo.pull t old)
    have eqAllowed := ((g.tests false).pull t old).apply oldEdge
    have neAllowed := ((g.tests true).pull t old).apply oldEdge
    have allowed := (isZero.truthAnd eqAllowed).truthOr (isZero.truthNot.truthAnd neAllowed)
    have isAnchor := oldEdge.eq (g.anchor.pull t old)
    have anchorOK := isAnchor.truthNot.truthOr (value.eq (anchorDiff.pull t old))
    refine (allowed.truthAnd anchorOK).congr (fun _ => rfl) ?_
    intro j
    refine Eq.trans ?_ (congrArg (fun edge =>
      [truthBit (Andreev.Trace.pinTest (H (t j)) (enc (t j)) edge (a j.1).2)])
      j.2.property.symm)
    simp only [Andreev.Trace.pinTest]
    congr 1
    apply congrArg truthBit
    apply propext
    classical
    by_cases h : (a j.1).2 = 0 <;> simp [h, or_iff_not_imp_left]
  · intro _extraEdge
    let R := (j : J) × {r : Andreev.Trace.Extra (H (s j)) // (a j).1 = Sum.inr r}
    let t (j : R) := s j.1
    have old := env.reindex (fun j : R => j.1)
    have value : ValueTime (fun j : R => y j.1) (fun j => (f (t j)).two)
        (fun j => (a j.1).2) := diff.reindex (fun j : R => j.1)
    have shifted : TestTime (fun j : R => y j.1) (fun _ => colorNum)
        (fun j c => (a j.1).2 = enc (t j) c - enc (t j) 0) := by
      refine TestTime.build _ (colors.pull t old) ?_
      intro M C _ z u c hy hcolor
      let route (m : M) := t (u m)
      have data := hy.trans (old.reindex u)
      have fld := field.pull route data
      have code := (palette.pull route data).apply fld.size.two hcolor
      exact (value.pull u hy).eq (ValueTime.subTwo fld code (base.pull route data))
    refine (shifted.any (colors.pull t old)).congr (fun _ => rfl) ?_
    intro j
    exact congrArg (fun edge =>
      [truthBit (Andreev.Trace.pinTest (H (t j)) (enc (t j)) edge (a j.1).2)])
      j.2.property.symm

#print axioms GraphTime.pinTests

end Andreev.Bit
