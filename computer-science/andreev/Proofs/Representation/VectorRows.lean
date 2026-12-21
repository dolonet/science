import PaletteTime
import VectorToGraph

namespace Andreev.Bit

open Andreev.Network Andreev.Comparison Andreev.Trace

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {V E D K F : I → Type} [∀ i, Field (K i)] [∀ i, Fintype (K i)]
  [∀ i, Field (F i)]
  {H : ∀ i, Graph (V i) (E i) (D i)} {k : I → ℕ}
  {v : ∀ i, Numbering (V i)} {e : ∀ i, Numbering (E i)} {d : ∀ i, Numbering (D i)}
  {z : ∀ i, Numbering (K i)} {f : ∀ i, Numbering (F i)}
  {p : ∀ i, PlacedGraph (H i) (K i) (k i)}

theorem WordTime.truthImplies {a b : I → Prop}
    (ha : WordTime x (fun i => [truthBit (a i)]))
    (hb : WordTime x (fun i => [truthBit (b i)])) :
    WordTime x (fun i => [truthBit (a i → b i)]) := by
  simpa only [not_and_not_right] using (ha.truthAnd hb.truthNot).truthNot

theorem PlacementTime.vectorDifferences (h : PlacementTime x v e z p)
    (g : GraphTime x v e d H) (field : FieldTime x f)
    {c : ∀ i, V i → Fin 2 → F i} (colors : MapTime x v (fun i => (f i).two) c) :
    MapTime x (fun i => (p i).t) (fun i => (f i).two)
      (fun i t => c i ((p i).copy.owner (.inr ((p i).right.i t))) -
        c i ((p i).copy.owner (.inl ((p i).left.i t)))) := by
  refine MapTime.build _ h.size field.size.two ?_
  intro J B _ y s t env ht
  have fld := field.pull s env
  have verts := g.verts.pull s env
  have leftSize := h.left.size.pull s env
  have rightSize := h.right.size.pull s env
  have left := (h.left.proj.pull s env).apply leftSize ht
  have right := (h.right.proj.pull s env).apply rightSize ht
  have owner := h.owner.pull s env
  have paint := colors.pull s env
  exact ValueTime.subTwo fld
    (paint.apply fld.size.two (owner.apply verts (ValueTime.inr leftSize right)))
    (paint.apply fld.size.two (owner.apply verts (left.inl (f := fun j => (p (s j)).z))))

theorem PlacementTime.vectorRows [∀ i, DecidableEq (V i)] (h : PlacementTime x v e z p)
    (g : GraphTime x v e d H) (field : FieldTime x f)
    {test : ∀ i, E i → (Fin 2 → F i) → Prop}
    (edges : TestTime x (fun i => (e i).prod (f i).two) (fun i a => test i a.1 a.2)) :
    TestTime x (fun i => (p i).t.prod (f i).two)
      (fun i a => rowTest (p i).copy (test i) a.1 a.2) := by
  refine TestTime.build _ (h.size.prod field.size.two) ?_
  intro J B _ y s pair env hpair
  have fld := field.pull s env
  have t := hpair.fst fld.size.two
  have a := hpair.snd fld.size.two
  have sz := h.size.pull s env
  have count := g.edges.pull s env
  have whereAt : TestTime y (fun j => e (s j))
      (fun j b => (p (s j)).copy.place b = (pair j).1) := by
    refine TestTime.build _ count ?_
    intro L G _ w r b old hb
    exact (((h.place.pull s env).pull r old).apply (sz.pull r old) hb).eq (t.pull r old)
  have notPlaced : WordTime y (fun j => [truthBit ((pair j).1 ∉ Set.range (p (s j)).copy.place)]) :=
    (whereAt.any count).truthNot
  refine (notPlaced.truthImplies (a.eq fld.zeroTwo)).truthAnd (TestTime.all ?_ count)
  refine TestTime.build _ count ?_
  intro L G _ w r b old hb
  have input := old.trans (env.reindex r)
  let m := s ∘ r
  have ops := fld.pull r old
  have verts := g.verts.pull m input
  have left := (h.left.proj.pull m input).apply (h.left.size.pull m input) (t.pull r old)
  have owner := (h.owner.pull m input).apply verts (left.inl (f := fun j => (p (m j)).z))
  have src := (g.src.pull m input).apply verts hb
  have arg := a.pull r old
  have value := ValueTime.iteProp (owner.eq src) arg (ValueTime.negTwo ops arg)
  exact ((whereAt.pull r old).apply hb).truthImplies
    ((edges.pull m input).apply (hb.pair value ops.size.two))

#print axioms WordTime.truthImplies
#print axioms PlacementTime.vectorDifferences
#print axioms PlacementTime.vectorRows

end Andreev.Bit
