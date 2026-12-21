import VectorRows
import EdgePalette

namespace Andreev.Bit

open Andreev.Network Andreev.Comparison Andreev.Trace

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {V E D K F : I → Type} [∀ i, Field (K i)] [∀ i, Fintype (K i)]
  [∀ i, Field (F i)] [∀ i, DecidableEq (V i)] [∀ i, DecidableEq (F i)]
  {H : ∀ i, Graph (V i) (E i) (D i)} {k m : I → ℕ}
  {v : ∀ i, Numbering (V i)} {e : ∀ i, Numbering (E i)} {d : ∀ i, Numbering (D i)}
  {z : ∀ i, Numbering (K i)} {f : ∀ i, Numbering (F i)}
  {p : ∀ i, PlacedGraph (pinGraph (H i)) (K i) (m i)}

abbrev PlacedGraph.vectorSpace {A B C R : Type} [Field R] [Fintype R]
    {j : ℕ} {a : Graph A B C} (q : PlacedGraph a R j) (G : Type) [Field G] :=
  labels G (Fin 2 → G) q.left.i q.right.i

/-- Turn the linear readout into the table of the original graph, removing
both the palette constraints and the auxiliary copies from the input. -/
theorem PlacementTime.vectorTable
    (h : PlacementTime x v (fun i => pinNum (v i) (e i) (H i)) z p)
    (g : GraphTime x v e d H) (field : FieldTime x z) (prime : FieldTime x f)
    {a : ∀ i, VectorTable (fun t => (p i).addr t) ((p i).vectorSpace (F i)) (k i)}
    (time : VectorTableTime x z (fun i => (p i).t) f a) :
    ∃ r : ∀ i, GraphTable (H i) (K i) (k i), GraphTableTime x v d z r := by
  obtain ⟨enc,palette⟩ := prime.palette
  have edges := g.pinTests (enc := enc) prime palette
  have pass := h.vectorRows (test := fun i => pinTest (H i) (enc i)) g.pins prime edges
  choose r δ addresses marked bits encode diff using fun i =>
    (a i).graph (enc i) (p i).copy (p i).addr.injective
  have data := h.place.comp g.pins.data g.inputs g.pins.edges h.size
  refine ⟨r,?_,?_,?_,?_⟩
  · simp only [addresses]
    exact h.addr.comp data g.inputs h.size field.size
  · simp only [marked]
    refine TestTime.build _ (field.size.prod field.size) ?_
    intro J B _ w s pair env value
    have size := field.size.pull s env
    have cells := (time.cells.pull s env).apply value
    refine cells.truthAnd (TestTime.all ?_ (h.size.pull s env))
    refine TestTime.build _ (h.size.pull s env) ?_
    intro L G _ u l t old ht
    have input := old.trans (env.reindex l)
    let m := s ∘ l
    have fs := size.pull l old
    have ps := prime.size.pull m input
    have point := (h.addr.pull m input).apply fs ht
    have symbol := (value.snd size).pull l old
    have read := (time.read.pull m input).apply fs ps.two ht symbol
    exact (point.eq ((value.fst size).pull l old)).truthImplies
      ((pass.pull m input).apply (ht.pair read ps.two))
  · simp only [bits, decide_eq_true_eq]
    refine TestTime.build _ (g.inputs.prod field.size) ?_
    intro J B _ w s pair env value
    have size := field.size.pull s env
    have ps := prime.pull s env
    have row := (data.pull s env).apply (h.size.pull s env) (value.fst size)
    have read := (time.read.pull s env).apply size ps.size.two row (value.snd size)
    exact (read.eq ps.zeroTwo).truthNot
  · intro J G _ w s c env paint
    simp only [encode]
    refine time.forward J s (fun j => δ (s j) (c j)) env ?_
    have deq (j : J) : (δ (s j) (c j)).val = fun t => enc (s j) ((c j).val ((p (s j)).copy.owner (.inr ((p (s j)).right.i t)))) - enc (s j) ((c j).val ((p (s j)).copy.owner (.inl ((p (s j)).left.i t)))) := funext (diff _ _)
    simp only [deq]
    have colors := (palette.pull s env).comp paint (g.verts.pull s env)
      colorTimeField.size (prime.size.pull s env).two
    have timed := (h.pull s env).vectorDifferences (g.pins.pull s env) (prime.pull s env) colors
    simpa only [Function.comp_apply] using timed

#print axioms PlacedGraph.vectorSpace
#print axioms PlacementTime.vectorTable

end Andreev.Bit
