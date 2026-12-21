import NodeTime
import SelectPaths

namespace Andreev.Bit

open Andreev.Network Andreev.Routing

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {V E D X : I → Type} {v : ∀ i, Numbering (V i)} {e : ∀ i, Numbering (E i)}
  {d : ∀ i, Numbering (D i)} {H : ∀ i, Graph (V i) (E i) (D i)}
  {z : ∀ i, Numbering (X i)} {P : ∀ i, Port (E i) → Finset (X i)}
  {R : ∀ i, V i → Finset (X i)} {M : ∀ i, E i → Finset (X i)}

theorem SizeTime.embed [∀ i, Fintype (V i)] [∀ i, Fintype (X i)]
    (src : SizeTime x v) (tgt : SizeTime x z) (room : ∀ i, Fintype.card (V i) ≤ Fintype.card (X i)) :
    ∃ f : ∀ i, V i ↪ X i, MapTime x v z (fun i a => f i a) := by
  have bound (i : I) := (v i).size_card.le.trans ((room i).trans (z i).size_card.ge)
  let f (i : I) := (v i).elem.symm.toEmbedding.trans
    ((Fin.castLEEmb (bound i)).trans (z i).elem.toEmbedding)
  refine ⟨f,MapTime.build _ src tgt ?_⟩
  intro J B _ y s a _env ha
  refine ha.congr (fun _ => rfl) ?_
  intro j
  simp [f,Numbering.rank]

theorem GraphTime.armSets (h : GraphTime x v e d H) (size : SizeTime x z)
    (hp : TestTime x (fun i => (portNum (e i)).prod (z i)) (fun i p => p.2 ∈ P i p.1))
    (hr : ∀ i a y, y ∈ R i a ↔ ∃ k, armVertex (H i) k = a ∧ y ∈ P i (.inl k))
    (hm : ∀ i a, M i a = P i (.inr a)) :
    TestTime x (fun i => (v i).prod (z i)) (fun i p => p.2 ∈ R i p.1) ∧
    TestTime x (fun i => (e i).prod (z i)) (fun i p => p.2 ∈ M i p.1) := by
  have bits : SizeTime x (fun _ => Numbering.bool) := WordTime.fixed x (marks 2)
  have count := h.edges.prod bits
  constructor
  · refine TestTime.build _ (h.verts.prod size) ?_
    intro J B _ y s p env arg
    have sz := size.pull s env
    have a := arg.fst sz
    have t := arg.snd sz
    have test : TestTime y (fun j => (e (s j)).prod Numbering.bool)
        (fun j k => armVertex (H (s j)) k = (p j).1 ∧ (p j).2 ∈ P (s j) (.inl k)) := by
      refine TestTime.build _ (count.pull s env) ?_
      intro T C _ w u k old val
      have base := old.trans (env.reindex u)
      have loc := (h.armVertexTime.pull (s ∘ u) base).apply (h.verts.pull (s ∘ u) base) val
      have check := loc.eq (a.pull u old)
      have left : ValueTime w (fun l => portNum (e (s (u l)))) (fun l => .inl (k l)) := val.inl
      exact check.truthAnd ((hp.pull (s ∘ u) base).apply
        (left.pair (t.pull u old) (sz.pull u old)))
    refine (test.any (count.pull s env)).congr (fun _ => rfl) ?_
    intro j
    simp only [hr]
  · refine TestTime.build _ (h.edges.prod size) ?_
    intro J B _ y s p env arg
    have sz := size.pull s env
    have right := ValueTime.inr (count.pull s env) (arg.fst sz)
    refine ((hp.pull s env).apply (right.pair (arg.snd sz) sz)).congr (fun _ => rfl) ?_
    intro j
    simp only [hm]

#print axioms SizeTime.embed
#print axioms GraphTime.armSets

end Andreev.Bit
