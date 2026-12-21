import TreeForest
import TimedPlacement

namespace Andreev.Bit

open Andreev.Network Andreev.Routing

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {V E D K : I → Type} [∀ i, Fintype (V i)] [∀ i, Fintype (E i)] [∀ i, Fintype (K i)]
  [∀ i, Field (K i)] [∀ i, DecidableEq (K i)] [∀ i, DecidableEq (V i)]
  {v : ∀ i, Numbering (V i)} {e : ∀ i, Numbering (E i)} {d : ∀ i, Numbering (D i)}
  {z : ∀ i, Numbering (K i)} {H : ∀ i, Graph (V i) (E i) (D i)}
  {c : ∀ i, K i} {B : I → ℕ}
  {R : ∀ i, V i → Finset (Option (K i))} {M : ∀ i, E i → Finset (Option (K i))}

/-- A placement in the orbit graph. All internal edges lie in trees and
the distinguished edges have mutually disjoint endpoint sets. -/
structure ForestPlacement {V E D K : Type} [Fintype V] [Fintype E] [Field K] [DecidableEq K]
    (H : Graph V E D) (c : K) (B : ℕ) (U : V → Finset (Option K)) (f : E ↪ Option K) : Prop where
  regions : Regions LEnd (REnd c) U
  trees : ∀ w, CutTree LEnd (REnd c) (U w)
  joins : ∀ j, Crosses H LEnd (REnd c) U j (f j)
  separate : ∀ j k a, (LEnd (f j) = a ∨ REnd c (f j) = a) →
    (LEnd (f k) = a ∨ REnd c (f k) = a) → j = k
  bound : (kept U f).card ≤ Fintype.card (Port E) * (2 * B)
  good : ∀ a ∈ kept U f, Good c a

theorem GraphTime.trimForest (h : GraphTime x v e d H) (field : FieldTime x z)
    (hc : ValueTime x z c) (nz : ∀ i, c i ≠ 0)
    (hr : TestTime x (fun i => (v i).prod (z i).option) (fun i p => p.2 ∈ R i p.1))
    (hm : TestTime x (fun i => (e i).prod (z i).option) (fun i p => p.2 ∈ M i p.1))
    (seg : ∀ i, Segments (H i) LEnd (REnd (c i)) (R i) (M i) ∧ Covered (c i) (B i) (R i) (M i)) :
    ∃ (U : ∀ i, V i → Finset (Option (K i))) (f : ∀ i, E i ↪ Option (K i)),
      TestTime x (fun i => (v i).prod (z i).option) (fun i p => p.2 ∈ U i p.1) ∧
      MapTime x e (fun i => (z i).option) (fun i a => f i a) ∧
      TestTime x (fun i => (z i).option) (fun i a => a ∈ kept (U i) (f i)) ∧
      ∀ i, ForestPlacement (H i) (c i) (B i) (U i) (f i) := by
  obtain ⟨W,f,hw,hf,valid⟩ := h.expanded field hc nz hr hm (fun i => (seg i).1)
  obtain ⟨U,hu,sub⟩ := field.forest hc nz h.verts hw (fun i => (valid i).1)
  refine ⟨U,f,hu,hf,hu.keptRows hf h.verts h.edges field.size.option,?_⟩
  intro i
  have allowed (w a) (ha : a ∈ U i w) := (valid i).2.1 w a (((sub i).2 w).1 ha)
  have cross (j) : f i j ∈ M i j ∧ Crosses (H i) LEnd (REnd (c i)) (U i) j (f i j) := by
    have eq (w a) := ((sub i).2 w).2.2 a
    simpa only [Crosses, eq] using (valid i).2.2 j
  have bound := keepCopy (seg i).2 (sub i).1 allowed cross
  refine ⟨(sub i).1,fun w => ((sub i).2 w).2.1,fun j => (cross j).2,?_,
    bound.2.1,bound.2.2.1⟩
  intro j k a ha hb
  exact (seg i).1.separate j k ⟨a,⟨f i j,(cross j).1,ha⟩,⟨f i k,(cross k).1,hb⟩⟩

#print axioms ForestPlacement
#print axioms GraphTime.trimForest

end Andreev.Bit
