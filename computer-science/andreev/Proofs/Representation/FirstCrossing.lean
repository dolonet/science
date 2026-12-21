import GrowTime
import GrowStop
import SegmentTime

namespace Andreev.Bit

open Andreev.Network Andreev.Routing

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {V E D K : I → Type} [∀ i, Field (K i)] [∀ i, DecidableEq (K i)]
  {v : ∀ i, Numbering (V i)} {e : ∀ i, Numbering (E i)}
  {d : ∀ i, Numbering (D i)} {z : ∀ i, Numbering (K i)}
  {H : ∀ i, Graph (V i) (E i) (D i)} {c : ∀ i, K i}
  {U R : ∀ i, V i → Finset (Option (K i))}
  {M : ∀ i, E i → Finset (Option (K i))}

theorem TestTime.firstMap {p : ∀ i, E i → V i → Prop}
    (test : TestTime x (fun i => (e i).prod (v i)) (fun i j => p i j.1 j.2))
    (src : SizeTime x e) (tgt : SizeTime x v) (ex : ∀ i j, ∃ t, p i j t) :
    ∃ f : ∀ i, E i → V i, MapTime x e v f ∧ ∀ i j, p i j (f i j) := by
  refine ⟨fun i j => (v i).first _ (ex i j),?_,fun i j => (v i).first_spec _ _⟩
  refine MapTime.build _ src tgt ?_
  intro J B _ y s j env arg
  have n := tgt.pull s env
  have row : TestTime y (fun k => v (s k)) (fun k => p (s k) (j k)) := by
    refine TestTime.build _ n ?_
    intro T C _ w u a old val
    have tab := (test.pull s env).pull u old
    exact tab.apply ((arg.pull u old).pair val (n.pull u old))
  exact row.first n (fun k => ex (s k) (j k))

theorem GraphTime.expanded [∀ i, Fintype (V i)] [∀ i, Fintype (K i)] [∀ i, DecidableEq (V i)]
    (h : GraphTime x v e d H) (field : FieldTime x z)
    (hc : ValueTime x z c) (nz : ∀ i, c i ≠ 0)
    (hr : TestTime x (fun i => (v i).prod (z i).option) (fun i p => p.2 ∈ R i p.1))
    (hm : TestTime x (fun i => (e i).prod (z i).option) (fun i p => p.2 ∈ M i p.1))
    (seg : ∀ i, Segments (H i) LEnd (REnd (c i)) (R i) (M i)) :
    ∃ (U : ∀ i, V i → Finset (Option (K i))) (f : ∀ i, E i ↪ Option (K i)),
      TestTime x (fun i => (v i).prod (z i).option) (fun i p => p.2 ∈ U i p.1) ∧
      MapTime x e (fun i => (z i).option) (fun i a => f i a) ∧
      ∀ i, Regions LEnd (REnd (c i)) (U i) ∧
        (∀ w a, a ∈ U i w → a ∈ R i w ∨ ∃ b, a ∈ M i b) ∧
        ∀ j, f i j ∈ M i j ∧ Crosses (H i) LEnd (REnd (c i)) (U i) j (f i j) := by
  let regions (i : I) := growState ((e i).prod (z i).option) (H i) LEnd (REnd (c i))
    (M i) (R i) (Fintype.card (V i) * Fintype.card (Option (K i)))
  have ok (i : I) := growState_correct ((e i).prod (z i).option) (seg i)
  have time := h.growMany field hc nz hr hm
  have check := h.crossTest field hc nz time hm
  obtain ⟨g,hg,hit⟩ := TestTime.firstMap (p := fun i j a => a ∈ M i j ∧
    Crosses (H i) LEnd (REnd (c i)) (regions i) j a) check h.edges field.size.option
      (fun i => (ok i).2.2)
  have inj (i : I) : Function.Injective (g i) := by
    intro a b eq
    exact (seg i).eq_of_shared_address (hit i a).1 (eq.symm ▸ (hit i b).1)
  exact ⟨regions,fun i => ⟨g i,inj i⟩,time,hg,fun i => ⟨(ok i).1,(ok i).2.1,hit i⟩⟩

#print axioms TestTime.firstMap
#print axioms GraphTime.expanded

end Andreev.Bit
