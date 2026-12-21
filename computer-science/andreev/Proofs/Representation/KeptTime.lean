import FirstCrossing
import RegionCopy

namespace Andreev.Bit

open Andreev.Network Andreev.Routing

def kept {V E X : Type} [Fintype V] [Fintype E] [DecidableEq X] (U : V → Finset X)
    (f : E ↪ X) := (Finset.univ.biUnion U) ∪ Finset.univ.image f

theorem mem_kept {V E X : Type} [Fintype V] [Fintype E] [DecidableEq X]
    (U : V → Finset X) (f : E ↪ X) (a : X) :
    a ∈ kept U f ↔ (∃ w, a ∈ U w) ∨ a ∈ Set.range f := by
  simp [kept,Set.mem_range]

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {V E X : I → Type} [∀ i, Fintype (V i)] [∀ i, Fintype (E i)] [∀ i, DecidableEq (X i)]
  {v : ∀ i, Numbering (V i)} {e : ∀ i, Numbering (E i)} {z : ∀ i, Numbering (X i)}
  {U : ∀ i, V i → Finset (X i)} {f : ∀ i, E i ↪ X i}

theorem TestTime.keptRows (h : TestTime x (fun i => (v i).prod (z i)) (fun i p => p.2 ∈ U i p.1))
    (hf : MapTime x e z (fun i a => f i a)) (nv : SizeTime x v) (ne : SizeTime x e)
    (nz : SizeTime x z) :
    TestTime x z (fun i a => a ∈ kept (U i) (f i)) := by
  refine TestTime.build _ nz ?_
  intro J B _ y s a env arg
  have n := nz.pull s env
  have left : TestTime y (fun j => v (s j)) (fun j w => a j ∈ U (s j) w) := by
    refine TestTime.build _ (nv.pull s env) ?_
    intro T C _ w u b old val
    have tab := (h.pull s env).pull u old
    exact tab.apply (val.pair (arg.pull u old) (n.pull u old))
  have right : TestTime y (fun j => e (s j)) (fun j t => f (s j) t = a j) := by
    refine TestTime.build _ (ne.pull s env) ?_
    intro T C _ w u b old val
    have tab := (hf.pull s env).pull u old
    exact (tab.apply (n.pull u old) val).eq (arg.pull u old)
  refine ((left.any (nv.pull s env)).truthOr (right.any (ne.pull s env))).congr
    (fun _ => rfl) ?_
  intro j
  simp only [mem_kept, Set.mem_range]

theorem TestTime.liftMap {S : ∀ i, Finset (X i)} {g : ∀ i, E i → ↥(S i)}
    (h : TestTime x z (fun i a => a ∈ S i)) (ne : SizeTime x e) (nz : SizeTime x z)
    (hg : MapTime x e z (fun i a => (g i a).val)) :
    MapTime x e (fun i => (z i).subtype (fun a => a ∈ S i)) g := by
  refine MapTime.build _ ne (h.sizeSubtype nz) ?_
  intro J B _ y s a env val
  have n := nz.pull s env
  exact (h.pull s env).subtype n ((hg.pull s env).apply n val)

#print axioms kept
#print axioms mem_kept
#print axioms TestTime.keptRows
#print axioms TestTime.liftMap

end Andreev.Bit
