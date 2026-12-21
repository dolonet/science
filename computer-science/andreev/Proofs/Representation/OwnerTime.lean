import KeptTime

namespace Andreev.Bit

open Andreev.Network Andreev.Routing

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {K V Y Z : I → Type} [∀ i, Field (K i)] [∀ i, DecidableEq (K i)]
  {e : ∀ i, Numbering (K i)} {v : ∀ i, Numbering (V i)} {c : ∀ i, K i}
  {U : ∀ i, V i → Finset (Option (K i))}
  {y : ∀ i, Numbering (Y i)} {z : ∀ i, Numbering (Z i)}
  {l : ∀ i, Y i → Option (K i)} {r : ∀ i, Z i → Option (K i)}
  {owner : ∀ i, Y i ⊕ Z i → V i}

theorem FieldTime.owners (field : FieldTime x e) (hc : ValueTime x e c) (nz : ∀ i, c i ≠ 0)
    (n : SizeTime x v)
    (hu : TestTime x (fun i => (v i).prod (e i).option) (fun i p => p.2 ∈ U i p.1))
    (ny : SizeTime x y) (nz' : SizeTime x z)
    (hl : MapTime x y (fun i => (e i).option) l)
    (hr : MapTime x z (fun i => (e i).option) r)
    (left : ∀ i a w, AtVertex LEnd (REnd (c i)) (U i w) (LEnd (l i a)) ↔ w = owner i (.inl a))
    (right : ∀ i a w, AtVertex LEnd (REnd (c i)) (U i w) (REnd (c i) (r i a)) ↔
      w = owner i (.inr a)) :
    MapTime x (fun i => (y i).sum (z i)) v owner := by
  refine MapTime.sumDom ny nz' n ?_ ?_
  · refine MapTime.build _ ny n ?_
    intro J B _ u s a env arg
    have size := n.pull s env
    have loc := (hl.pull s env).apply (field.size.option.pull s env) arg
    refine TestTime.unique ?_ size (fun j => left (s j) (a j))
    refine TestTime.build _ size ?_
    intro T C _ b f w old val
    have base := old.trans (env.reindex f)
    exact (field.pull (s ∘ f) base).atLeft (hc.pull (s ∘ f) base) (fun i => nz (s (f i)))
      (hu.pull (s ∘ f) base) val (loc.pull f old)
  · refine MapTime.build _ nz' n ?_
    intro J B _ u s a env arg
    have size := n.pull s env
    have loc := (hr.pull s env).apply (field.size.option.pull s env) arg
    refine TestTime.unique ?_ size (fun j => right (s j) (a j))
    refine TestTime.build _ size ?_
    intro T C _ b f w old val
    have base := old.trans (env.reindex f)
    exact (field.pull (s ∘ f) base).atRight (hc.pull (s ∘ f) base) (fun i => nz (s (f i)))
      (hu.pull (s ∘ f) base) val (loc.pull f old)

#print axioms FieldTime.owners

end Andreev.Bit
