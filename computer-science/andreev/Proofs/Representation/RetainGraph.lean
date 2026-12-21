import Retained

namespace Andreev.Bit

open Andreev.Network Andreev.Routing

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {V E D K : I → Type} [∀ i, Fintype (V i)] [∀ i, Fintype (E i)] [∀ i, Fintype (K i)]
  [∀ i, Field (K i)] [∀ i, DecidableEq (K i)] [∀ i, DecidableEq (V i)]
  {v : ∀ i, Numbering (V i)} {e : ∀ i, Numbering (E i)} {d : ∀ i, Numbering (D i)}
  {z : ∀ i, Numbering (K i)} {H : ∀ i, Graph (V i) (E i) (D i)}
  {c : ∀ i, K i} {B : I → ℕ}
  {R : ∀ i, V i → Finset (Option (K i))} {M : ∀ i, E i → Finset (Option (K i))}

theorem GraphTime.retain (h : GraphTime x v e d H) (field : FieldTime x z)
    (hc : ValueTime x z c) (nz : ∀ i, c i ≠ 0)
    (hr : TestTime x (fun i => (v i).prod (z i).option) (fun i p => p.2 ∈ R i p.1))
    (hm : TestTime x (fun i => (e i).prod (z i).option) (fun i p => p.2 ∈ M i p.1))
    (seg : ∀ i, Segments (H i) LEnd (REnd (c i)) (R i) (M i) ∧ Covered (c i) (B i) (R i) (M i)) :
    ∃ p : ∀ i, Retained (H i) (c i) (B i), RetainTime x v e z p := by
  obtain ⟨U,f,hu,hf,valid⟩ := h.expanded field hc nz hr hm (fun i => (seg i).1)
  have ok (i : I) := keepCopy (seg i).2 (valid i).1 (valid i).2.1 (valid i).2.2
  choose C place owner using fun i => (ok i).2.2.2
  have membership := hu.keptRows hf h.verts h.edges field.size.option
  have n := membership.sizeSubtype field.size.option
  have addr := membership.valTable field.size.option
  obtain ⟨y,l,ny,py,ly,eqL⟩ := field.orbitNumber field.one (fun _ => one_ne_zero) n addr
  obtain ⟨w,r,nw,pw,rw,eqR⟩ := field.orbitNumber hc nz n addr
  let p (i : I) : Retained (H i) (c i) (B i) :=
    ⟨kept (U i) (f i),(ok i).1,(ok i).2.1,(ok i).2.2.1,C i,
      (z i).option.subtype (fun a => a ∈ kept (U i) (f i)),y i,w i,l i,r i,eqL i,eqR i⟩
  refine ⟨p,⟨n,ny,nw,addr,py,pw,ly,rw,?_,?_⟩⟩
  · have eq : (fun i a => ((C i).place a).val) = (fun i a => f i a) := by
      funext i a
      exact place i a
    refine membership.liftMap h.edges field.size.option (g := fun i a => (C i).place a) ?_
    rw [eq]
    exact hf
  · have left := addr.comp ly ny n field.size.option
    have right := addr.comp rw nw n field.size.option
    refine field.owners hc nz h.verts hu ny nw left right (owner := fun i => (C i).owner) ?_ ?_
    · intro i a b
      change AtVertex LEnd (REnd (c i)) (U i b) (Sum.inl (orb 1 (l i a).val)) ↔ _
      rw [eqL]
      exact owner i (.inl a) b
    · intro i a b
      change AtVertex LEnd (REnd (c i)) (U i b) (Sum.inr (orb (c i) (r i a).val)) ↔ _
      rw [eqR]
      exact owner i (.inr a) b

#print axioms GraphTime.retain

end Andreev.Bit
