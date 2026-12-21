import Trim

namespace Andreev.Routing

open Andreev.Network

/-- The selected addresses consist of connected copy regions and designated
comparison edges. The copy map records the designated address of each edge
and the ownership of each trimmed vertex. -/
theorem explicit_region_copy {V E I A Y Z : Type} [DecidableEq Y] [DecidableEq Z]
    {H : Graph V E I} (l : A → Y) (r : A → Z) (R : V → Finset A)
    (d : E ↪ A) (F : Finset A)
    (h : Regions (fun i => Sum.inl (l i)) (fun i => Sum.inr (r i)) R)
    (he : ∀ e, Crosses H (fun i => Sum.inl (l i)) (fun i => Sum.inr (r i)) R e (d e))
    (hf : ∀ i, i ∈ F ↔
      (∃ v, i ∈ R v) ∨
        i ∈ Set.range d) :
    ∃ M : CopyMap H (trimLeft F l r) (trimRight F l r),
      (∀ e, (M.place e).val = d e) ∧
      (∀ b v, AtVertex (fun i => Sum.inl (l i)) (fun i => Sum.inr (r i))
        (R v) (Sum.map Subtype.val Subtype.val b) ↔ v = M.owner b) := by
  let s : A → Y ⊕ Z := fun i => Sum.inl (l i)
  let t : A → Y ⊕ Z := fun i => Sum.inr (r i)
  let B := (↥(F.image l)) ⊕ (↥(F.image r))
  let left : ↥F → B := trimLeft F l r
  let right : ↥F → B := trimRight F l r
  let embed : B → Y ⊕ Z := Sum.map Subtype.val Subtype.val
  have embed_injective : Function.Injective embed :=
    Sum.map_injective.mpr ⟨Subtype.val_injective, Subtype.val_injective⟩
  let place : E ↪ ↥F :=
    ⟨fun e => ⟨d e, (hf (d e)).2 (Or.inr ⟨e, rfl⟩)⟩,
      fun _ _ hab => d.injective (congrArg Subtype.val hab)⟩
  have in_region {v : V} {i : A} (hi : i ∈ R v) :
      AtVertex s t (R v) (s i) ∧ AtVertex s t (R v) (t i) :=
    ⟨⟨i, hi, Or.inl rfl⟩, ⟨i, hi, Or.inr rfl⟩⟩
  have unique_region {v w : V} {x : Y ⊕ Z}
      (hv : AtVertex s t (R v) x) (hw : AtVertex s t (R w) x) : v = w :=
    h.2 v w ⟨x, hv, hw⟩
  -- Looplessness makes the addresses used within regions disjoint from the
  -- designated comparison addresses.
  have region_not_comparison {v : V} {i : A} (hi : i ∈ R v) :
      i ∉ Set.range d := by
    rintro ⟨e, rfl⟩
    obtain ⟨hl, hr⟩ := in_region hi
    rcases he e with ⟨hs, hd⟩ | ⟨hd, hs⟩
    · exact H.loopless e ((unique_region hs hl).trans (unique_region hr hd))
    · exact H.loopless e ((unique_region hs hr).trans (unique_region hl hd))
  have endpoints (i : ↥F) :
      (∃ v, AtVertex s t (R v) (s i)) ∧ (∃ v, AtVertex s t (R v) (t i)) := by
    rcases (hf i).1 i.property with ⟨v, hv⟩ | ⟨e, hde⟩
    · exact ⟨⟨v, (in_region hv).1⟩, ⟨v, (in_region hv).2⟩⟩
    · change d e = i.val at hde
      rw [← hde]
      rcases he e with ⟨hs, hd⟩ | ⟨hd, hs⟩
      · exact ⟨⟨H.src e, hs⟩, ⟨H.dst e, hd⟩⟩
      · exact ⟨⟨H.dst e, hd⟩, ⟨H.src e, hs⟩⟩
  have exists_region (x : B) : ∃ v, AtVertex s t (R v) (embed x) := by
    rcases x with ⟨y, hy⟩ | ⟨z, hz⟩
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
      exact (endpoints ⟨i, hi⟩).1
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz
      exact (endpoints ⟨i, hi⟩).2
  let owner : B → V := fun x => Classical.choose (exists_region x)
  have owner_mem (x : B) : AtVertex s t (R (owner x)) (embed x) :=
    Classical.choose_spec (exists_region x)
  have owner_eq {x : B} {v : V} (hv : AtVertex s t (R v) (embed x)) : owner x = v :=
    unique_region (owner_mem x) hv
  let M : CopyMap H left right := by
    refine {
      place := place
      owner := owner
      covers := ?_
      ends := ?_
      same := ?_
      propagate := ?_ }
    · intro v
      obtain ⟨i, hi⟩ := (h.1 v).1
      let row : ↥F := ⟨i, (hf i).2 (Or.inl ⟨v, hi⟩)⟩
      exact ⟨left row, owner_eq (in_region hi).1⟩
    · intro e
      rcases he e with ⟨hs, hd⟩ | ⟨hd, hs⟩
      · exact Or.inl ⟨owner_eq hs, owner_eq hd⟩
      · exact Or.inr ⟨owner_eq hd, owner_eq hs⟩
    · intro i hi
      rcases (hf i).1 i.property with ⟨v, hv⟩ | ⟨e, hde⟩
      · exact (owner_eq (x := left i) (in_region hv).1).trans
          (owner_eq (x := right i) (in_region hv).2).symm
      · exact (hi ⟨e, Subtype.ext hde⟩).elim
    · intro P invariant x y hxy hx
      -- Extend the predicate to the ambient sum along the trimming embedding.
      let Q (z : Y ⊕ Z) : Prop := ∃ b : B, embed b = z ∧ P b
      have restrict (b : B) : Q (embed b) ↔ P b := by
        constructor
        · rintro ⟨a, hab, ha⟩
          rwa [embed_injective hab] at ha
        · intro hb
          exact ⟨b, rfl, hb⟩
      have region_invariant : ∀ i ∈ R (owner x), Q (s i) ↔ Q (t i) := by
        intro i hi
        let row : ↥F := ⟨i, (hf i).2 (Or.inl ⟨owner x, hi⟩)⟩
        have hrow : row ∉ Set.range place := by
          rintro ⟨e, hde⟩
          exact region_not_comparison hi ⟨e, congrArg Subtype.val hde⟩
        exact (restrict (left row)).trans ((invariant row hrow).trans (restrict (right row)).symm)
      have hy : AtVertex s t (R (owner x)) (embed y) := hxy.symm ▸ owner_mem y
      exact (restrict y).1
        ((h.1 (owner x)).2 Q region_invariant (embed x) (embed y) (owner_mem x) hy
          ((restrict x).2 hx))
  refine ⟨M, fun _ => rfl, ?_⟩
  intro b v
  change AtVertex s t (R v) (embed b) ↔ v = owner b
  exact ⟨fun hv => (owner_eq hv).symm, fun hv => hv.symm ▸ owner_mem b⟩

/-- Contracting each copy region gives the original comparison graph. -/
theorem region_copy {V E I A Y Z : Type} [DecidableEq Y] [DecidableEq Z]
    {H : Graph V E I} (l : A → Y) (r : A → Z) (R : V → Finset A)
    (d : E ↪ A) (F : Finset A)
    (h : Regions (fun i => Sum.inl (l i)) (fun i => Sum.inr (r i)) R)
    (he : ∀ e, Crosses H (fun i => Sum.inl (l i)) (fun i => Sum.inr (r i)) R e (d e))
    (hf : ∀ i, i ∈ F ↔ (∃ v, i ∈ R v) ∨ i ∈ Set.range d) :
    Nonempty (CopyMap H (trimLeft F l r) (trimRight F l r)) := by
  obtain ⟨M, _, _⟩ := explicit_region_copy l r R d F h he hf
  exact ⟨M⟩

#print axioms explicit_region_copy
#print axioms region_copy

end Andreev.Routing
