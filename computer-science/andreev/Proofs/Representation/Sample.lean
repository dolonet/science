import CollisionMass

namespace Andreev.Routing

open scoped Finset

/-- Dropping the slot of an injective assignment costs at most 64 choices per pair. -/
theorem sample_of_embedding {K X : Type} [Fintype K] [DecidableEq X]
    (S : Finset X) (index : K ↪ (↥S × Fin 8))
    (P : X × X → Prop) [DecidablePred P] :
    (Finset.univ.filter fun p : K × K => P ((index p.1).1.val, (index p.2).1.val)).card ≤
      64 * ((S ×ˢ S).filter P).card := by
  let g (a : K) : X := (index a).1.val
  let domain := Finset.univ.filter fun p : K × K => P (g p.1, g p.2)
  let target := (S ×ˢ S).filter P
  let encode (p : ↥domain) : ↥target × (Fin 8 × Fin 8) :=
    (⟨(g p.val.1, g p.val.2), Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨(index p.val.1).1.property, (index p.val.2).1.property⟩,
        (Finset.mem_filter.mp p.property).2⟩⟩,
      ((index p.val.1).2, (index p.val.2).2))
  have hinj : Function.Injective encode := by
    intro p q hpq
    have hlabels : (g p.val.1, g p.val.2) = (g q.val.1, g q.val.2) :=
      congrArg (fun z : ↥target × (Fin 8 × Fin 8) => z.1.val) hpq
    have hslots : ((index p.val.1).2, (index p.val.2).2) =
        ((index q.val.1).2, (index q.val.2).2) := congrArg Prod.snd hpq
    apply Subtype.ext
    apply Prod.ext
    · exact index.injective (Prod.ext (Subtype.ext (congrArg Prod.fst hlabels))
        (congrArg (fun slots : Fin 8 × Fin 8 => slots.1) hslots))
    · exact index.injective (Prod.ext (Subtype.ext (congrArg Prod.snd hlabels))
        (congrArg (fun slots : Fin 8 × Fin 8 => slots.2) hslots))
  change domain.card ≤ 64 * target.card
  simpa [Fintype.card_prod, Nat.mul_comm] using Fintype.card_le_of_injective encode hinj

/-- Assign labels in the sampled set so that pairs have at most 64 possible slot pairs. -/
theorem sample {K X : Type} [Fintype K] [DecidableEq K] [Fintype X] [DecidableEq X]
    (S : Finset X) (h : Fintype.card K ≤ 8 * S.card) :
    ∃ g : K → X, (∀ a, g a ∈ S) ∧ ∀ (P : X × X → Prop) [DecidablePred P],
      (Finset.univ.filter fun p : K × K => P (g p.1, g p.2)).card ≤
        64 * ((S ×ˢ S).filter P).card := by
  have hcapacity : Fintype.card K ≤ Fintype.card (↥S × Fin 8) := by
    simpa [Fintype.card_prod, Nat.mul_comm] using h
  obtain ⟨index⟩ := Function.Embedding.nonempty_of_card_le hcapacity
  exact ⟨fun a => (index a).1.val, fun a => (index a).1.property,
    fun P _ => sample_of_embedding S index P⟩

end Andreev.Routing

#print axioms Andreev.Routing.sample
#print axioms Andreev.Routing.sample_of_embedding
