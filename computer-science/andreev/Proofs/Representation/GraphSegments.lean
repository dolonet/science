import ArmSets
import OrbitLinks

namespace Andreev.Bit

open Andreev.Word Andreev.Network Andreev.Routing Finset

variable {V E D K : Type} [Field K] [DecidableEq K] [Fintype V] [Fintype E]

/-- Every address in an arm or middle belongs to a common bounded set
of admissible addresses. The set serves only as a size certificate. -/
def Covered (c : K) (B : ℕ) (R : V → Finset (Option K)) (M : E → Finset (Option K)) : Prop :=
  ∃ F : Finset (Option K), F.card ≤ Fintype.card (Port E) * (2 * B) ∧
    (∀ i ∈ F, Good c i) ∧ (∀ v, R v ⊆ F) ∧ ∀ e, M e ⊆ F

theorem pathSegments (H : Graph V E D) (idx : Node V E ↪ K) {c : K} (hc : c ≠ 0)
    {B : ℕ} (g : K → Option K) (P : Port E → Finset (Option K))
    (h : ∀ i, g (idx (start H i)) ∈ P i ∧ g (idx (finish H i)) ∈ P i ∧
      Joined c (P i) ∧ (P i).card ≤ 2 * B)
    (hs : safePaths (idx ∘ start H) (idx ∘ finish H) c P) :
    ∃ R M, Segments H LEnd (REnd c) R M ∧ Covered c B R M ∧
      (∀ v y, y ∈ R v ↔ ∃ k, armVertex H k = v ∧ y ∈ P (.inl k)) ∧
      (∀ e, M e = P (.inr e)) := by
  have meet (i j) (hm : Meets LEnd (REnd c) (P i) (P j)) :
      start H i = start H j ∨ start H i = finish H j ∨
      finish H i = start H j ∨ finish H i = finish H j := by
    by_contra hn
    push_neg at hn
    exact orbit_separate hc (hs.2 i j
      ⟨fun e => hn.1 (idx.injective e), fun e => hn.2.1 (idx.injective e),
        fun e => hn.2.2.1 (idx.injective e), fun e => hn.2.2.2 (idx.injective e)⟩) hm
  obtain ⟨R,M,seg,hr,hm,arms,mid⟩ := explicit_arms H LEnd (REnd c) P (g ∘ idx)
    (fun i => ⟨(h i).1,(h i).2.1,orbit_linked hc (h i).2.2.1⟩) meet
  refine ⟨R,M,seg,⟨univ.biUnion P,?_,?_,?_,?_⟩,arms,mid⟩
  · simpa only [card_univ] using card_biUnion_le_card_mul univ P (2*B) (fun i _ => (h i).2.2.2)
  · intro y hy
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp hy
    exact hs.1 j y hj
  · intro v y hy
    obtain ⟨j,hj⟩ := hr v y hy
    exact mem_biUnion.mpr ⟨j,mem_univ _,hj⟩
  · intro e y hy
    obtain ⟨j,hj⟩ := hm e y hy
    exact mem_biUnion.mpr ⟨j,mem_univ _,hj⟩

#print axioms Covered
#print axioms pathSegments

end Andreev.Bit
