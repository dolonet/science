import Risk

namespace Andreev.Routing

open Finset
open scoped Finset Classical

variable {K X : Type} [Fintype K] [DecidableEq X]

/-- Every route meeting the forbidden set visits at least one of its elements. -/
theorem forbidden_bound (r : K × K → Finset X) (F : Finset X) {M : ℕ}
    (hm : ∀ z, (Finset.univ.filter fun p => z ∈ r p).card ≤ M) :
    (forbidden r F).card ≤ F.card * M := by
  classical
  let visits (z : X) := univ.filter fun p => z ∈ r p
  have hcover : forbidden r F ⊆ F.biUnion visits := by
    intro p hp
    have hmeet : ¬ Disjoint (r p) F := (mem_filter.mp hp).2
    obtain ⟨z, hroute, hF⟩ := Finset.not_disjoint_iff.mp hmeet
    exact mem_biUnion.mpr ⟨z, hF, mem_filter.mpr ⟨mem_univ _, hroute⟩⟩
  exact (card_le_card hcover).trans (card_biUnion_le_card_mul F visits M fun z _ => hm z)

/-- For each first route, its visited neighborhoods form a forbidden set for the second. -/
theorem contacts_bound (r : K × K → Finset X) (touch : X → Finset X) {M L D : ℕ}
    (hm : ∀ z, (Finset.univ.filter fun p => z ∈ r p).card ≤ M)
    (hl : ∀ p, (r p).card ≤ L) (hd : ∀ z, (touch z).card ≤ D) :
    (contacts r touch).card ≤ Fintype.card K ^ 2 * (L * D * M) := by
  classical
  let candidates (p : K × K) := ({p} : Finset (K × K)) ×ˢ forbidden r ((r p).biUnion touch)
  have hcover : contacts r touch ⊆ univ.biUnion candidates := by
    intro p hp
    have hmeet : ¬ Disjoint (r p.2) ((r p.1).biUnion touch) := (mem_filter.mp hp).2
    exact mem_biUnion.mpr ⟨p.1, mem_univ _, mem_product.mpr
      ⟨mem_singleton_self _, mem_filter.mpr ⟨mem_univ _, hmeet⟩⟩⟩
  have hcandidates (p : K × K) : (candidates p).card ≤ L * D * M := by
    have hneighbors : ((r p).biUnion touch).card ≤ L * D :=
      (card_biUnion_le_card_mul (r p) touch D fun z _ => hd z).trans
        (Nat.mul_le_mul_right D (hl p))
    simpa [candidates, card_product] using
      (forbidden_bound r ((r p).biUnion touch) hm).trans (Nat.mul_le_mul_right M hneighbors)
  calc
    (contacts r touch).card ≤ (univ.biUnion candidates).card := card_le_card hcover
    _ ≤ (univ : Finset (K × K)).card * (L * D * M) :=
      card_biUnion_le_card_mul univ candidates _ fun p _ => hcandidates p
    _ = _ := by simp [Fintype.card_prod, pow_two]

end Andreev.Routing

#print axioms Andreev.Routing.forbidden_bound
#print axioms Andreev.Routing.contacts_bound
