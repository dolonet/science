import Risk
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace Andreev.Routing

open Finset
open scoped Finset

/-- If the sum of the bounds on the bad seed counts is smaller than the
entire seed space, some seed avoids every forbidden set and separated contact. -/
theorem avoid {K X N : Type} [Field K] [Fintype K] [Fintype N] [DecidableEq X]
    (r : K × K → Finset X) (F : Finset X) (touch : X → Finset X)
    (a b : N → K) (hab : ∀ i, a i ≠ b i)
    (h : Fintype.card N * (forbidden r F).card * (Fintype.card K)^2 +
      (Fintype.card N)^2 * (contacts r touch).card < (Fintype.card K)^4) :
    ∃ s : Seed K, (∀ i, Disjoint (r (label s (a i), label s (b i))) F) ∧
      ∀ i j, Separate a b i j →
        Disjoint (r (label s (a j), label s (b j)))
          ((r (label s (a i), label s (b i))).biUnion touch) := by
  classical
  let evalPair (i : N) (s : Seed K) : K × K := (label s (a i), label s (b i))
  let byForbidden (i : N) := univ.filter fun s => evalPair i s ∈ forbidden r F
  let byContact (p : N × N) := univ.filter fun s =>
    (evalPair p.1 s, evalPair p.2 s) ∈ contacts r touch
  let separated := (univ : Finset (N × N)).filter fun p => Separate a b p.1 p.2
  let badForbidden := univ.biUnion byForbidden
  let badContact := separated.biUnion byContact
  have hForbidden (i : N) : (byForbidden i).card ≤
      (forbidden r F).card * (Fintype.card K)^2 := by
    have hEncode : (byForbidden i).card ≤
        ((forbidden r F) ×ˢ (univ : Finset (K × K))).card :=
      card_le_card_of_inj_on (fun s : Seed K => (evalPair i s, s.2.2))
        (fun s hs => mem_product.mpr ⟨(mem_filter.mp hs).2, mem_univ _⟩)
        (fun _ _ _ _ he => pair_inj (hab i) he)
    simpa [card_product, card_univ, Fintype.card_prod, pow_two] using hEncode
  have hContact (p : N × N) (hp : p ∈ separated) :
      (byContact p).card ≤ (contacts r touch).card := by
    obtain ⟨h₁, h₂, h₃, h₄⟩ := (mem_filter.mp hp).2
    exact card_le_card_of_inj_on (fun s => (evalPair p.1 s, evalPair p.2 s))
      (fun _ hs => (mem_filter.mp hs).2)
      (fun _ _ _ _ he => four_inj (hab p.1) h₁ h₂ h₃ h₄ (hab p.2) he)
  have hSeparated : separated.card ≤ (Fintype.card N)^2 := by
    simpa [card_univ, Fintype.card_prod, pow_two] using
      card_filter_le (univ : Finset (N × N)) (fun p => Separate a b p.1 p.2)
  have hBadForbidden : badForbidden.card ≤
      Fintype.card N * (forbidden r F).card * (Fintype.card K)^2 := by
    simpa [card_univ, Nat.mul_assoc] using
      card_biUnion_le_card_mul univ byForbidden _ (fun i _ => hForbidden i)
  have hBadContact : badContact.card ≤ (Fintype.card N)^2 * (contacts r touch).card :=
    (card_biUnion_le_card_mul separated byContact _ hContact).trans
      (Nat.mul_le_mul_right _ hSeparated)
  have hSeed : (univ : Finset (Seed K)).card = (Fintype.card K)^4 := by
    simp [Fintype.card_prod, pow_succ, Nat.mul_assoc]
  have hBad : (badForbidden ∪ badContact).card < (univ : Finset (Seed K)).card := by
    rw [hSeed]
    exact ((card_union_le _ _).trans (Nat.add_le_add hBadForbidden hBadContact)).trans_lt h
  obtain ⟨s, _, hs⟩ := Finset.not_subset.mp (fun hsub => hBad.not_le (card_le_card hsub))
  refine ⟨s, ?_, ?_⟩
  · intro i
    by_contra hi
    have hmem : s ∈ byForbidden i :=
      mem_filter.mpr ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
    exact hs (mem_union.mpr (Or.inl (mem_biUnion.mpr ⟨i, mem_univ _, hmem⟩)))
  · intro i j hij
    by_contra hcontact
    have hmem : s ∈ byContact (i, j) :=
      mem_filter.mpr ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _, hcontact⟩⟩
    have hsep : (i, j) ∈ separated := mem_filter.mpr ⟨mem_univ _, hij⟩
    exact hs (mem_union.mpr (Or.inr (mem_biUnion.mpr ⟨(i, j), hsep, hmem⟩)))

#print axioms avoid

end Andreev.Routing
