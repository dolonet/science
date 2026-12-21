import GatePlan

namespace Andreev.Bit

variable {V : Type} [Fintype V] (e : Numbering V) (k : V → ℕ)

private theorem beforeKey_trans {a b c : V} (hab : BeforeKey e k a b)
    (hbc : BeforeKey e k b c) : BeforeKey e k a c := by
  rcases hab with hab | ⟨hab, hrab⟩
  · rcases hbc with hbc | ⟨hbc, _⟩
    · exact Or.inl (lt_trans hab hbc)
    · exact Or.inl (hbc ▸ hab)
  · rcases hbc with hbc | ⟨hbc, hrbc⟩
    · exact Or.inl (hab.symm ▸ hbc)
    · exact Or.inr ⟨hab.trans hbc, lt_trans hrab hrbc⟩

private theorem beforeKey_irrefl (v : V) : ¬ BeforeKey e k v v := by
  simp [BeforeKey]

private theorem beforeKey_total {u v : V} (hne : u ≠ v) :
    BeforeKey e k u v ∨ BeforeKey e k v u := by
  rcases lt_trichotomy (k u) (k v) with h | h | h
  · exact Or.inl (Or.inl h)
  · rcases lt_trichotomy (e.rank u).val (e.rank v).val with hr | hr | hr
    · exact Or.inl (Or.inr ⟨h, hr⟩)
    · exact (hne (e.elem.symm.injective (Fin.ext hr))).elim
    · exact Or.inr (Or.inr ⟨h.symm, hr⟩)
  · exact Or.inr (Or.inl h)

noncomputable section

open scoped Classical

private def predecessors (v : V) : Finset V :=
  Finset.univ.filter (fun u => BeforeKey e k u v)

private theorem mem_predecessors (u v : V) :
    u ∈ predecessors e k v ↔ BeforeKey e k u v := by
  simp [predecessors]

private theorem predecessors_card_lt {u v : V} (huv : BeforeKey e k u v) :
    (predecessors e k u).card < (predecessors e k v).card := by
  apply Finset.card_lt_card
  refine ⟨?_, ?_⟩
  · intro w hw
    exact (mem_predecessors e k w v).2
      (beforeKey_trans e k ((mem_predecessors e k w u).1 hw) huv)
  · intro h
    exact beforeKey_irrefl e k u ((mem_predecessors e k u u).1
      (h ((mem_predecessors e k u v).2 huv)))

private theorem card_eq_size : Fintype.card V = e.size := by
  simpa using Fintype.card_congr e.elem.symm

private def sortedRank (v : V) : Fin e.size := by
  refine ⟨(predecessors e k v).card, ?_⟩
  rw [← card_eq_size e]
  exact Finset.card_lt_univ_of_not_mem (fun hv =>
    beforeKey_irrefl e k v ((mem_predecessors e k v v).1 hv))

private theorem sortedRank_injective : Function.Injective (sortedRank e k) := by
  intro u v heq
  by_contra hne
  have heq' : (predecessors e k u).card = (predecessors e k v).card :=
    congrArg Fin.val heq
  rcases beforeKey_total e k hne with h | h
  · exact (ne_of_lt (predecessors_card_lt e k h)) heq'
  · exact (ne_of_gt (predecessors_card_lt e k h)) heq'

/-- Sort vertices by key, breaking ties by their original rank. -/
noncomputable def Numbering.sorted (e : Numbering V) (k : V → ℕ) : Numbering V :=
  ⟨e.size, (Equiv.ofBijective (sortedRank e k)
    ((Fintype.bijective_iff_injective_and_card _).2
      ⟨sortedRank_injective e k, by simpa using card_eq_size e⟩)).symm⟩

theorem Numbering.sorted_rank (v : V) :
    ((e.sorted k).rank v).val =
      (Finset.univ.filter (fun u => BeforeKey e k u v)).card :=
  rfl

theorem Numbering.sorted_lt {u v : V} (h : k u < k v) :
    ((e.sorted k).rank u).val < ((e.sorted k).rank v).val :=
  predecessors_card_lt e k (Or.inl h)

#print axioms Numbering.sorted
#print axioms Numbering.sorted_rank
#print axioms Numbering.sorted_lt

end
end Andreev.Bit
