import Andreev.Projection

namespace Andreev.Cuts

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Repeated positions are allowed. The first entry always identifies the block. -/
def positions (f : V → Fin 6 → V) (x : V) : Fin 7 → V :=
  Fin.cases x (f x)

def covers (b : V → Fin 7 → V) (I : Finset V) :=
  I.biUnion (fun x => Finset.univ.image (b x))

theorem mem_covers {b : V → Fin 7 → V} {I : Finset V} {y : V} :
    y ∈ covers b I ↔ ∃ x ∈ I, ∃ i, b x i = y := by
  simp [covers]

theorem extend_small (S : Finset V) (m : ℕ) (h : S.card ≤ m) (hm : m ≤ Fintype.card V) :
    ∃ T : Finset V, S ⊆ T ∧ T.card = m := by
  have room : Fintype.card V - m ≤ Sᶜ.card := by
    rw [Finset.card_compl]
    omega
  obtain ⟨U,sub,card⟩ := Finset.le_card_iff_exists_subset_card.mp room
  refine ⟨Uᶜ,?_,?_⟩
  · intro x hx
    exact Finset.mem_compl.mpr (fun bad => Finset.mem_compl.mp (sub bad) hx)
  · rw [Finset.card_compl, card]
    omega

theorem bad_pair (f : V → Fin 6 → V) (I : Finset V) (m : ℕ)
    (h : (covers (positions f) I).card ≤ m) (hm : m ≤ Fintype.card V) :
    ∃ J : Finset V, I ⊆ J ∧ J.card = m ∧ ∀ x ∈ I, ∀ i, f x i ∈ J := by
  obtain ⟨J, sub, card⟩ := extend_small _ _ h hm
  refine ⟨J, ?_,card,?_⟩
  · exact fun x hx => sub (mem_covers.mpr ⟨x,hx,0,rfl⟩)
  · exact fun x hx i => sub (mem_covers.mpr ⟨x,hx,i.succ,rfl⟩)

theorem shared_indices {n : ℕ} (size : Fintype.card V = 6*n)
    (b : V → Fin 7 → V) (room : ∀ I : Finset V, I.card = 3*n → 4*n ≤ (covers b I).card)
    (I : Finset V) (hi : I.card = 3*n) :
    2*n ≤ (covers b I ∩ covers b Iᶜ).card := by
  have hi' : Iᶜ.card = 3*n := by rw [Finset.card_compl, size]; omega
  have left := room I hi
  have right := room _ hi'
  have both := Finset.card_union_add_card_inter (covers b I) (covers b Iᶜ)
  have bound := Finset.card_le_univ (covers b I ∪ covers b Iᶜ)
  omega

#print axioms mem_covers
#print axioms extend_small
#print axioms bad_pair
#print axioms shared_indices

end Andreev.Cuts
