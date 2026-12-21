import PortUses

namespace Andreev.Bit

variable {n : ℕ}

private theorem PortUses.next_producer_unique (p : PortUses n) {i v w j k : Fin n}
    (jUse : p.needs v j) (kUse : p.needs w k)
    (jFrom : i = v ∨ p.needs v i) (kFrom : i = w ∨ p.needs w i) : v = w := by
  rcases jFrom with rfl | jFrom <;> rcases kFrom with rfl | kFrom
  · rfl
  · exact (p.separate _ _ _ kFrom jUse).elim
  · exact (p.separate _ _ _ jFrom kUse).elim
  · exact p.incoming _ _ _ jFrom kFrom

private theorem PortUses.predecessor_le (p : PortUses n) {v i k j : Fin n}
    (fromI : i = v ∨ p.needs v i) (fromK : k = v ∨ p.needs v k) (beforeK : k < j)
    (noBetween : ∀ r, p.needs v r → i < r → ¬ r < j) : k ≤ i := by
  rcases fromK with rfl | kUse
  · rcases fromI with rfl | iUse
    · exact le_rfl
    · exact (p.forward _ _ iUse).le
  · exact le_of_not_gt fun afterI => noBetween k kUse afterI beforeK

/-- Link each producer to its first use and each use to the next use. -/
def PortUses.chain (p : PortUses n) : ForwardMatch n where
  link := p.next
  forward := by
    rintro i j ⟨_, _, _, before, _⟩
    exact before
  outgoing := by
    rintro i j k ⟨v, jUse, jFrom, jAfter, jFirst⟩ ⟨w, kUse, kFrom, kAfter, kFirst⟩
    have same := p.next_producer_unique jUse kUse jFrom kFrom
    subst w
    exact le_antisymm (le_of_not_gt (jFirst k kUse kAfter))
      (le_of_not_gt (kFirst j jUse jAfter))
  incoming := by
    rintro i k j ⟨v, jUse, iFrom, iBefore, iLast⟩ ⟨w, jUse', kFrom, kBefore, kLast⟩
    have same := p.incoming _ _ _ jUse jUse'
    subst w
    exact le_antisymm (p.predecessor_le kFrom iFrom iBefore kLast)
      (p.predecessor_le iFrom kFrom kBefore iLast)

/-- Every use has a preceding source in its producer's chain. -/
theorem PortUses.exists_prev (p : PortUses n) {v j} (h : p.needs v j) :
    ∃ i, p.next i j := by
  classical
  let pred := Finset.univ.filter fun i => (i = v ∨ p.needs v i) ∧ i < j
  have nonempty : pred.Nonempty :=
    ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl, p.forward _ _ h⟩⟩
  let i := pred.max' nonempty
  have hi := (Finset.mem_filter.mp (pred.max'_mem nonempty)).2
  refine ⟨i, v, h, hi.1, hi.2, ?_⟩
  intro r rUse afterI beforeJ
  have hr : r ∈ pred := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr rUse, beforeJ⟩
  exact (not_lt_of_ge (pred.le_max' r hr)) afterI

/-- When argument sources copy their returns, each use reads the producer bit. -/
theorem PortUses.chain_value (p : PortUses n) (S : Fin n → Bool)
    (copy : ∀ i j, p.needs i j → S j = p.chain.answer S j)
    {v j} (h : p.needs v j) : p.chain.answer S j = S v := by
  induction j using (wellFounded_lt : WellFounded ((· < ·) : Fin n → Fin n → Prop)).induction
      generalizing v with
  | h j ih =>
    obtain ⟨i, edge⟩ := p.exists_prev h
    rw [p.chain.answer_of_link S (show p.chain.link i j from edge)]
    obtain ⟨w, jUse, source, before, _⟩ := edge
    have same := p.incoming _ _ _ jUse h
    subst w
    rcases source with rfl | iUse
    · rfl
    · exact (copy v i iUse).trans (ih i before iUse)

#print axioms PortUses.chain
#print axioms PortUses.exists_prev
#print axioms PortUses.chain_value

end Andreev.Bit
