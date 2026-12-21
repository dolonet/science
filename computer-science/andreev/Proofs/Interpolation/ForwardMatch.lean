import PairTimeBound

namespace Andreev.Bit

/-- Each position has a source and a return. Both may be used. -/
structure ForwardMatch (n : ℕ) where
  link : Fin n → Fin n → Prop
  forward : ∀ i j, link i j → i < j
  outgoing : ∀ i j k, link i j → link i k → j = k
  incoming : ∀ i j k, link i k → link j k → i = j

variable {n m : ℕ}

def ForwardMatch.cross (p : ForwardMatch n) (a : Fin n × Fin n) : Prop :=
  p.link a.1 a.2 ∧ a.1.val / 2 ≠ a.2.val / 2

def ForwardMatch.conflict (p : ForwardMatch n) (b : Bool) (a c : Fin n × Fin n) : Prop :=
  p.cross a ∧ p.cross c ∧ a ≠ c ∧
    if b then a.2.val / 2 = c.2.val / 2 else a.1.val / 2 = c.1.val / 2

private theorem pair_unique (a c d : Fin n) (hc : a ≠ c) (hd : a ≠ d)
    (h : a.val / 2 = c.val / 2) (k : a.val / 2 = d.val / 2) : c = d := by
  omega

theorem ForwardMatch.conflicts (p : ForwardMatch n) : Conflicts p.conflict := by
  refine ⟨fun _ _ h => h.2.2.1 rfl, ?_, ?_⟩
  · rintro b a c ⟨ha,hc,ne,eq⟩
    refine ⟨hc,ha,ne.symm,?_⟩
    cases b <;> simpa [eq_comm] using eq
  · rintro b ⟨i,j⟩ ⟨r,s⟩ ⟨u,v⟩ ⟨⟨a,_⟩,⟨c,_⟩,ne,eq⟩ ⟨_,⟨d,_⟩,nf,ef⟩
    cases b
    · have h : i ≠ r := fun e => ne (Prod.ext e (p.outgoing _ _ _ a (e.symm ▸ c)))
      have k : i ≠ u := fun e => nf (Prod.ext e (p.outgoing _ _ _ a (e.symm ▸ d)))
      have e := pair_unique i r u h k eq ef
      exact Prod.ext e (p.outgoing _ _ _ c (e.symm ▸ d))
    · have h : j ≠ s := fun e => ne (Prod.ext (p.incoming _ _ _ a (e.symm ▸ c)) e)
      have k : j ≠ v := fun e => nf (Prod.ext (p.incoming _ _ _ a (e.symm ▸ d)) e)
      have e := pair_unique j s v h k eq ef
      exact Prod.ext (p.incoming _ _ _ c (e.symm ▸ d)) e

noncomputable def ForwardMatch.color (p : ForwardMatch n) :=
  pairColor p.conflict ((Numbering.fin n).prod (Numbering.fin n))

def ForwardMatch.request (p : ForwardMatch n) (b : Bool) (i j : Fin n) : Prop :=
  p.cross (i,j) ∧ p.color (i,j) = b

#print axioms ForwardMatch
#print axioms ForwardMatch.conflicts
#print axioms ForwardMatch.color

end Andreev.Bit
