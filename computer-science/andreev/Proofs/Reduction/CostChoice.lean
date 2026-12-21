import RawCircuit

namespace Andreev.Cost

abbrev Choice (L t w : ℕ) := Fin L → Fin t → Fin w

private noncomputable def address (L t w : ℕ) :
    (Fin L ⊕ Fin t × Fin w) ≃ Fin (L + t * w) :=
  Fintype.equivFinOfCardEq (by simp)

noncomputable def flag {L : ℕ} (t w : ℕ) (j : Fin L) : Fin (L + t * w) :=
  address L t w (.inl j)

noncomputable def cell (L : ℕ) {t w : ℕ} (i : Fin t) (b : Fin w) : Fin (L + t * w) :=
  address L t w (.inr (i, b))

def allowed {L t w : ℕ} (a : Choice L t w) (x : Fin (L + t * w) → Bool) : Prop :=
  ∀ j, ¬ (x (flag t w j) = true ∧ ∀ i, x (cell L i (a j i)) = true)

/-- Set the flag for one choice and the selected cell in each row. -/
private noncomputable def witness {L t w : ℕ} (a : Choice L t w) (j : Fin L)
    (p : Fin (L + t * w)) : Bool :=
  match (address L t w).symm p with
  | .inl k => decide (k = j)
  | .inr (i, b) => decide (b = a j i)

theorem allowed_injective {L t w : ℕ} : Function.Injective (@allowed L t w) := by
  intro a b hab
  funext j i
  by_contra hne
  have ha : ¬ allowed a (witness a j) := by
    intro h
    exact h j ⟨by simp [witness, flag], fun r => by simp [witness, cell]⟩
  apply ha
  rw [hab]
  intro k hk
  have hkj : k = j := by simpa [witness, flag] using hk.1
  have hi : b j i = a j i := by simpa [hkj, witness, cell] using hk.2 i
  exact hne hi.symm

theorem allowed_zero {L t w : ℕ} (a : Choice L t w) : allowed a (fun _ => false) := by
  intro j hj
  cases hj.1

theorem choice_card (L t w : ℕ) : Fintype.card (Choice L t w) = w ^ (L * t) := by
  simp [Choice, Fintype.card_fun, Nat.mul_comm L t, pow_mul]

end Andreev.Cost

#print axioms Andreev.Cost.allowed_injective
#print axioms Andreev.Cost.allowed_zero
#print axioms Andreev.Cost.choice_card
