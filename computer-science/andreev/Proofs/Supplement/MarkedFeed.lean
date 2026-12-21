import Wiring

namespace Andreev.Marked

open Network DG285.Gates

abbrev FeedWire (V E : Type) [Fintype E] :=
  V ⊕ E ⊕ Fin (Fintype.card E) ⊕ Fin (Fintype.card E + 1)

abbrev FeedGate (E : Type) [Fintype E] :=
  E ⊕ Fin (Fintype.card E) ⊕ Fin (Fintype.card E)

variable {V E : Type} [Fintype E] (s t : E → V)

private abbrev accWire (i : Fin (Fintype.card E + 1)) : FeedWire V E :=
  .inr (.inr (.inr i))

private abbrev auxWire (i : Fin (Fintype.card E)) : FeedWire V E :=
  .inr (.inr (.inl i))

/-- The edge NANDs feed a chain of ANDs, starting at true. -/
noncomputable def feed : Net (FeedWire V E) (FeedGate E) V where
  input := .inl
  left
    | .inl e => .inl (s e)
    | .inr (.inl i) => accWire i.castSucc
    | .inr (.inr i) => auxWire i
  right
    | .inl e => .inl (t e)
    | .inr (.inl i) => .inr (.inl ((Fintype.equivFin E).symm i))
    | .inr (.inr i) => auxWire i
  dest
    | .inl e => .inr (.inl e)
    | .inr (.inl i) => auxWire i
    | .inr (.inr i) => accWire i.succ
  allowed
    | .inr (.inr (.inr i)), b => (i = 0 ∨ i = Fin.last _) → b = true
    | _, _ => True

private def edgeBit (b : V → Bool) (e : E) : Bool :=
  nand (b (s e)) (b (t e))

private noncomputable def acc (b : V → Bool) : Fin (Fintype.card E + 1) → Bool :=
  Fin.induction true (fun i a => a && edgeBit s t b ((Fintype.equivFin E).symm i))

private theorem acc_zero (b : V → Bool) : acc s t b 0 = true :=
  Fin.induction_zero _ _

private theorem acc_succ (b : V → Bool) (i : Fin (Fintype.card E)) :
    acc s t b i.succ = (acc s t b i.castSucc && edgeBit s t b ((Fintype.equivFin E).symm i)) :=
  Fin.induction_succ _ _ _

private theorem acc_true (b : V → Bool) (i : Fin (Fintype.card E + 1)) :
    acc s t b i = true ↔ ∀ j : Fin (Fintype.card E), j.val < i.val →
      edgeBit s t b ((Fintype.equivFin E).symm j) = true := by
  induction i using Fin.induction with
  | zero => simp [acc_zero]
  | succ i ih =>
    rw [acc_succ, Bool.and_eq_true_iff, ih]
    constructor
    · rintro ⟨prior, current⟩ j hj
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h | h
      · exact prior j h
      · simpa only [Fin.ext h] using current
    · intro allPrior
      exact ⟨fun j hj => allPrior j (Nat.lt_succ_of_lt hj), allPrior i (Nat.lt_succ_self _)⟩

private theorem acc_last (b : V → Bool) :
    acc s t b (Fin.last _) = true ↔ ∀ e, edgeBit s t b e = true := by
  rw [acc_true]
  constructor
  · intro h e
    simpa using h (Fintype.equivFin E e) (Fintype.equivFin E e).isLt
  · exact fun h j _ => h _

private theorem nand_self (a b : Bool) : nand (nand a b) (nand a b) = (a && b) := by
  cases a <;> cases b <;> rfl

private noncomputable def extend (b : V → Bool) : FeedWire V E → Bool
  | .inl v => b v
  | .inr (.inl e) => edgeBit s t b e
  | .inr (.inr (.inl i)) => nand (acc s t b i.castSucc) (edgeBit s t b ((Fintype.equivFin E).symm i))
  | .inr (.inr (.inr i)) => acc s t b i

private theorem extend_valid (b : V → Bool) (h : ∀ e, edgeBit s t b e = true) :
    (feed s t).Valid (extend s t b) := by
  constructor
  · rintro (_ | _ | _ | i)
    · trivial
    · trivial
    · trivial
    · change (i = 0 ∨ i = Fin.last _) → acc s t b i = true
      rintro (rfl | rfl)
      · exact acc_zero s t b
      · exact (acc_last s t b).2 h
  · rintro (e | i | i)
    · rfl
    · rfl
    · change acc s t b i.succ = nand (nand _ _) (nand _ _)
      rw [acc_succ, nand_self]

variable {s t}

private abbrev readInputs (x : FeedWire V E → Bool) : V → Bool :=
  fun i => x (.inl i)

private theorem valid_edge {x : FeedWire V E → Bool} (h : (feed s t).Valid x) (e : E) :
    x (.inr (.inl e)) = edgeBit s t (readInputs x) e :=
  h.2 (.inl e)

private theorem valid_aux {x : FeedWire V E → Bool} (h : (feed s t).Valid x)
    (i : Fin (Fintype.card E)) :
    x (auxWire i) = nand (x (accWire i.castSucc)) (edgeBit s t (readInputs x) ((Fintype.equivFin E).symm i)) := by
  have g : x (auxWire i) = nand (x (accWire i.castSucc)) (x (.inr (.inl ((Fintype.equivFin E).symm i)))) :=
    h.2 (.inr (.inl i))
  rw [g, valid_edge h]

private theorem valid_acc {x : FeedWire V E → Bool} (h : (feed s t).Valid x)
    (i : Fin (Fintype.card E + 1)) :
    x (accWire i) = acc s t (readInputs x) i := by
  induction i using Fin.induction with
  | zero => rw [acc_zero]; exact h.1 (accWire 0) (Or.inl rfl)
  | succ i ih =>
    have g : x (accWire i.succ) = nand (x (auxWire i)) (x (auxWire i)) :=
      h.2 (.inr (.inr i))
    rw [g, valid_aux h, ih, nand_self, acc_succ]

variable (s t)

/-- Valid wire assignments correspond to inputs with true NAND at each edge. -/
noncomputable def feedEquiv :
    {x // (feed s t).Valid x} ≃ {b : V → Bool // ∀ e, nand (b (s e)) (b (t e)) = true} where
  toFun x := ⟨readInputs x.val, (acc_last s t _).1 <|
    (valid_acc x.property _).symm.trans (x.property.1 (accWire (Fin.last _)) (Or.inr rfl))⟩
  invFun b := ⟨extend s t b.val, extend_valid s t b.val b.property⟩
  left_inv x := by
    apply Subtype.ext
    funext w
    rcases w with v | e | i | i
    · rfl
    · exact (valid_edge x.property e).symm
    · change nand (acc s t (readInputs x.val) i.castSucc) _ = x.val (auxWire i)
      rw [valid_aux x.property, valid_acc x.property]
    · exact (valid_acc x.property i).symm
  right_inv _ := Subtype.ext rfl

theorem feedEquiv_read (x : {x // (feed s t).Valid x}) (i : V) :
    (feedEquiv s t x).val i = x.val ((feed s t).input i) := rfl

#print axioms Andreev.Marked.feed
#print axioms Andreev.Marked.feedEquiv
#print axioms Andreev.Marked.feedEquiv_read

end Andreev.Marked
