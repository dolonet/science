import SelectCodes

namespace Andreev.Bit

variable {n m : ℕ}

/-- A matched return reads the unique source linked to it. -/
theorem ForwardMatch.answer_of_link (p : ForwardMatch n) (S : Fin n → Bool)
    {i j : Fin n} (edge : p.link i j) : p.answer S j = S i := by
  apply Bool.eq_iff_iff.mpr
  rw [ForwardMatch.answer, truthBit_iff]
  constructor
  · rintro ⟨k, hk, bit⟩
    rwa [p.incoming k i j hk edge] at bit
  · exact fun bit => ⟨i, edge, bit⟩

/-- An unmatched return reads zero. -/
theorem ForwardMatch.answer_of_unmatched (p : ForwardMatch n) (S : Fin n → Bool)
    {j : Fin n} (unmatched : ¬ ∃ i, p.link i j) : p.answer S j = false := by
  apply Bool.eq_false_iff.mpr
  intro bit
  obtain ⟨i, edge, _⟩ := (truthBit_iff _).mp bit
  exact unmatched ⟨i, edge⟩

/-- The send selector for a request reads that request's source. -/
theorem ForwardMatch.sendBit_of_request (p : ForwardMatch n) (h : n = 2 * m)
    (S : Fin n → Bool) {b : Bool} {i j : Fin n} (req : p.request b i j) :
    sendBit h S (halfIndex h i) (p.sendCode b (halfIndex h i)) = S i := by
  have pairIndex : (halfIndex h i).val = i.val / 2 := rfl
  by_cases left : i.val = 2 * (halfIndex h i).val
  · have code : p.sendCode b (halfIndex h i) = 1 := by
      unfold ForwardMatch.sendCode
      rw [if_pos ⟨i, j, req, left⟩]
    rw [code, sendBit, if_pos rfl]
    exact congrArg S (Fin.ext left.symm)
  · have right : i.val = 2 * (halfIndex h i).val + 1 := by omega
    have noLeft : ¬ ∃ u v, p.request b u v ∧ u.val = 2 * (halfIndex h i).val := by
      rintro ⟨u, v, other, hu⟩
      have sameSource := congrArg Prod.fst (p.source_unique b req other (by omega))
      exact left ((congrArg Fin.val sameSource).trans hu)
    have code : p.sendCode b (halfIndex h i) = 2 := by
      unfold ForwardMatch.sendCode
      rw [if_neg noLeft, if_pos ⟨i, j, req, right⟩]
    rw [code, sendBit, if_neg (by decide : (2 : Fin 4) ≠ 1), if_pos rfl]
    exact congrArg S (Fin.ext right.symm)

/-- The child carrying a crossing request returns its original source bit. -/
theorem ForwardMatch.child_answer_of_request (p : ForwardMatch n) (h : n = 2 * m)
    (S : Fin n → Bool) {b : Bool} {i j : Fin n} (req : p.request b i j) :
    (p.child b m).answer (fun a => sendBit h S a (p.sendCode b a)) (halfIndex h j) = S i := by
  have edge : (p.child b m).link (halfIndex h i) (halfIndex h j) :=
    (p.child_link b).mpr ⟨i, j, req, rfl, rfl⟩
  rw [(p.child b m).answer_of_link _ edge]
  exact p.sendBit_of_request h S req

private theorem ForwardMatch.returnBit_of_local (p : ForwardMatch n) (h : n = 2 * m)
    (S : Fin n → Bool) (r : Bool → Fin m → Bool) {i j : Fin n}
    (edge : p.link i j) (samePair : i.val / 2 = j.val / 2) :
    returnBit h S r j (p.returnCode j) = S i := by
  have forward : i.val < j.val := p.forward i j edge
  have right : j.val % 2 = 1 := by omega
  have left : halfLeft h (halfIndex h j) = i := by
    apply Fin.ext
    change 2 * (j.val / 2) = i.val
    omega
  have code : p.returnCode j = 1 := by
    unfold ForwardMatch.returnCode
    rw [if_pos ⟨i, edge, samePair⟩]
  rw [code, returnBit, if_pos ⟨rfl, right⟩, left]

private theorem ForwardMatch.returnBit_of_request (p : ForwardMatch n) (h : n = 2 * m)
    (S : Fin n → Bool) (r : Bool → Fin m → Bool) {b : Bool} {i j : Fin n}
    (req : p.request b i j) :
    returnBit h S r j (p.returnCode j) = r b (halfIndex h j) := by
  have noLocal : ¬ ∃ k, p.link k j ∧ k.val / 2 = j.val / 2 := by
    rintro ⟨k, edge, samePair⟩
    have same := p.incoming k i j edge req.1.1
    exact req.1.2 (same ▸ samePair)
  cases b
  · have code : p.returnCode j = 2 := by
      unfold ForwardMatch.returnCode
      rw [if_neg noLocal, if_pos ⟨i, req⟩]
    rw [code, returnBit, if_neg (fun both => (by decide : (2 : Fin 4) ≠ 1) both.1), if_pos rfl]
  · have noFalse : ¬ ∃ k, p.request false k j := by
      rintro ⟨k, other⟩
      have same := p.incoming k i j other.1.1 req.1.1
      have otherColor : p.color (i, j) = false := same ▸ other.2
      exact Bool.noConfusion (otherColor.symm.trans req.2)
    have code : p.returnCode j = 3 := by
      unfold ForwardMatch.returnCode
      rw [if_neg noLocal, if_neg noFalse, if_pos ⟨i, req⟩]
    rw [code, returnBit, if_neg (fun both => (by decide : (3 : Fin 4) ≠ 1) both.1),
      if_neg (by decide : (3 : Fin 4) ≠ 2), if_pos rfl]

/-- One routing layer preserves every return of the original forward matching. -/
theorem ForwardMatch.routeLayer {n m : ℕ} (p : ForwardMatch n) (h : n = 2 * m)
    (S : Fin n → Bool) (j : Fin n) :
    returnBit h S (fun b => (p.child b m).answer (fun a => sendBit h S a (p.sendCode b a)))
      j (p.returnCode j) = p.answer S j := by
  classical
  by_cases matched : ∃ i, p.link i j
  · obtain ⟨i, edge⟩ := matched
    rw [p.answer_of_link S edge]
    by_cases samePair : i.val / 2 = j.val / 2
    · exact p.returnBit_of_local h S _ edge samePair
    · have req : p.request (p.color (i, j)) i j := ⟨⟨edge, samePair⟩, rfl⟩
      rw [p.returnBit_of_request h S _ req]
      exact p.child_answer_of_request h S req
  · have noLocal : ¬ ∃ i, p.link i j ∧ i.val / 2 = j.val / 2 :=
      fun ⟨i, edge, _⟩ => matched ⟨i, edge⟩
    have noRequest (b : Bool) : ¬ ∃ i, p.request b i j :=
      fun ⟨i, req⟩ => matched ⟨i, req.1.1⟩
    have code : p.returnCode j = 0 := by
      unfold ForwardMatch.returnCode
      rw [if_neg noLocal, if_neg (noRequest false), if_neg (noRequest true)]
    rw [p.answer_of_unmatched S matched, code, returnBit,
      if_neg (fun both => (by decide : (0 : Fin 4) ≠ 1) both.1),
      if_neg (by decide : (0 : Fin 4) ≠ 2), if_neg (by decide : (0 : Fin 4) ≠ 3)]

#print axioms ForwardMatch.answer_of_link
#print axioms ForwardMatch.answer_of_unmatched
#print axioms ForwardMatch.sendBit_of_request
#print axioms ForwardMatch.child_answer_of_request
#print axioms ForwardMatch.routeLayer

end Andreev.Bit
