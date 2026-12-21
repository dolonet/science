import StackPrefix

open Turing Andreev.Bit Andreev.Network Function

namespace Andreev.Unroll

def frozen (m : FinTM2) (c : m.Cfg) : m.Cfg := (m.step c).getD c

theorem frozen_halt (m : FinTM2) (ys : List (m.Γ m.k₁)) :
    frozen m (haltList m ys) = haltList m ys := rfl

private theorem bind_iterate_none (m : FinTM2) (t : ℕ) :
    (flip bind m.step)^[t] none = none := by
  induction t with
  | zero => rfl
  | succ t ih => rw [iterate_succ_apply]; exact ih

private theorem frozen_of_bind_iterate (m : FinTM2) (t : ℕ) (c d : m.Cfg)
    (h : (flip bind m.step)^[t] (some c) = some d) : (frozen m)^[t] c = d := by
  induction t generalizing c with
  | zero => exact Option.some.inj h
  | succ t ih =>
    rw [iterate_succ_apply] at h ⊢
    cases e : m.step c with
    | none =>
      change (flip bind m.step)^[t] (m.step c) = some d at h
      rw [e, bind_iterate_none] at h
      cases h
    | some c' =>
      change (flip bind m.step)^[t] (m.step c) = some d at h
      rw [e] at h
      have he : frozen m c = c' := by rw [frozen, e]; rfl
      rw [he]
      exact ih c' h

theorem frozen_at_time (m : FinTM2) {xs : List (m.Γ m.k₀)}
    {ys : List (m.Γ m.k₁)} {t : ℕ} (h : TM2OutputsInTime m xs (some ys) t) :
    (frozen m)^[t] (initList m xs) = haltList m ys := by
  have he : (frozen m)^[h.steps] (initList m xs) = haltList m ys :=
    frozen_of_bind_iterate m h.steps _ _ h.evals_in_steps
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le h.steps_le_m
  rw [hd, Nat.add_comm, iterate_add_apply, he]
  clear hd
  induction d with
  | zero => rfl
  | succ d ih => rw [iterate_succ_apply, frozen_halt, ih]

theorem frozen_length (m : FinTM2) (d : ℕ) (h : ∀ l, budget (m.m l) ≤ d)
    (c : m.Cfg) (k : m.K) : ((frozen m c).stk k).length ≤ (c.stk k).length + d := by
  cases c with
  | mk l v S =>
    cases l with
    | none => exact Nat.le_add_right _ _
    | some l => exact (stepAux_length (m.m l) v S k).trans (Nat.add_le_add_left (h l) _)

theorem iterate_frozen_length (m : FinTM2) (d : ℕ) (h : ∀ l, budget (m.m l) ≤ d)
    (c : m.Cfg) (k : m.K) (t : ℕ) :
    (((frozen m)^[t] c).stk k).length ≤ (c.stk k).length + d*t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [iterate_succ_apply', Nat.mul_succ]
    have hb := frozen_length m d h ((frozen m)^[t] c) k
    omega

open Polynomial in
theorem verifier_frozen_at_time (R : BitRelation) (h : VerifierTime R) :
    ∃ (m : FinTM2) (_ : ∀ k, Fintype (m.Γ k))
      (i : Bool ⊕ Bool ≃ m.Γ m.k₀) (o : Bool ≃ m.Γ m.k₁) (q : Polynomial ℕ),
      ∀ x w : List Bool,
        (frozen m)^[q.eval (x.length+w.length)] (initList m ((wordPair x w).map i)) =
          haltList m [o (truthBit (R x w))] := by
  obtain ⟨m, hm, i, o, q, ht⟩ := h
  refine ⟨m, hm, i, o, q, ?_⟩
  intro x w
  have h := (ht (x,w)).2
  rw [wordPair_length] at h
  obtain ⟨rr⟩ := h
  exact frozen_at_time m rr

#print axioms frozen_halt
#print axioms frozen_at_time
#print axioms frozen_length
#print axioms iterate_frozen_length
#print axioms verifier_frozen_at_time

end Andreev.Unroll
