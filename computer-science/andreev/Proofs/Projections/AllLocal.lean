import BlockBounds

namespace Andreev.Cuts

open Andreev.Network Andreev.Unroll

/-- A fixed block size suffices to conjoin any nonempty sequence of local tests. -/
theorem all_local (A : Type) [Fintype A] : ∃ g : ℕ, 0 < g ∧
    ∀ {n r : ℕ} (addr : Fin r → A → Fin n) (test : Fin r → (A → Bool) → Prop),
      0 < r → ∃ c : RawCircuit n (total n g r), ∀ b,
        c.accepted b ↔ ∀ i, test i (fun a => b (addr i a)) := by
  classical
  obtain ⟨g, hg, compile⟩ := program_circuit_size (Option A)
  refine ⟨g, hg, ?_⟩
  intro n r addr test hr
  let p : Program (Option A) n r :=
    { ports := fun t a =>
        match a with
        | some a => ⟨(addr t a).val, by have := (addr t a).isLt; omega⟩
        | none =>
          if h : t.val = 0 then ⟨n, by omega⟩ else ⟨n + 1 + (t.val - 1), by omega⟩
      table := fun t u =>
        if t.val = 0 then decide (test t (fun a => u (some a)))
        else u none && decide (test t (fun a => u (some a))) }
  obtain ⟨c, hc⟩ := compile p hr
  refine ⟨c, fun b => ?_⟩
  obtain ⟨z, hz, he⟩ := hc b
  have input (t : Fin r) (a : A) :
      sourceValue b z (p.ports t (some a)).val = b (addr t a) := by
    change sourceValue b z (addr t a).val = _
    simp [sourceValue, (addr t a).isLt]
  have prev (t : Fin r) (h : t.val ≠ 0) :
      sourceValue b z (p.ports t none).val = z (t.val - 1) := by
    have hlt : ¬ n + 1 + (t.val - 1) < n := by omega
    have hne : n + 1 + (t.val - 1) ≠ n := by omega
    simp [p, h, sourceValue, hlt, hne]
  have flag (t : Fin r) :
      z t.val = (if t.val = 0 then decide (test t (fun a => b (addr t a)))
        else z (t.val - 1) && decide (test t (fun a => b (addr t a)))) := by
    have step := hz t
    change z t.val =
      (if t.val = 0 then decide (test t (fun a => sourceValue b z (p.ports t (some a)).val))
      else sourceValue b z (p.ports t none).val &&
        decide (test t (fun a => sourceValue b z (p.ports t (some a)).val))) at step
    by_cases h : t.val = 0
    · simpa only [if_pos h, input] using step
    · simpa only [if_neg h, prev t h, input] using step
  have valid (k : ℕ) (hk : k < r) :
      z k = true ↔ ∀ i : Fin r, i.val ≤ k → test i (fun a => b (addr i a)) := by
    induction k with
    | zero =>
      let t : Fin r := ⟨0, hk⟩
      have ht : t.val = 0 := rfl
      have step : z 0 = decide (test t (fun a => b (addr t a))) := by
        simpa only [if_pos ht] using flag t
      rw [step, decide_eq_true_eq]
      constructor
      · intro h i hi
        have eq : i = t := Fin.ext (Nat.eq_zero_of_le_zero hi)
        simpa only [eq] using h
      · exact fun h => h t (Nat.le_refl 0)
    | succ k ih =>
      let t : Fin r := ⟨k + 1, hk⟩
      have ht : t.val ≠ 0 := Nat.succ_ne_zero k
      have step : z (k + 1) = (z k && decide (test t (fun a => b (addr t a)))) := by
        simpa only [if_neg ht, Nat.add_sub_cancel] using flag t
      rw [step, Bool.and_eq_true, decide_eq_true_eq, ih (by omega)]
      constructor
      · rintro ⟨h, ht⟩ i hi
        by_cases hle : i.val ≤ k
        · exact h i hle
        · have eq : i = t := Fin.ext (by change i.val = k + 1; omega)
          simpa only [eq] using ht
      · intro h
        exact ⟨fun i hi => h i (by omega), h t (Nat.le_refl _)⟩
  unfold RawCircuit.accepted
  rw [he, valid (r - 1) (by omega)]
  exact ⟨fun h i => h i (by have := i.isLt; omega), fun h i _ => h i⟩

#print axioms Andreev.Cuts.all_local

end Andreev.Cuts
