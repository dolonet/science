import BlockCompile

namespace Andreev.Unroll

open Andreev.Network DG285.Grid

theorem compile_eval {A : Type} {n r g : ℕ} (B : Library A g) (hg : 0 < g)
    (hB : ∀ f, Realizes (B f) f) (p : Program A n r) (hr : 0 < r)
    (b : Fin n → Bool) :
    ∃ z, p.Agrees b z ∧ (compile B hg p).eval b (compile B hg p).output = z (r-1) := by
  let c := compile B hg p
  let v (k : ℕ) := if h : k < total n g r then c.eval b ⟨k, h⟩ else false
  let z (t : ℕ) := v (lastGate n g t)
  have hv (k : Fin (total n g r)) : v k.val = c.eval b k := by
    simp [v, k.isLt]
  have hsource (a : ℕ) : v (wire n g a) = sourceValue b z a := by
    by_cases ha : a < n
    · have h : a < total n g r := ha.trans_le ((Nat.le_succ n).trans (Nat.le_add_right _ _))
      rw [wire, if_pos ha.le, sourceValue, dif_pos ha]
      change v (⟨a, h⟩ : Fin (total n g r)).val = _
      rw [hv, RawCircuit.eval]
      simp [c, compile, emit, ha, compute]
    · by_cases he : a = n
      · subst a
        have h : n < total n g r := (Nat.lt_succ_self n).trans_le (Nat.le_add_right _ _)
        rw [wire, if_pos (Nat.le_refl n), sourceValue, dif_neg ha, if_pos rfl]
        change v (⟨n, h⟩ : Fin (total n g r)).val = _
        rw [hv, RawCircuit.eval]
        simp [c, compile, emit, compute]
      · have h : ¬ a ≤ n := by omega
        simp [wire, sourceValue, ha, he, h, z]
  refine ⟨z, ?_, ?_⟩
  · intro t
    let u (a : A) := sourceValue b z (p.ports t a).val
    let w (i : ℕ) := v (atGate n g t.val i)
    change w (g-1) = p.table t u
    apply hB (p.table t) u w
    intro i
    let k : Fin (total n g r) := ⟨atGate n g t.val i.val, atGate_lt n t i⟩
    change v k.val = (B (p.table t) i).eval u w
    rw [hv, RawCircuit.eval]
    change compute (emit B hg p k) b _ = _
    rw [emit_gate B hg p k t i rfl]
    cases B (p.table t) i with
    | constant d => rfl
    | port a =>
      simp only [translate, Instruction.eval, compute, id]
      rw [← hv]
      exact hsource (p.ports t a).val
    | binary l m op =>
      simp only [translate, Instruction.eval, compute]
      rw [← hv, ← hv]
      rfl
  · change c.eval b c.output = v (lastGate n g (r-1))
    rw [lastGate_output n hg hr]
    exact (hv c.output).symm

/-- Agreement fixes the values of all block outputs within the program. -/
theorem Program.Agrees.unique {A : Type} {n r : ℕ} {p : Program A n r}
    {b : Fin n → Bool} {z z' : ℕ → Bool} (h : p.Agrees b z)
    (h' : p.Agrees b z') {t : ℕ} (ht : t < r) : z t = z' t := by
  induction t using Nat.strong_induction_on with
  | h t ih =>
    let j : Fin r := ⟨t, ht⟩
    change z j.val = z' j.val
    rw [h j, h' j]
    congr 1
    funext a
    have ha := (p.ports j a).isLt
    unfold sourceValue
    split
    · rfl
    · split
      · rfl
      · have hprev : (p.ports j a).val - (n+1) < t := by
          change (p.ports j a).val < n+1+t at ha
          omega
        exact ih _ hprev (hprev.trans ht)

#print axioms compile_eval
#print axioms Program.Agrees.unique

end Andreev.Unroll
