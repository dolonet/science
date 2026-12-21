import StackWidth
import LayerRule

namespace Andreev.Unroll

open Turing Andreev.Bit Function Polynomial

variable (m : FinTM2) (d : ℕ) (i : Bool ⊕ Bool ≃ m.Γ m.k₀) (o : Bool ≃ m.Γ m.k₁)

theorem machineRule_start (u : List (Bool ⊕ Bool)) (j : ℕ) :
    (machineRule m d i o).start (u.get? j) = column m (initList m (u.map i)) j := by
  refine Prod.ext rfl ?_
  funext k
  dsimp only [column,machineRule]
  rw [initList_entry,List.get?_map]

theorem machineRule_read (b : Bool) :
    (machineRule m d i o).read (column m (haltList m [o b]) 0) = b := by
  dsimp only [machineRule,column]
  rw [haltList_singleton_entry_zero]
  simp

theorem machineRule_row (h : ∀ l, budget (m.m l) ≤ d) (u : List (Bool ⊕ Bool))
    {t T : ℕ} (ht : t ≤ T) (j : ℕ) :
    (machineRule m d i o).row u (u.length+d*T) t j =
      column m ((frozen m)^[t] (initList m (u.map i))) j := by
  induction t generalizing j with
  | zero => exact machineRule_start m d i o u j
  | succ t ih =>
    have le : t ≤ T := by omega
    rw [LayerRule.row, iterate_succ_apply', ← machineRule_update m d i o h]
    apply congrArg ((machineRule m d i o).update (zone d j))
    funext a
    rw [ih le]
    refine Prod.ext rfl ?_
    funext k
    simpa only [column,List.length_map] using
      iterate_frozen_initList_entry_min m (u.map i) d h le k (locate d j a)

/-- The finite rule and the polynomial depend only on the verifier.
There is no auxiliary witness for the machine configurations. -/
theorem verifier_layers {R : BitRelation} (h : VerifierTime R) :
    ∃ (C : Type) (_ : Fintype C) (d : ℕ) (r : LayerRule C d) (p : Polynomial ℕ),
      ∀ x w : List Bool, r.answer (wordPair x w) (p.eval (x.length+w.length)) =
        truthBit (R x w) := by
  obtain ⟨tm,fin,ini,out,q,run⟩ := verifier_frozen_at_time R h
  refine ⟨Column tm,columnFintype tm fin,depthBound tm,
    machineRule tm (depthBound tm) ini out,q,?_⟩
  intro x w
  unfold LayerRule.answer
  rw [machineRule_row tm (depthBound tm) ini out (budget_le tm) _ (le_refl _), run]
  exact machineRule_read tm _ ini out _

#print axioms machineRule_start
#print axioms machineRule_read
#print axioms machineRule_row
#print axioms verifier_layers

end Andreev.Unroll
