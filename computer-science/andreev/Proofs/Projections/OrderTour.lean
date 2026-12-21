import Tours

namespace Andreev.Cuts

open DG285.HCProjection
open scoped Classical

variable {V : Type} [Fintype V]

theorem order_tour [DecidableEq V] (root : V) (e : Fin (Fintype.card V) ≃ V)
    (first : ∀ i : Fin (Fintype.card V), i.val = 0 → e i = root) :
    ∃ t : Tours root, ∀ i : Fin (Fintype.card V), (t.val : V → V)^[i.val] root = e i := by
  have rotate_val {n : ℕ} (i : Fin n) : (finRotate n i).val = (i.val + 1) % n := by
    cases n with
    | zero => exact Fin.elim0 i
    | succ n =>
      by_cases last : i = Fin.last n
      · subst i
        simp [finRotate_last, Nat.succ_eq_add_one]
      · rw [coe_finRotate_of_ne_last last, Nat.mod_eq_of_lt]
        exact Nat.succ_lt_succ (Fin.val_lt_last last)
  let σ : Equiv.Perm V := e.permCongr (finRotate (Fintype.card V))
  have move (i : Fin (Fintype.card V)) : σ (e i) = e (finRotate _ i) := by
    change e (finRotate _ (e.symm (e i))) = _
    rw [e.symm_apply_apply]
  have orbit : ∀ k (hk : k < Fintype.card V), (σ : V → V)^[k] root = e ⟨k, hk⟩ := by
    intro k
    induction k with
    | zero =>
      intro hk
      simpa only [Function.iterate_zero, id_eq] using (first ⟨0, hk⟩ rfl).symm
    | succ k ih =>
      intro hk
      rw [Function.iterate_succ_apply', ih (Nat.lt_of_succ_lt hk), move]
      apply congrArg e
      apply Fin.ext
      rw [rotate_val]
      exact Nat.mod_eq_of_lt hk
  have positive : 0 < Fintype.card V := (e.symm root).isLt |> Nat.zero_lt_of_lt
  let last : Fin (Fintype.card V) := ⟨Fintype.card V - 1, by omega⟩
  have length_eq : last.val + 1 = Fintype.card V := by
    dsimp [last]
    omega
  have returns : (σ : V → V)^[Fintype.card V] root = root := calc
    (σ : V → V)^[Fintype.card V] root = (σ : V → V)^[last.val + 1] root := by
      rw [length_eq]
    _ = e (finRotate _ last) := by
      rw [Function.iterate_succ_apply', orbit last.val last.isLt, move]
    _ = root := first _ (by rw [rotate_val, length_eq, Nat.mod_self])
  exact ⟨⟨σ, ⟨⟨e, fun i => (orbit i.val i.isLt).symm⟩, returns⟩⟩,
    fun i => orbit i.val i.isLt⟩

#print axioms Andreev.Cuts.order_tour

end Andreev.Cuts
